//! Fail-closed oracle evaluation and deterministic Rust test-vector emission (`Route A-Rust`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use num_traits::ToPrimitive;

use vouch_explore::{
    CorpusCase, InputDomainSpec, SamplingProfile, SirValue, evaluate_candidate_via,
    evaluate_expr_with_locals,
};
use vouch_front::ast::{EnumId, StructId, ValType};
use vouch_front::sema::{FnRole, LocalId};
use vouch_front::span::{DiagCode, Diagnostic};
use vouch_sir::{
    DecisionCase, DecisionExpect, NormalizedLawKind, SirClause, SirContract, SirExpr, SirFunction,
    SirLaw, SirModule, SirParam, SlotPattern,
};

/// Origin category of an exported Rust oracle test case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RustCaseKind {
    DecisionExact,
    DecisionWhere,
    SampledOracle,
    CorpusRegression,
}

impl RustCaseKind {
    fn rust_variant(self) -> &'static str {
        match self {
            RustCaseKind::DecisionExact => "OracleCaseKind::DecisionExact",
            RustCaseKind::DecisionWhere => "OracleCaseKind::DecisionWhere",
            RustCaseKind::SampledOracle => "OracleCaseKind::SampledOracle",
            RustCaseKind::CorpusRegression => "OracleCaseKind::CorpusRegression",
        }
    }
}

/// Counts of exported Rust test cases broken down by origin category.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RustCaseCounts {
    pub decision_exact: usize,
    pub decision_where: usize,
    pub sampled_oracle: usize,
    pub corpus_regression: usize,
    pub total: usize,
}

/// Resolved target metadata needed before domain/input parsing.
pub struct RustResolvedTarget<'a> {
    pub target_name: String,
    pub sir_digest: String,
    pub params: &'a [SirParam],
    pub ret_ty: &'a ValType,
    pub bound_contract: Option<&'a SirContract>,
    pub target_fn: Option<&'a SirFunction>,
}

/// Configuration for `export_rust_vectors`.
pub struct RustExportOptions<'a> {
    pub target: &'a str,
    pub oracle: Option<&'a str>,
    pub input_domain: Option<&'a InputDomainSpec>,
    pub sampling_profile: Option<&'a SamplingProfile>,
    pub corpus: &'a [CorpusCase],
    pub no_sample: bool,
    pub max_inputs: u64,
    pub fuel: u64,
}

/// Output produced by a verified Route A-Rust oracle export.
#[derive(Debug, Clone)]
pub struct RustExportOutput {
    pub sir_digest: String,
    pub target: String,
    pub oracle: Option<String>,
    pub case_counts: RustCaseCounts,
    pub source: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RustExportErrorKind {
    UnknownSymbol,
    SignatureMismatch,
    ExportRejected,
}

#[derive(Debug, Clone)]
pub struct RustExportError {
    kind: RustExportErrorKind,
    message: String,
}

impl RustExportError {
    pub fn kind(&self) -> RustExportErrorKind {
        self.kind
    }

    pub fn to_diagnostic(&self) -> Diagnostic {
        let code = match self.kind {
            RustExportErrorKind::UnknownSymbol => DiagCode::E0202UnknownSymbol,
            RustExportErrorKind::SignatureMismatch => DiagCode::E0206SignatureMismatch,
            RustExportErrorKind::ExportRejected => DiagCode::E0301KernelAdmission,
        };
        Diagnostic::new(code, self.message.clone(), None)
    }
}

impl fmt::Display for RustExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

fn find_contract_by_ref<'a>(module: &'a SirModule, target: &str) -> Option<&'a SirContract> {
    if let Some(c) = module.find_contract(target) {
        return Some(c);
    }
    if let Some((name, ver)) = target.split_once('@') {
        return module
            .contracts
            .iter()
            .find(|c| c.name == name && c.version.as_deref() == Some(ver));
    }
    None
}

fn find_function_by_ref<'a>(module: &'a SirModule, target: &str) -> Option<&'a SirFunction> {
    if let Some(f) = module.find_function(target) {
        return Some(f);
    }
    if let Some((name, ver)) = target.split_once('@') {
        return module
            .functions
            .iter()
            .find(|f| f.name == name && f.version.as_deref() == Some(ver));
    }
    None
}

/// Resolve a `--target` name (contract, `spec`, or executable `fn`) to its
/// observable signature and optional bound contract.
pub fn resolve_rust_target_signature<'a>(
    module: &'a SirModule,
    target: &str,
) -> Result<RustResolvedTarget<'a>, RustExportError> {
    if let Some(contract) = find_contract_by_ref(module, target) {
        return Ok(RustResolvedTarget {
            target_name: contract.name.clone(),
            sir_digest: contract.semantic_digest.clone(),
            params: &contract.params,
            ret_ty: &contract.ret_ty,
            bound_contract: Some(contract),
            target_fn: None,
        });
    }
    if let Some(func) = find_function_by_ref(module, target) {
        let bound_contract = match func.role {
            FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
            FnRole::Standalone => None,
        };
        let (params, ret_ty) = if func.via.is_some()
            && let Some(c) = bound_contract
        {
            (c.params.as_slice(), &c.ret_ty)
        } else {
            (func.params.as_slice(), &func.ret_ty)
        };
        return Ok(RustResolvedTarget {
            target_name: func.name.clone(),
            sir_digest: func.semantic_digest.clone(),
            params,
            ret_ty,
            bound_contract,
            target_fn: Some(func),
        });
    }
    Err(RustExportError {
        kind: RustExportErrorKind::UnknownSymbol,
        message: format!("unknown export-rust target '{target}'"),
    })
}

fn resolve_oracle_fn<'a>(
    module: &'a SirModule,
    resolved: &RustResolvedTarget<'a>,
    explicit_oracle: Option<&str>,
) -> Result<Option<&'a SirFunction>, RustExportError> {
    if let Some(oracle_name) = explicit_oracle {
        let oracle_fn = find_function_by_ref(module, oracle_name)
            .or_else(|| {
                find_contract_by_ref(module, oracle_name)
                    .and_then(|c| c.spec_body_fn)
                    .and_then(|fid| module.function(fid))
            })
            .ok_or_else(|| RustExportError {
                kind: RustExportErrorKind::UnknownSymbol,
                message: format!("unknown export-rust oracle '{oracle_name}'"),
            })?;
        validate_oracle_compatibility(resolved, oracle_fn)?;
        return Ok(Some(oracle_fn));
    }

    if let Some(func) = resolved.target_fn {
        return Ok(Some(func));
    }

    if let Some(contract) = resolved.bound_contract
        && contract.is_spec_sugar
        && let Some(body_fid) = contract.spec_body_fn
    {
        return Ok(module.function(body_fid));
    }

    Ok(None)
}

fn validate_oracle_compatibility(
    resolved: &RustResolvedTarget<'_>,
    oracle_fn: &SirFunction,
) -> Result<(), RustExportError> {
    if let Some(contract) = resolved.bound_contract {
        let implements_target = matches!(
            oracle_fn.role,
            FnRole::Candidate(cid) | FnRole::SpecBody(cid) if cid == contract.id
        );
        if !implements_target {
            return Err(RustExportError {
                kind: RustExportErrorKind::SignatureMismatch,
                message: format!(
                    "oracle '{}' is incompatible with target '{}': oracle must implement contract '{}'",
                    oracle_fn.name, resolved.target_name, contract.name
                ),
            });
        }
        if let Some(via) = &oracle_fn.via {
            if via.contract_id != contract.id {
                return Err(RustExportError {
                    kind: RustExportErrorKind::SignatureMismatch,
                    message: format!(
                        "oracle '{}' is incompatible with target '{}': via clause binds to a different contract than '{}'",
                        oracle_fn.name, resolved.target_name, contract.name
                    ),
                });
            }
            return Ok(());
        }
    }

    if oracle_fn.via.is_some() {
        return Err(RustExportError {
            kind: RustExportErrorKind::SignatureMismatch,
            message: format!(
                "oracle '{}' is incompatible with target '{}': via-adapted oracle cannot be used for a standalone function target",
                oracle_fn.name, resolved.target_name
            ),
        });
    }

    if oracle_fn.params.len() != resolved.params.len()
        || !oracle_fn
            .params
            .iter()
            .zip(resolved.params)
            .all(|(a, b)| a.ty == b.ty)
    {
        return Err(RustExportError {
            kind: RustExportErrorKind::SignatureMismatch,
            message: format!(
                "oracle '{}' is incompatible with target '{}': oracle parameter types do not match target signature",
                oracle_fn.name, resolved.target_name
            ),
        });
    }

    if &oracle_fn.ret_ty != resolved.ret_ty {
        return Err(RustExportError {
            kind: RustExportErrorKind::SignatureMismatch,
            message: format!(
                "oracle '{}' is incompatible with target '{}': oracle return type '{}' does not match target return type '{}'",
                oracle_fn.name, resolved.target_name, oracle_fn.ret_ty, resolved.ret_ty
            ),
        });
    }

    Ok(())
}

/// Evaluate, validate, and emit a self-contained `#![forbid(unsafe_code)]` Rust test-vector module.
pub fn export_rust_vectors(
    module: &SirModule,
    opts: &RustExportOptions<'_>,
) -> Result<RustExportOutput, RustExportError> {
    let resolved = resolve_rust_target_signature(module, opts.target)?;
    let oracle_fn = resolve_oracle_fn(module, &resolved, opts.oracle)?;

    let reqs: &[SirClause] = if let Some(contract) = resolved.bound_contract {
        &contract.requires
    } else if let Some(func) = resolved.target_fn {
        &func.requires
    } else {
        &[]
    };

    let active_decs = evaluate_decisions(module, resolved.bound_contract, opts.fuel)?;
    let mut cases: Vec<RustOracleCase> = Vec::new();
    let mut counts = RustCaseCounts {
        decision_exact: 0,
        decision_where: 0,
        sampled_oracle: 0,
        corpus_regression: 0,
        total: 0,
    };

    // 1. Decision cases (`DecisionExact` and `DecisionWhere`).
    for eval_dec in &active_decs {
        let ctx = format!("decision '{}'", eval_dec.dec.name);
        if !check_preconditions(
            module,
            resolved.params,
            reqs,
            &eval_dec.inputs,
            opts.fuel,
            &ctx,
        )? {
            return Err(RustExportError {
                kind: RustExportErrorKind::ExportRejected,
                message: format!("{ctx} violated target requires clause(s)"),
            });
        }

        match &eval_dec.expect {
            EvaluatedExpect::Exact(exp_val) => {
                verify_postconditions(
                    module,
                    resolved.bound_contract,
                    &eval_dec.inputs,
                    exp_val,
                    opts.fuel,
                    &ctx,
                )?;
                if let Some(oracle) = oracle_fn {
                    let actual =
                        eval_oracle_checked(module, oracle, &eval_dec.inputs, opts.fuel, &ctx)?;
                    if &actual != exp_val {
                        return Err(RustExportError {
                            kind: RustExportErrorKind::ExportRejected,
                            message: format!(
                                "{ctx}: oracle '{}' produced {actual}, expected exact DEC value {exp_val}",
                                oracle.name
                            ),
                        });
                    }
                }
                counts.decision_exact += 1;
                cases.push(RustOracleCase {
                    name: eval_dec.dec.name.clone(),
                    kind: RustCaseKind::DecisionExact,
                    inputs: eval_dec.inputs.clone(),
                    expected: Some(exp_val.clone()),
                });
            }
            EvaluatedExpect::Where {
                binder_id,
                predicate,
            } => {
                let expected = if let Some(oracle) = oracle_fn {
                    let actual =
                        eval_oracle_checked(module, oracle, &eval_dec.inputs, opts.fuel, &ctx)?;
                    verify_where_predicate(
                        module, *binder_id, predicate, &actual, opts.fuel, &ctx,
                    )?;
                    verify_postconditions(
                        module,
                        resolved.bound_contract,
                        &eval_dec.inputs,
                        &actual,
                        opts.fuel,
                        &ctx,
                    )?;
                    Some(actual)
                } else {
                    None
                };
                counts.decision_where += 1;
                cases.push(RustOracleCase {
                    name: eval_dec.dec.name.clone(),
                    kind: RustCaseKind::DecisionWhere,
                    inputs: eval_dec.inputs.clone(),
                    expected,
                });
            }
        }
    }

    // 2. Regression corpus cases (`.vcases.json`).
    let mut matching_corpus: Vec<(usize, &CorpusCase, Vec<SirValue>)> = Vec::new();
    for (idx, ccase) in opts.corpus.iter().enumerate() {
        if let Some(x_vals) = extract_matching_corpus_inputs(ccase, &resolved, oracle_fn) {
            matching_corpus.push((idx, ccase, x_vals));
        }
    }
    if !matching_corpus.is_empty() && oracle_fn.is_none() {
        return Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: "`--corpus` regression cases require an active oracle (`--oracle <fn>` or executable `--target`)"
                .to_string(),
        });
    }
    if let Some(oracle) = oracle_fn {
        for (idx, ccase, x_vals) in matching_corpus {
            let ctx = format!("corpus case #{idx} ('{}')", ccase.target);
            if !check_preconditions(module, resolved.params, reqs, &x_vals, opts.fuel, &ctx)? {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{ctx} violated target requires clause(s)"),
                });
            }
            let actual = eval_and_verify_oracle_point(
                module,
                resolved.bound_contract,
                oracle,
                &active_decs,
                &x_vals,
                opts.fuel,
                &ctx,
            )?;
            counts.corpus_regression += 1;
            cases.push(RustOracleCase {
                name: format!("corpus_{idx}_{}", ccase.target),
                kind: RustCaseKind::CorpusRegression,
                inputs: x_vals,
                expected: Some(actual),
            });
        }
    }

    // 3. Domain or type-directed sampled oracle vectors.
    if opts.input_domain.is_some() && oracle_fn.is_none() {
        return Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: "`--input` / `--domain` requires an active oracle (`--oracle <fn>` or executable `--target`)"
                .to_string(),
        });
    }
    if let Some(oracle) = oracle_fn {
        let raw_points = if let Some(dom) = opts.input_domain {
            let (pts, _) = dom.enumerate_bounded(opts.max_inputs);
            pts
        } else if !opts.no_sample {
            let default_profile = SamplingProfile::default();
            let profile = opts.sampling_profile.unwrap_or(&default_profile);
            let sampled_dom =
                profile.sample_input_domain(module, resolved.params, opts.max_inputs as usize);
            let (pts, _) = sampled_dom.enumerate_bounded(opts.max_inputs);
            pts
        } else {
            Vec::new()
        };

        let mut seen_sampled = BTreeSet::new();
        let mut sample_idx = 0usize;
        for (raw_idx, x_vals) in raw_points.into_iter().enumerate() {
            if !seen_sampled.insert(x_vals.clone()) {
                continue;
            }
            let ctx = format!("sampled input #{raw_idx}");
            if !check_preconditions(module, resolved.params, reqs, &x_vals, opts.fuel, &ctx)? {
                continue;
            }
            let actual = eval_and_verify_oracle_point(
                module,
                resolved.bound_contract,
                oracle,
                &active_decs,
                &x_vals,
                opts.fuel,
                &ctx,
            )?;
            counts.sampled_oracle += 1;
            cases.push(RustOracleCase {
                name: format!("sample_{sample_idx}"),
                kind: RustCaseKind::SampledOracle,
                inputs: x_vals,
                expected: Some(actual),
            });
            sample_idx += 1;
        }
    }

    counts.total = cases.len();
    let source = emit_rust_oracle_module(
        module,
        &resolved.target_name,
        oracle_fn.map(|f| f.name.as_str()),
        &resolved.sir_digest,
        resolved.params,
        resolved.ret_ty,
        &cases,
    )?;

    Ok(RustExportOutput {
        sir_digest: resolved.sir_digest,
        target: resolved.target_name,
        oracle: oracle_fn.map(|f| f.name.clone()),
        case_counts: counts,
        source,
    })
}

struct RustOracleCase {
    name: String,
    kind: RustCaseKind,
    inputs: Vec<SirValue>,
    expected: Option<SirValue>,
}

enum EvaluatedExpect<'a> {
    Exact(SirValue),
    Where {
        binder_id: LocalId,
        predicate: &'a SirExpr,
    },
}

struct EvaluatedDec<'a> {
    dec: &'a DecisionCase,
    inputs: Vec<SirValue>,
    expect: EvaluatedExpect<'a>,
}

fn evaluate_decisions<'a>(
    module: &'a SirModule,
    bound_contract: Option<&'a SirContract>,
    fuel: u64,
) -> Result<Vec<EvaluatedDec<'a>>, RustExportError> {
    let Some(contract) = bound_contract else {
        return Ok(Vec::new());
    };
    let empty = BTreeMap::new();
    let mut out = Vec::with_capacity(contract.decisions.len());
    for &did in &contract.decisions {
        let Some(dec) = module.decision(did) else {
            continue;
        };
        let ctx = format!("decision '{}'", dec.name);
        let mut inputs = Vec::with_capacity(dec.inputs.len());
        for ie in &dec.inputs {
            let v = evaluate_expr_with_locals(module, ie, &empty, fuel, None).map_err(|e| {
                RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{ctx}: {e}"),
                }
            })?;
            inputs.push(v);
        }
        let expect = match &dec.expect {
            DecisionExpect::Exact(exp_expr) => {
                let v = evaluate_expr_with_locals(module, exp_expr, &empty, fuel, None).map_err(
                    |e| RustExportError {
                        kind: RustExportErrorKind::ExportRejected,
                        message: format!("{ctx}: {e}"),
                    },
                )?;
                EvaluatedExpect::Exact(v)
            }
            DecisionExpect::Where {
                binder_id,
                predicate,
                ..
            } => EvaluatedExpect::Where {
                binder_id: *binder_id,
                predicate,
            },
        };
        out.push(EvaluatedDec {
            dec,
            inputs,
            expect,
        });
    }
    Ok(out)
}

fn check_preconditions(
    module: &SirModule,
    params: &[SirParam],
    reqs: &[SirClause],
    x_vals: &[SirValue],
    fuel: u64,
    context: &str,
) -> Result<bool, RustExportError> {
    let mut locals = BTreeMap::new();
    for (p, v) in params.iter().zip(x_vals) {
        locals.insert(p.id, v.clone());
    }
    for req in reqs {
        match evaluate_expr_with_locals(module, &req.expr, &locals, fuel, None) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => return Ok(false),
            Ok(_) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!(
                        "{context}: requires clause '{}' did not return Bool",
                        req.source_text
                    ),
                });
            }
            Err(e) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{context}: {e}"),
                });
            }
        }
    }
    Ok(true)
}

fn eval_oracle_checked(
    module: &SirModule,
    oracle: &SirFunction,
    x_vals: &[SirValue],
    fuel: u64,
    context: &str,
) -> Result<SirValue, RustExportError> {
    let via_out =
        evaluate_candidate_via(module, oracle, x_vals, fuel).map_err(|e| RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{context}: {e}"),
        })?;
    if !via_out.adapter_ok {
        return Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!(
                "{context}: oracle '{}' violated via AdapterOk ({}); raw_return={}",
                oracle.name,
                via_out
                    .failed_condition
                    .unwrap_or_else(|| "frame/guard check".to_string()),
                via_out.raw_return
            ),
        });
    }
    via_out.projected.ok_or_else(|| RustExportError {
        kind: RustExportErrorKind::ExportRejected,
        message: format!(
            "{context}: oracle '{}' produced no projected value",
            oracle.name
        ),
    })
}

fn eval_and_verify_oracle_point(
    module: &SirModule,
    bound_contract: Option<&SirContract>,
    oracle: &SirFunction,
    active_decs: &[EvaluatedDec<'_>],
    x_vals: &[SirValue],
    fuel: u64,
    context: &str,
) -> Result<SirValue, RustExportError> {
    let actual = eval_oracle_checked(module, oracle, x_vals, fuel, context)?;
    verify_postconditions(module, bound_contract, x_vals, &actual, fuel, context)?;

    for eval_dec in active_decs {
        if eval_dec.inputs != x_vals {
            continue;
        }
        match &eval_dec.expect {
            EvaluatedExpect::Exact(exp_val) => {
                if &actual != exp_val {
                    return Err(RustExportError {
                        kind: RustExportErrorKind::ExportRejected,
                        message: format!(
                            "{context}: oracle '{}' produced {actual}, disagreeing with decision '{}' ({exp_val})",
                            oracle.name, eval_dec.dec.name
                        ),
                    });
                }
            }
            EvaluatedExpect::Where {
                binder_id,
                predicate,
            } => {
                verify_where_predicate(module, *binder_id, predicate, &actual, fuel, context)?;
            }
        }
    }

    Ok(actual)
}

fn verify_where_predicate(
    module: &SirModule,
    binder_id: LocalId,
    predicate: &SirExpr,
    actual: &SirValue,
    fuel: u64,
    context: &str,
) -> Result<(), RustExportError> {
    let locals = BTreeMap::from([(binder_id, actual.clone())]);
    match evaluate_expr_with_locals(module, predicate, &locals, fuel, None) {
        Ok(SirValue::Bool(true)) => Ok(()),
        Ok(SirValue::Bool(false)) => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{context}: expect_where predicate failed on oracle output {actual}"),
        }),
        Ok(_) => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{context}: expect_where predicate did not return Bool"),
        }),
        Err(e) => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{context}: {e}"),
        }),
    }
}

fn verify_postconditions(
    module: &SirModule,
    bound_contract: Option<&SirContract>,
    x_vals: &[SirValue],
    actual: &SirValue,
    fuel: u64,
    context: &str,
) -> Result<(), RustExportError> {
    let Some(contract) = bound_contract else {
        return Ok(());
    };
    let mut base_locals = BTreeMap::new();
    for (p, v) in contract.params.iter().zip(x_vals) {
        base_locals.insert(p.id, v.clone());
    }
    for ens in &contract.ensures {
        let mut ens_locals = base_locals.clone();
        ens_locals.insert(ens.binder_id, actual.clone());
        match evaluate_expr_with_locals(module, &ens.expr, &ens_locals, fuel, None) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!(
                        "{context}: ensures clause '{}' failed on output {actual}",
                        ens.source_text
                    ),
                });
            }
            Ok(_) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!(
                        "{context}: ensures clause '{}' did not return Bool",
                        ens.source_text
                    ),
                });
            }
            Err(e) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{context}: {e}"),
                });
            }
        }
    }

    for &lid in &contract.pointwise_laws {
        let law = &module.laws[lid.0 as usize];
        if !eval_pointwise_law(module, law, x_vals, actual, fuel, context)? {
            return Err(RustExportError {
                kind: RustExportErrorKind::ExportRejected,
                message: format!(
                    "{context}: pointwise law '{}' failed on output {actual}",
                    law.name
                ),
            });
        }
    }
    Ok(())
}

fn eval_pointwise_law(
    module: &SirModule,
    law: &SirLaw,
    x: &[SirValue],
    y: &SirValue,
    fuel: u64,
    context: &str,
) -> Result<bool, RustExportError> {
    let NormalizedLawKind::Pointwise {
        slot_bindings,
        result_binder,
        requires,
        predicate,
    } = &law.kind
    else {
        return Ok(true);
    };

    let empty = BTreeMap::new();
    let mut law_locals = BTreeMap::new();
    for (slot, x_val) in slot_bindings.iter().zip(x) {
        match slot {
            SlotPattern::BindParam(pid) => {
                law_locals.insert(*pid, x_val.clone());
            }
            SlotPattern::ClosedConst(cexpr) => {
                let cval =
                    evaluate_expr_with_locals(module, cexpr, &empty, fuel, None).map_err(|e| {
                        RustExportError {
                            kind: RustExportErrorKind::ExportRejected,
                            message: format!("{context}: {e}"),
                        }
                    })?;
                if &cval != x_val {
                    return Ok(true);
                }
            }
        }
    }
    law_locals.insert(*result_binder, y.clone());

    for req in requires {
        match evaluate_expr_with_locals(module, &req.expr, &law_locals, fuel, None) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => return Ok(true),
            Ok(_) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!(
                        "{context}: law '{}' requires clause did not return Bool",
                        law.name
                    ),
                });
            }
            Err(e) => {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{context}: {e}"),
                });
            }
        }
    }

    match evaluate_expr_with_locals(module, predicate, &law_locals, fuel, None) {
        Ok(SirValue::Bool(b)) => Ok(b),
        Ok(_) => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!(
                "{context}: law '{}' predicate did not return Bool",
                law.name
            ),
        }),
        Err(e) => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{context}: {e}"),
        }),
    }
}

fn input_map_matches_params(input: &BTreeMap<String, SirValue>, params: &[SirParam]) -> bool {
    input.len() == params.len() && params.iter().all(|p| input.contains_key(&p.name))
}

fn extract_matching_corpus_inputs(
    case: &CorpusCase,
    resolved: &RustResolvedTarget<'_>,
    oracle_fn: Option<&SirFunction>,
) -> Option<Vec<SirValue>> {
    let target_matches = case.target == resolved.target_name
        || oracle_fn.is_some_and(|o| case.target == o.name)
        || resolved
            .bound_contract
            .is_some_and(|c| case.contract.as_deref() == Some(c.name.as_str()));
    if !target_matches {
        return None;
    }
    if case.failure_kind == "CrossLawViolated" {
        return None;
    }

    if input_map_matches_params(&case.input, resolved.params) {
        return Some(
            resolved
                .params
                .iter()
                .map(|p| case.input[&p.name].clone())
                .collect(),
        );
    }

    if let Some(oracle) = oracle_fn
        && let Some(via) = &oracle.via
        && input_map_matches_params(&case.input, &oracle.params)
    {
        let cand_vals: Vec<SirValue> = oracle
            .params
            .iter()
            .map(|p| case.input[&p.name].clone())
            .collect();
        return Some(
            via.contract_param_map
                .iter()
                .map(|&cand_idx| cand_vals[cand_idx].clone())
                .collect(),
        );
    }

    None
}

// ---------------------------------------------------------------------------
// Deterministic Rust Vector Module Emitter
// ---------------------------------------------------------------------------

struct CollectedDecls {
    structs: BTreeSet<StructId>,
    enums: BTreeSet<EnumId>,
    uses_map: bool,
}

fn collect_type_deps(module: &SirModule, ty: &ValType, out: &mut CollectedDecls) {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::I64
        | ValType::U64
        | ValType::U32
        | ValType::U8
        | ValType::Bytes => {}
        ValType::Tuple(ts) => {
            for t in ts {
                collect_type_deps(module, t, out);
            }
        }
        ValType::Option(inner) | ValType::List(inner) => collect_type_deps(module, inner, out),
        ValType::Map(k, v) => {
            out.uses_map = true;
            collect_type_deps(module, k, out);
            collect_type_deps(module, v, out);
        }
        ValType::Checked { inner, .. } => collect_type_deps(module, inner, out),
        ValType::Struct(sid, _) => {
            if out.structs.insert(*sid)
                && let Some(s) = module.struct_decl(*sid)
            {
                for (_, fty) in &s.fields {
                    collect_type_deps(module, fty, out);
                }
            }
        }
        ValType::Enum(eid, _) => {
            if out.enums.insert(*eid)
                && let Some(e) = module.enum_decl(*eid)
            {
                for (_, pty) in &e.variants {
                    if let Some(t) = pty {
                        collect_type_deps(module, t, out);
                    }
                }
            }
        }
    }
}

fn rust_ident(name: &str) -> String {
    match name {
        "self" | "Self" | "super" | "crate" => format!("__vouch_{name}"),
        "as" | "async" | "await" | "break" | "const" | "continue" | "dyn" | "else" | "enum"
        | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let" | "loop"
        | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct"
        | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while" | "abstract"
        | "become" | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof"
        | "unsized" | "virtual" | "yield" => format!("r#{name}"),
        _ => name.to_string(),
    }
}

fn format_rust_type(ty: &ValType) -> String {
    match ty {
        ValType::Bool => "bool".to_string(),
        ValType::Int => "vouch_rt::Int".to_string(),
        ValType::I64 => "i64".to_string(),
        ValType::U64 => "u64".to_string(),
        ValType::U32 => "u32".to_string(),
        ValType::U8 => "u8".to_string(),
        ValType::Bytes => "vouch_rt::Bytes".to_string(),
        ValType::Tuple(ts) => {
            if ts.is_empty() {
                "()".to_string()
            } else if ts.len() == 1 {
                format!("({},)", format_rust_type(&ts[0]))
            } else {
                let parts: Vec<String> = ts.iter().map(format_rust_type).collect();
                format!("({})", parts.join(", "))
            }
        }
        ValType::Option(inner) => format!("Option<{}>", format_rust_type(inner)),
        ValType::List(inner) => format!("Vec<{}>", format_rust_type(inner)),
        ValType::Map(k, v) => format!("BTreeMap<{}, {}>", format_rust_type(k), format_rust_type(v)),
        ValType::Struct(_, name) | ValType::Enum(_, name) => rust_ident(name),
        ValType::Checked { inner, .. } => format_rust_type(inner),
    }
}

fn emit_rust_value(
    module: &SirModule,
    val: &SirValue,
    ty: &ValType,
    ctx: &str,
) -> Result<String, RustExportError> {
    match (val, ty) {
        (SirValue::Checked { value, .. }, ValType::Checked { inner, .. }) => {
            emit_rust_value(module, value, inner, ctx)
        }
        (_, ValType::Checked { inner, .. }) => emit_rust_value(module, val, inner, ctx),
        (SirValue::Bool(b), ValType::Bool) => Ok(b.to_string()),
        (SirValue::Int(n), ValType::Int) => {
            if let Some(i) = n.to_i64() {
                Ok(format!("vouch_rt::int({i})"))
            } else {
                Ok(format!("vouch_rt::int_from_str({:?})", n.to_string()))
            }
        }
        (SirValue::U64(u), ValType::U64) => Ok(format!("{u}u64")),
        (SirValue::U32(u), ValType::U32) => Ok(format!("{u}u32")),
        (SirValue::U8(u), ValType::U8) => Ok(format!("{u}u8")),
        (SirValue::I64(n), ValType::I64) => {
            if *n == i64::MIN {
                Ok("i64::MIN".to_string())
            } else {
                Ok(format!("{n}i64"))
            }
        }
        (SirValue::Bytes(bs), ValType::Bytes) => {
            if bs.is_empty() {
                Ok("vouch_rt::bytes_empty()".to_string())
            } else {
                let elems: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
                Ok(format!(
                    "vouch_rt::bytes_from_slice(&[{}])",
                    elems.join(", ")
                ))
            }
        }
        (SirValue::Tuple(vs), ValType::Tuple(ts)) if vs.len() == ts.len() => {
            if vs.is_empty() {
                Ok("()".to_string())
            } else if vs.len() == 1 {
                Ok(format!(
                    "({},)",
                    emit_rust_value(module, &vs[0], &ts[0], ctx)?
                ))
            } else {
                let mut parts = Vec::with_capacity(vs.len());
                for (idx, (v, t)) in vs.iter().zip(ts).enumerate() {
                    parts.push(emit_rust_value(module, v, t, &format!("{ctx}.{idx}"))?);
                }
                Ok(format!("({})", parts.join(", ")))
            }
        }
        (SirValue::Option(None), ValType::Option(_)) => Ok("None".to_string()),
        (SirValue::Option(Some(inner_v)), ValType::Option(inner_t)) => Ok(format!(
            "Some({})",
            emit_rust_value(module, inner_v, inner_t, ctx)?
        )),
        (SirValue::List(items), ValType::List(elem_ty)) => {
            if items.is_empty() {
                Ok("Vec::new()".to_string())
            } else {
                let mut parts = Vec::with_capacity(items.len());
                for (idx, item) in items.iter().enumerate() {
                    parts.push(emit_rust_value(
                        module,
                        item,
                        elem_ty,
                        &format!("{ctx}[{idx}]"),
                    )?);
                }
                Ok(format!("vec![{}]", parts.join(", ")))
            }
        }
        (SirValue::Map(entries), ValType::Map(kty, vty)) => {
            if entries.is_empty() {
                Ok("BTreeMap::new()".to_string())
            } else {
                let mut pairs = Vec::with_capacity(entries.len());
                for (idx, (k, v)) in entries.iter().enumerate() {
                    let ks = emit_rust_value(module, k, kty, &format!("{ctx}.key[{idx}]"))?;
                    let vs = emit_rust_value(module, v, vty, &format!("{ctx}.val[{idx}]"))?;
                    pairs.push(format!("({ks}, {vs})"));
                }
                Ok(format!("BTreeMap::from([{}])", pairs.join(", ")))
            }
        }
        (SirValue::Struct { fields, .. }, ValType::Struct(sid, sname)) => {
            let sdecl = module.struct_decl(*sid).ok_or_else(|| RustExportError {
                kind: RustExportErrorKind::ExportRejected,
                message: format!("{ctx}: unknown struct '{sname}'"),
            })?;
            let field_map: BTreeMap<&str, &SirValue> =
                fields.iter().map(|(n, v)| (n.as_str(), v)).collect();
            let mut rendered = Vec::with_capacity(sdecl.fields.len());
            for (fname, fty) in &sdecl.fields {
                let fval = field_map
                    .get(fname.as_str())
                    .ok_or_else(|| RustExportError {
                        kind: RustExportErrorKind::ExportRejected,
                        message: format!("{ctx}: missing field '{fname}' on struct '{sname}'"),
                    })?;
                rendered.push(format!(
                    "{}: {}",
                    rust_ident(fname),
                    emit_rust_value(module, fval, fty, &format!("{ctx}.{fname}"))?
                ));
            }
            Ok(format!(
                "{} {{ {} }}",
                rust_ident(sname),
                rendered.join(", ")
            ))
        }
        (
            SirValue::Enum {
                variant_name,
                payload,
                ..
            },
            ValType::Enum(eid, ename),
        ) => {
            let edecl = module.enum_decl(*eid).ok_or_else(|| RustExportError {
                kind: RustExportErrorKind::ExportRejected,
                message: format!("{ctx}: unknown enum '{ename}'"),
            })?;
            let (_, payload_ty_opt) = edecl
                .variants
                .iter()
                .find(|(vn, _)| vn == variant_name)
                .ok_or_else(|| RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{ctx}: unknown variant '{ename}::{variant_name}'"),
                })?;
            match (payload, payload_ty_opt) {
                (None, None) => Ok(format!(
                    "{}::{}",
                    rust_ident(ename),
                    rust_ident(variant_name)
                )),
                (Some(pv), Some(pt)) => Ok(format!(
                    "{}::{}({})",
                    rust_ident(ename),
                    rust_ident(variant_name),
                    emit_rust_value(module, pv, pt, &format!("{ctx}::{variant_name}"))?
                )),
                _ => Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!("{ctx}: payload mismatch for '{ename}::{variant_name}'"),
                }),
            }
        }
        _ => Err(RustExportError {
            kind: RustExportErrorKind::ExportRejected,
            message: format!("{ctx}: value {val} does not match expected type {ty}"),
        }),
    }
}

fn emit_rust_oracle_module(
    module: &SirModule,
    target_name: &str,
    oracle_name: Option<&str>,
    sir_digest: &str,
    params: &[SirParam],
    ret_ty: &ValType,
    cases: &[RustOracleCase],
) -> Result<String, RustExportError> {
    let mut deps = CollectedDecls {
        structs: BTreeSet::new(),
        enums: BTreeSet::new(),
        uses_map: false,
    };
    for p in params {
        collect_type_deps(module, &p.ty, &mut deps);
    }
    collect_type_deps(module, ret_ty, &mut deps);

    let mut out = String::new();
    out.push_str("#![forbid(unsafe_code)]\n");
    out.push_str(
        "#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]\n\n",
    );
    out.push_str("// Auto-generated by `vouch export-rust` (Route A-Rust). Do not edit.\n\n");
    if deps.uses_map {
        out.push_str("use vouch_rt::BTreeMap;\n\n");
    }

    let _ = writeln!(out, "pub const SIR_DIGEST: &str = {sir_digest:?};");
    let _ = writeln!(out, "pub const TARGET_NAME: &str = {target_name:?};");
    match oracle_name {
        Some(on) => {
            let _ = writeln!(out, "pub const ORACLE_NAME: Option<&str> = Some({on:?});");
        }
        None => {
            out.push_str("pub const ORACLE_NAME: Option<&str> = None;\n");
        }
    }
    let _ = writeln!(out, "pub const CASE_COUNT: usize = {};\n", cases.len());

    for &sid in &deps.structs {
        if let Some(s) = module.struct_decl(sid) {
            out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
            let _ = writeln!(out, "pub struct {} {{", rust_ident(&s.name));
            for (fname, fty) in &s.fields {
                let _ = writeln!(
                    out,
                    "    pub {}: {},",
                    rust_ident(fname),
                    format_rust_type(fty)
                );
            }
            out.push_str("}\n\n");
        }
    }

    for &eid in &deps.enums {
        if let Some(e) = module.enum_decl(eid) {
            out.push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
            let _ = writeln!(out, "pub enum {} {{", rust_ident(&e.name));
            for (vname, payload_opt) in &e.variants {
                match payload_opt {
                    Some(pty) => {
                        let _ =
                            writeln!(out, "    {}({}),", rust_ident(vname), format_rust_type(pty));
                    }
                    None => {
                        let _ = writeln!(out, "    {},", rust_ident(vname));
                    }
                }
            }
            out.push_str("}\n\n");
        }
    }

    out.push_str(
        "#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n\
         pub enum OracleCaseKind {\n\
         \x20   DecisionExact,\n\
         \x20   DecisionWhere,\n\
         \x20   SampledOracle,\n\
         \x20   CorpusRegression,\n\
         }\n\n",
    );

    out.push_str("#[derive(Debug, Clone, PartialEq, Eq)]\n");
    out.push_str("pub struct OracleInput {\n");
    for p in params {
        let _ = writeln!(
            out,
            "    pub {}: {},",
            rust_ident(&p.name),
            format_rust_type(&p.ty)
        );
    }
    out.push_str("}\n\n");

    let ret_rust_ty = format_rust_type(ret_ty);
    let _ = writeln!(
        out,
        "#[derive(Debug, Clone, PartialEq, Eq)]\n\
         pub struct OracleCase {{\n\
         \x20   pub name: &'static str,\n\
         \x20   pub kind: OracleCaseKind,\n\
         \x20   pub input: OracleInput,\n\
         \x20   pub expected: Option<{ret_rust_ty}>,\n\
         }}\n"
    );

    out.push_str("pub fn cases() -> Vec<OracleCase> {\n");
    if cases.is_empty() {
        out.push_str("    Vec::new()\n");
    } else {
        out.push_str("    vec![\n");
        for (idx, tc) in cases.iter().enumerate() {
            let ctx = format!("case #{idx} ('{}')", tc.name);
            if tc.inputs.len() != params.len() {
                return Err(RustExportError {
                    kind: RustExportErrorKind::ExportRejected,
                    message: format!(
                        "{ctx}: expected {} argument(s), got {}",
                        params.len(),
                        tc.inputs.len()
                    ),
                });
            }
            out.push_str("        OracleCase {\n");
            let _ = writeln!(out, "            name: {:?},", tc.name);
            let _ = writeln!(out, "            kind: {},", tc.kind.rust_variant());
            if params.is_empty() {
                out.push_str("            input: OracleInput {},\n");
            } else {
                out.push_str("            input: OracleInput {\n");
                for (p, v) in params.iter().zip(&tc.inputs) {
                    let rendered =
                        emit_rust_value(module, v, &p.ty, &format!("{ctx} param '{}'", p.name))?;
                    let _ = writeln!(out, "                {}: {rendered},", rust_ident(&p.name));
                }
                out.push_str("            },\n");
            }
            match &tc.expected {
                Some(exp_val) => {
                    let rendered =
                        emit_rust_value(module, exp_val, ret_ty, &format!("{ctx} expected"))?;
                    let _ = writeln!(out, "            expected: Some({rendered}),");
                }
                None => {
                    out.push_str("            expected: None,\n");
                }
            }
            out.push_str("        },\n");
        }
        out.push_str("    ]\n");
    }
    out.push_str("}\n\n");

    let _ = writeln!(
        out,
        "pub fn verify_all<F>(mut f: F)\n\
         where\n\
         \x20   F: FnMut(&OracleInput) -> {ret_rust_ty},\n\
         {{\n\
         \x20   for tc in cases() {{\n\
         \x20       if let Some(expected) = &tc.expected {{\n\
         \x20           let actual = f(&tc.input);\n\
         \x20           assert_eq!(\n\
         \x20               &actual,\n\
         \x20               expected,\n\
         \x20               \"oracle mismatch on case '{{}}' ({{:?}})\",\n\
         \x20               tc.name,\n\
         \x20               tc.kind\n\
         \x20           );\n\
         \x20       }}\n\
         \x20   }}\n\
         }}"
    );

    Ok(out)
}

//! Fail-closed oracle evaluation and test-vector collection for `vouch export-c`.

use std::collections::{BTreeMap, BTreeSet};

use vouch_explore::{
    CorpusCase, InputDomainSpec, SamplingProfile, SirValue, evaluate_candidate_via,
    evaluate_expr_with_locals,
};
use vouch_front::ast::ValType;
use vouch_front::sema::{FnRole, LocalId};
use vouch_sir::{
    DecisionCase, DecisionExpect, NormalizedLawKind, SirClause, SirContract, SirExpr, SirFunction,
    SirLaw, SirModule, SirParam, SlotPattern,
};

use crate::C11ExportError;
use crate::layout::{C11_ABI_VERSION, validate_prefix};
use crate::vectors::{C11CaseKind, C11OracleCase, emit_c11_oracle_header};

/// Coarse category of a `C11ExportError` for CLI diagnostic mapping.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum C11ExportErrorKind {
    CliOrInput,
    UnknownSymbol,
    SignatureMismatch,
    ExportRejected,
}

/// Counts of exported test cases broken down by origin category.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct C11CaseCounts {
    pub decision_exact: usize,
    pub decision_where: usize,
    pub sampled_oracle: usize,
    pub corpus_regression: usize,
    pub total: usize,
}

/// Resolved target metadata needed by `vouch-cli` before domain/input parsing.
pub struct C11ResolvedTarget<'a> {
    pub target_name: String,
    pub sir_digest: String,
    pub params: &'a [SirParam],
    pub ret_ty: &'a ValType,
    pub bound_contract: Option<&'a SirContract>,
    pub target_fn: Option<&'a SirFunction>,
}

/// Configuration for `export_c11_header`.
pub struct C11ExportOptions<'a> {
    pub target: &'a str,
    pub oracle: Option<&'a str>,
    pub prefix: &'a str,
    pub input_domain: Option<&'a InputDomainSpec>,
    pub sampling_profile: Option<&'a SamplingProfile>,
    pub corpus: &'a [CorpusCase],
    pub no_sample: bool,
    pub max_inputs: u64,
    pub fuel: u64,
}

/// Output produced by a verified C11 oracle export.
#[derive(Debug, Clone)]
pub struct C11ExportOutput {
    pub abi_version: &'static str,
    pub sir_digest: String,
    pub target: String,
    pub oracle: Option<String>,
    pub prefix: String,
    pub case_counts: C11CaseCounts,
    pub header: String,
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
pub fn resolve_target_signature<'a>(
    module: &'a SirModule,
    target: &str,
) -> Result<C11ResolvedTarget<'a>, C11ExportError> {
    if let Some(contract) = find_contract_by_ref(module, target) {
        return Ok(C11ResolvedTarget {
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
        return Ok(C11ResolvedTarget {
            target_name: func.name.clone(),
            sir_digest: func.semantic_digest.clone(),
            params,
            ret_ty,
            bound_contract,
            target_fn: Some(func),
        });
    }
    Err(C11ExportError::UnknownTarget {
        target: target.to_string(),
    })
}

fn resolve_oracle_fn<'a>(
    module: &'a SirModule,
    resolved: &C11ResolvedTarget<'a>,
    explicit_oracle: Option<&str>,
) -> Result<Option<&'a SirFunction>, C11ExportError> {
    if let Some(oracle_name) = explicit_oracle {
        let oracle_fn = find_function_by_ref(module, oracle_name)
            .or_else(|| {
                find_contract_by_ref(module, oracle_name)
                    .and_then(|c| c.spec_body_fn)
                    .and_then(|fid| module.function(fid))
            })
            .ok_or_else(|| C11ExportError::UnknownOracle {
                oracle: oracle_name.to_string(),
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
    resolved: &C11ResolvedTarget<'_>,
    oracle_fn: &SirFunction,
) -> Result<(), C11ExportError> {
    if let Some(contract) = resolved.bound_contract {
        let implements_target = matches!(
            oracle_fn.role,
            FnRole::Candidate(cid) | FnRole::SpecBody(cid) if cid == contract.id
        );
        if !implements_target {
            return Err(C11ExportError::IncompatibleOracle {
                target: resolved.target_name.clone(),
                oracle: oracle_fn.name.clone(),
                reason: format!("oracle must implement contract '{}'", contract.name),
            });
        }
        if let Some(via) = &oracle_fn.via {
            if via.contract_id != contract.id {
                return Err(C11ExportError::IncompatibleOracle {
                    target: resolved.target_name.clone(),
                    oracle: oracle_fn.name.clone(),
                    reason: format!(
                        "via clause binds to a different contract than '{}'",
                        contract.name
                    ),
                });
            }
            return Ok(());
        }
    }

    if oracle_fn.via.is_some() {
        return Err(C11ExportError::IncompatibleOracle {
            target: resolved.target_name.clone(),
            oracle: oracle_fn.name.clone(),
            reason: "via-adapted oracle cannot be used for a standalone function target"
                .to_string(),
        });
    }

    if oracle_fn.params.len() != resolved.params.len()
        || !oracle_fn
            .params
            .iter()
            .zip(resolved.params)
            .all(|(a, b)| a.ty == b.ty)
    {
        return Err(C11ExportError::IncompatibleOracle {
            target: resolved.target_name.clone(),
            oracle: oracle_fn.name.clone(),
            reason: "oracle parameter types do not match target signature".to_string(),
        });
    }

    if &oracle_fn.ret_ty != resolved.ret_ty {
        return Err(C11ExportError::IncompatibleOracle {
            target: resolved.target_name.clone(),
            oracle: oracle_fn.name.clone(),
            reason: format!(
                "oracle return type '{}' does not match target return type '{}'",
                oracle_fn.ret_ty, resolved.ret_ty
            ),
        });
    }

    Ok(())
}

/// Evaluate, validate, and emit a zero-heap C11 oracle header for `opts.target`.
pub fn export_c11_header(
    module: &SirModule,
    opts: &C11ExportOptions<'_>,
) -> Result<C11ExportOutput, C11ExportError> {
    let prefix = validate_prefix(opts.prefix)?;
    let resolved = resolve_target_signature(module, opts.target)?;
    let oracle_fn = resolve_oracle_fn(module, &resolved, opts.oracle)?;

    // Fail closed immediately on cyclic value layouts even if 0 cases are exported.
    let mut layout_roots: Vec<ValType> = resolved.params.iter().map(|p| p.ty.clone()).collect();
    layout_roots.push(resolved.ret_ty.clone());
    let _ = crate::layout::C11LayoutRegistry::build(module, prefix.clone(), &layout_roots, &[])?;

    let reqs: &[SirClause] = if let Some(contract) = resolved.bound_contract {
        &contract.requires
    } else if let Some(func) = resolved.target_fn {
        &func.requires
    } else {
        &[]
    };

    let active_decs = evaluate_decisions(module, resolved.bound_contract, opts.fuel)?;
    let mut cases: Vec<C11OracleCase> = Vec::new();
    let mut counts = C11CaseCounts {
        decision_exact: 0,
        decision_where: 0,
        sampled_oracle: 0,
        corpus_regression: 0,
        total: 0,
    };

    // 1. Decision cases (`DECISION_EXACT` and `DECISION_WHERE`).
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
            return Err(C11ExportError::PreconditionViolated {
                context: ctx,
                condition: "target requires clause(s)".to_string(),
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
                        return Err(C11ExportError::OracleContractViolation {
                            context: ctx,
                            detail: format!(
                                "oracle '{}' produced {actual}, expected exact DEC value {exp_val}",
                                oracle.name
                            ),
                        });
                    }
                }
                counts.decision_exact += 1;
                cases.push(C11OracleCase {
                    name: eval_dec.dec.name.clone(),
                    kind: C11CaseKind::DecisionExact,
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
                cases.push(C11OracleCase {
                    name: eval_dec.dec.name.clone(),
                    kind: C11CaseKind::DecisionWhere,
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
        return Err(C11ExportError::MissingOracle {
            reason: "`--corpus` regression cases require an active oracle (`--oracle <fn>` or executable `--target`)"
                .to_string(),
        });
    }
    if let Some(oracle) = oracle_fn {
        for (idx, ccase, x_vals) in matching_corpus {
            let ctx = format!("corpus case #{idx} ('{}')", ccase.target);
            if !check_preconditions(module, resolved.params, reqs, &x_vals, opts.fuel, &ctx)? {
                return Err(C11ExportError::PreconditionViolated {
                    context: ctx,
                    condition: "target requires clause(s)".to_string(),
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
            cases.push(C11OracleCase {
                name: format!("corpus_{idx}_{}", ccase.target),
                kind: C11CaseKind::CorpusRegression,
                inputs: x_vals,
                expected: Some(actual),
            });
        }
    }

    // 3. Domain or type-directed sampled oracle vectors.
    if opts.input_domain.is_some() && oracle_fn.is_none() {
        return Err(C11ExportError::MissingOracle {
            reason: "`--input` / `--domain` requires an active oracle (`--oracle <fn>` or executable `--target`)"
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
            cases.push(C11OracleCase {
                name: format!("sample_{sample_idx}"),
                kind: C11CaseKind::SampledOracle,
                inputs: x_vals,
                expected: Some(actual),
            });
            sample_idx += 1;
        }
    }

    counts.total = cases.len();

    let header = emit_c11_oracle_header(
        module,
        &prefix,
        &resolved.target_name,
        &resolved.sir_digest,
        resolved.params,
        resolved.ret_ty,
        &cases,
    )?;

    Ok(C11ExportOutput {
        abi_version: C11_ABI_VERSION,
        sir_digest: resolved.sir_digest,
        target: resolved.target_name,
        oracle: oracle_fn.map(|f| f.name.clone()),
        prefix: prefix.lower,
        case_counts: counts,
        header,
    })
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
) -> Result<Vec<EvaluatedDec<'a>>, C11ExportError> {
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
                C11ExportError::OracleEvalFailed {
                    context: ctx.clone(),
                    detail: e.to_string(),
                }
            })?;
            inputs.push(v);
        }
        let expect = match &dec.expect {
            DecisionExpect::Exact(exp_expr) => {
                let v = evaluate_expr_with_locals(module, exp_expr, &empty, fuel, None).map_err(
                    |e| C11ExportError::OracleEvalFailed {
                        context: ctx.clone(),
                        detail: e.to_string(),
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
) -> Result<bool, C11ExportError> {
    let mut locals = BTreeMap::new();
    for (p, v) in params.iter().zip(x_vals) {
        locals.insert(p.id, v.clone());
    }
    for req in reqs {
        match evaluate_expr_with_locals(module, &req.expr, &locals, fuel, None) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => return Ok(false),
            Ok(_) => {
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: format!("requires clause '{}' did not return Bool", req.source_text),
                });
            }
            Err(e) => {
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: e.to_string(),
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
) -> Result<SirValue, C11ExportError> {
    let via_out = evaluate_candidate_via(module, oracle, x_vals, fuel).map_err(|e| {
        C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: e.to_string(),
        }
    })?;
    if !via_out.adapter_ok {
        return Err(C11ExportError::OracleContractViolation {
            context: context.to_string(),
            detail: format!(
                "oracle '{}' violated via AdapterOk ({}); raw_return={}",
                oracle.name,
                via_out
                    .failed_condition
                    .unwrap_or_else(|| "frame/guard check".to_string()),
                via_out.raw_return
            ),
        });
    }
    via_out
        .projected
        .ok_or_else(|| C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: format!("oracle '{}' produced no projected value", oracle.name),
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
) -> Result<SirValue, C11ExportError> {
    let actual = eval_oracle_checked(module, oracle, x_vals, fuel, context)?;
    verify_postconditions(module, bound_contract, x_vals, &actual, fuel, context)?;

    for eval_dec in active_decs {
        if eval_dec.inputs != x_vals {
            continue;
        }
        match &eval_dec.expect {
            EvaluatedExpect::Exact(exp_val) => {
                if &actual != exp_val {
                    return Err(C11ExportError::OracleContractViolation {
                        context: context.to_string(),
                        detail: format!(
                            "oracle '{}' produced {actual}, disagreeing with decision '{}' ({exp_val})",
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
) -> Result<(), C11ExportError> {
    let locals = BTreeMap::from([(binder_id, actual.clone())]);
    match evaluate_expr_with_locals(module, predicate, &locals, fuel, None) {
        Ok(SirValue::Bool(true)) => Ok(()),
        Ok(SirValue::Bool(false)) => Err(C11ExportError::OracleContractViolation {
            context: context.to_string(),
            detail: format!("expect_where predicate failed on oracle output {actual}"),
        }),
        Ok(_) => Err(C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: "expect_where predicate did not return Bool".to_string(),
        }),
        Err(e) => Err(C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: e.to_string(),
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
) -> Result<(), C11ExportError> {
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
                return Err(C11ExportError::OracleContractViolation {
                    context: context.to_string(),
                    detail: format!(
                        "ensures clause '{}' failed on output {actual}",
                        ens.source_text
                    ),
                });
            }
            Ok(_) => {
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: format!("ensures clause '{}' did not return Bool", ens.source_text),
                });
            }
            Err(e) => {
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: e.to_string(),
                });
            }
        }
    }

    for &lid in &contract.pointwise_laws {
        let law = &module.laws[lid.0 as usize];
        if !eval_pointwise_law(module, law, x_vals, actual, fuel, context)? {
            return Err(C11ExportError::OracleContractViolation {
                context: context.to_string(),
                detail: format!("pointwise law '{}' failed on output {actual}", law.name),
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
) -> Result<bool, C11ExportError> {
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
                        C11ExportError::OracleEvalFailed {
                            context: context.to_string(),
                            detail: e.to_string(),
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
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: format!("law '{}' requires clause did not return Bool", law.name),
                });
            }
            Err(e) => {
                return Err(C11ExportError::OracleEvalFailed {
                    context: context.to_string(),
                    detail: e.to_string(),
                });
            }
        }
    }

    match evaluate_expr_with_locals(module, predicate, &law_locals, fuel, None) {
        Ok(SirValue::Bool(b)) => Ok(b),
        Ok(_) => Err(C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: format!("law '{}' predicate did not return Bool", law.name),
        }),
        Err(e) => Err(C11ExportError::OracleEvalFailed {
            context: context.to_string(),
            detail: e.to_string(),
        }),
    }
}

fn input_map_matches_params(input: &BTreeMap<String, SirValue>, params: &[SirParam]) -> bool {
    input.len() == params.len() && params.iter().all(|p| input.contains_key(&p.name))
}

fn extract_matching_corpus_inputs(
    case: &CorpusCase,
    resolved: &C11ResolvedTarget<'_>,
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

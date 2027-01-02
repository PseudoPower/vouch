//! Agent-assisted contract clarification (`vouch clarify`) with human approval gates.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;

use vouch_explore::contract_diff::{ContractDiffFinding, ContractDiffReport};
use vouch_explore::cross_probe::{CrossProbeFinding, CrossProbeReport};
use vouch_explore::{
    DiffFinding, DiffOutput, DiffReport, InputDomainSpec, OutputDomainSpec, ProbeFinding,
    ProbeReport, ScalarDomain, SearchBudget, SirValue, diff_candidates, diff_contracts,
    evaluate_expr_with_locals, probe_contract, probe_contract_cross_laws,
};
use vouch_front::ast::ValType;
use vouch_front::sema::FnRole;
use vouch_front::span::{DiagCode, Diagnostic, SourceLocation, SourceMap};
use vouch_sir::{DecisionExpect, SirContract, SirFunction, SirModule, compile};
use vouch_smt::{SolverBackend, SolverBudget};

use crate::domain::{
    LoadedDomains, load_toml_domains, parse_inline_input_domain, parse_scalar_domain,
};
use crate::{CliOutcome, OutputFormat};

const VOUCH_KEYWORDS: &[&str] = &[
    "pub",
    "type",
    "struct",
    "enum",
    "contract",
    "spec",
    "fn",
    "pure",
    "total",
    "requires",
    "ensures",
    "implements",
    "via",
    "inout",
    "law",
    "decision",
    "for",
    "in",
    "forall",
    "exists",
    "match",
    "while",
    "loop",
    "let",
    "mut",
    "if",
    "else",
    "return",
    "true",
    "false",
];

/// Options controlling `vouch clarify`.
#[derive(Debug, Clone)]
pub struct ClarifyOptions {
    pub files: Vec<PathBuf>,
    pub draft_b: Option<PathBuf>,
    pub target: String,
    pub new_target: Option<String>,
    pub inline_input: Option<String>,
    pub inline_output: Option<String>,
    pub domain_file: Option<PathBuf>,
    pub decisions_path: Option<PathBuf>,
    pub solve_cross_laws: bool,
    pub max_inputs: u64,
    pub max_outputs: u64,
    pub max_pairs: u64,
    pub fuel: u64,
    pub decide_id: Option<String>,
    pub select: Option<usize>,
    pub rationale: Option<String>,
    pub write_decision: Option<PathBuf>,
    pub supersedes: Option<String>,
    pub confirm_human: bool,
}

impl Default for ClarifyOptions {
    fn default() -> Self {
        Self {
            files: Vec::new(),
            draft_b: None,
            target: String::new(),
            new_target: None,
            inline_input: None,
            inline_output: None,
            domain_file: None,
            decisions_path: None,
            solve_cross_laws: false,
            max_inputs: 100_000,
            max_outputs: 100_000,
            max_pairs: 10_000_000,
            fuel: 20_000,
            decide_id: None,
            select: None,
            rationale: None,
            write_decision: None,
            supersedes: None,
            confirm_human: false,
        }
    }
}

/// One candidate output presented to the human reviewer for a distinguishing input.
#[derive(Debug, Clone, Serialize)]
pub struct ClarifyCandidateOutput {
    pub index: usize,
    pub label: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<SirValue>,
    pub rendered_vouch: String,
    pub adapter_ok_violated: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub decision_snippet: Option<String>,
}

/// Metadata for a human-approved `decision` file written to disk.
#[derive(Debug, Clone, Serialize)]
pub struct WrittenDecisionInfo {
    pub path: String,
    pub decision_id: String,
    pub contract: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_version: Option<String>,
    pub selected: usize,
    pub rationale: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub supersedes: Option<String>,
}

/// Structured output emitted by `exec_clarify`.
#[derive(Debug, Clone, Serialize)]
pub struct ClarifyReport {
    pub command: &'static str,
    pub mode: &'static str,
    pub target: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new_target: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contract_version: Option<String>,
    pub status: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub active_rules: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub omitted_cross_laws: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub distinguishing_input: Option<BTreeMap<String, SirValue>>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub candidate_outputs: Vec<ClarifyCandidateOutput>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub selected_preview: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub written_decision: Option<WrittenDecisionInfo>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
    pub exit_code: i32,
}

/// Execute `vouch clarify` in either single-contract ambiguity mode (`draft_b.is_none()`)
/// or competing-draft comparison mode (`draft_b.is_some()`), enforcing fail-closed
/// human confirmation and non-destructive decision creation before writing any `.vch` file.
pub fn exec_clarify(format: OutputFormat, opts: &ClarifyOptions) -> CliOutcome {
    let opts_owned = opts.clone();
    match std::thread::Builder::new()
        .name("vouch-clarify".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || exec_clarify_inner(format, &opts_owned))
    {
        Ok(handle) => match handle.join() {
            Ok(outcome) => outcome,
            Err(payload) => std::panic::resume_unwind(payload),
        },
        Err(_) => exec_clarify_inner(format, opts),
    }
}

fn exec_clarify_inner(format: OutputFormat, opts: &ClarifyOptions) -> CliOutcome {
    // Fail closed upfront if `--write-decision` was requested without `--confirm-human`.
    if opts.write_decision.is_some() && !opts.confirm_human {
        return render_clarify_diag(
            format,
            None,
            &[Diagnostic::new(
                DiagCode::E0001IoOrCli,
                "clarify will not write a decision without explicit --confirm-human approval",
                None,
            )],
        );
    }

    if opts.files.is_empty() {
        return render_clarify_diag(
            format,
            None,
            &[Diagnostic::new(
                DiagCode::E0001IoOrCli,
                "`clarify` requires at least one `.vch` input file",
                None,
            )],
        );
    }

    if let Some(did) = &opts.decide_id
        && !is_valid_vouch_ident(did)
    {
        return render_clarify_diag(
            format,
            None,
            &[Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!(
                    "decision ID '{did}' must be a valid non-keyword Vouch identifier (use '_' instead of '-')"
                ),
                None,
            )],
        );
    }

    let mut old_paths = opts.files.clone();
    if let Some(dp) = &opts.decisions_path {
        old_paths.push(dp.clone());
    }
    let old_sources = match load_sources_dedup(&old_paths) {
        Ok(s) => s,
        Err(d) => return render_clarify_diag(format, None, &[d]),
    };
    let (old_sm, old_res) = compile(&old_sources);
    let old_mod = match old_res {
        Ok(m) => m,
        Err(diags) => return render_clarify_diag(format, Some(&old_sm), &diags),
    };

    let budget = SearchBudget {
        max_inputs: opts.max_inputs,
        max_outputs_per_input: opts.max_outputs,
        max_total_pairs: opts.max_pairs,
        fuel_per_eval: opts.fuel,
    };

    if let Some(draft_b) = &opts.draft_b {
        run_mode_b(
            format,
            opts,
            &old_sources,
            &old_sm,
            &old_mod,
            draft_b,
            budget,
        )
    } else {
        run_mode_a(format, opts, &old_sources, &old_sm, &old_mod, budget)
    }
}

// ============================================================================
// Mode A: Single Under-Constrained Contract (`probe` / `probe --solve-cross-laws`)
// ============================================================================

fn run_mode_a(
    format: OutputFormat,
    opts: &ClarifyOptions,
    sources: &[(String, String)],
    sm: &SourceMap,
    module: &SirModule,
    budget: SearchBudget,
) -> CliOutcome {
    let Some(contract) = module.find_contract(&opts.target) else {
        return render_clarify_diag(
            format,
            Some(sm),
            &[Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown contract '{}' for `clarify`", opts.target),
                None,
            )],
        );
    };

    let (input_domain, output_domain) = match load_contract_domains(module, sm, contract, opts) {
        Ok(d) => d,
        Err(d) => return render_clarify_diag(format, Some(sm), &[d]),
    };

    let active_rules = collect_contract_active_rules(module, contract);

    type ModeAProbeTuple = (
        String,
        i32,
        Option<BTreeMap<String, SirValue>>,
        Vec<SirValue>,
        Vec<String>,
        Option<String>,
    );

    let (status, exit_code, dist_input, raw_witnesses, omitted_cross_laws, note): ModeAProbeTuple =
        if opts.solve_cross_laws {
            let rep: CrossProbeReport = probe_contract_cross_laws(
                module,
                contract,
                &input_domain,
                &output_domain,
                &SolverBackend::Cdcl,
                false,
                budget,
                SolverBudget::default(),
            );
            match rep.finding {
                CrossProbeFinding::GlobalAmbiguous => (
                    "NeedsClarification".to_string(),
                    0,
                    rep.diff_input,
                    rep.witnesses,
                    rep.partially_grounded_laws,
                    None,
                ),
                CrossProbeFinding::BoundedGlobalUnique => (
                    "AlreadyConstrained".to_string(),
                    0,
                    None,
                    Vec::new(),
                    rep.partially_grounded_laws,
                    Some(
                        "contract is already uniquely determined over the bounded domain"
                            .to_string(),
                    ),
                ),
                CrossProbeFinding::BoundedGlobalFeasibleNondet => (
                    "AlreadyConstrained".to_string(),
                    0,
                    rep.diff_input,
                    rep.witnesses,
                    rep.partially_grounded_laws,
                    Some("`@nondet` contract is feasible over the bounded domain".to_string()),
                ),
                CrossProbeFinding::GlobalInfeasible
                | CrossProbeFinding::Infeasible
                | CrossProbeFinding::UnsatisfiablePrecondition => (
                    "Infeasible".to_string(),
                    1,
                    rep.diff_input,
                    Vec::new(),
                    rep.partially_grounded_laws,
                    Some(format!("contract infeasible ({:?})", rep.finding)),
                ),
                CrossProbeFinding::EvalError => {
                    return render_clarify_diag(
                        format,
                        Some(sm),
                        &[Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            rep.backend_message.unwrap_or_else(|| {
                                "evaluation error during cross-law probe".to_string()
                            }),
                            Some(contract.span),
                        )],
                    );
                }
                other => (
                    "Inconclusive".to_string(),
                    3,
                    rep.diff_input,
                    Vec::new(),
                    rep.partially_grounded_laws,
                    Some(format!("probe inconclusive ({other:?})")),
                ),
            }
        } else {
            let rep: ProbeReport =
                probe_contract(module, contract, &input_domain, &output_domain, budget);
            match rep.finding {
                ProbeFinding::Ambiguous | ProbeFinding::LocalCandidate => {
                    let note = if rep.omitted_laws.is_empty() {
                        None
                    } else {
                        Some(format!(
                            "pointwise probe omitted cross-input laws ({}); re-run with `--solve-cross-laws` to solve globally",
                            rep.omitted_laws.join(", ")
                        ))
                    };
                    (
                        "NeedsClarification".to_string(),
                        0,
                        rep.input,
                        rep.witnesses,
                        rep.omitted_laws,
                        note,
                    )
                }
                ProbeFinding::BoundedUnique => (
                    "AlreadyConstrained".to_string(),
                    0,
                    None,
                    Vec::new(),
                    rep.omitted_laws,
                    Some(
                        "contract is already uniquely determined over the bounded domain"
                            .to_string(),
                    ),
                ),
                ProbeFinding::BoundedFeasibleNondet => (
                    "AlreadyConstrained".to_string(),
                    0,
                    rep.input,
                    rep.witnesses,
                    rep.omitted_laws,
                    Some("`@nondet` contract permits multiple outputs in domain".to_string()),
                ),
                ProbeFinding::BoundedConsistentPartial => (
                    "Inconclusive".to_string(),
                    3,
                    None,
                    Vec::new(),
                    rep.omitted_laws.clone(),
                    Some(format!(
                        "pointwise unique in domain, but cross-input laws ({}) were omitted; pass `--solve-cross-laws`",
                        rep.omitted_laws.join(", ")
                    )),
                ),
                ProbeFinding::Infeasible | ProbeFinding::UnsatisfiablePrecondition => (
                    "Infeasible".to_string(),
                    1,
                    rep.input,
                    Vec::new(),
                    rep.omitted_laws,
                    Some(format!("contract infeasible ({:?})", rep.finding)),
                ),
                ProbeFinding::EvalError => {
                    return render_clarify_diag(
                        format,
                        Some(sm),
                        &[Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            rep.error
                                .map(|e| format!("{e:?}"))
                                .unwrap_or_else(|| "evaluation error during probe".to_string()),
                            Some(contract.span),
                        )],
                    );
                }
                other => (
                    "Inconclusive".to_string(),
                    3,
                    rep.input,
                    Vec::new(),
                    rep.omitted_laws,
                    Some(format!("probe inconclusive ({other:?})")),
                ),
            }
        };

    let candidates = build_candidate_outputs(
        module,
        contract,
        dist_input.as_ref(),
        &raw_witnesses
            .into_iter()
            .enumerate()
            .map(|(i, v)| (format!("candidate_{}", i + 1), Some(v), false))
            .collect::<Vec<_>>(),
        opts,
    );

    finalize_clarify_outcome(
        format,
        opts,
        "contract_probe",
        &opts.target,
        None,
        Some(contract),
        sources,
        sm,
        module,
        None,
        status,
        exit_code,
        active_rules,
        omitted_cross_laws,
        dist_input,
        candidates,
        note,
    )
}

// ============================================================================
// Mode B: Competing Drafts Comparison (`draft_b.is_some()`)
// ============================================================================

type CompiledDraftSource = (Vec<(String, String)>, SourceMap, SirModule);

fn compile_draft_b(
    opts: &ClarifyOptions,
    draft_b: &Path,
    old_target: &str,
    new_target: &str,
) -> Result<CompiledDraftSource, Vec<Diagnostic>> {
    let mut attempt_lists: Vec<Vec<PathBuf>> = Vec::new();
    if opts.files.len() == 1 {
        attempt_lists.push(vec![draft_b.to_path_buf()]);
        attempt_lists.push(vec![opts.files[0].clone(), draft_b.to_path_buf()]);
    } else {
        let mut shared_prefix = opts.files[..opts.files.len() - 1].to_vec();
        shared_prefix.push(draft_b.to_path_buf());
        attempt_lists.push(shared_prefix);
        attempt_lists.push(vec![draft_b.to_path_buf()]);
        let mut all_merged = opts.files.clone();
        all_merged.push(draft_b.to_path_buf());
        attempt_lists.push(all_merged);
    }

    let mut first_err: Option<Vec<Diagnostic>> = None;
    for candidate_paths in attempt_lists {
        let sources = match load_sources_dedup(&candidate_paths) {
            Ok(s) => s,
            Err(d) => {
                if first_err.is_none() {
                    first_err = Some(vec![d]);
                }
                continue;
            }
        };
        let (sm, res) = compile(&sources);
        match res {
            Ok(m) => {
                let has_target = m.find_contract(new_target).is_some()
                    || resolve_fn(&m, new_target).is_some()
                    || (old_target == new_target
                        && (m.find_contract(old_target).is_some()
                            || resolve_fn(&m, old_target).is_some()));
                if has_target {
                    return Ok((sources, sm, m));
                }
                if first_err.is_none() {
                    first_err = Some(vec![Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!(
                            "unknown target '{new_target}' in draft B '{}'",
                            draft_b.display()
                        ),
                        None,
                    )]);
                }
            }
            Err(diags) => {
                if first_err.is_none() {
                    first_err = Some(diags);
                }
            }
        }
    }

    Err(first_err.unwrap_or_else(|| {
        vec![Diagnostic::new(
            DiagCode::E0001IoOrCli,
            format!("failed to compile draft B '{}'", draft_b.display()),
            None,
        )]
    }))
}

fn run_mode_b(
    format: OutputFormat,
    opts: &ClarifyOptions,
    old_sources: &[(String, String)],
    old_sm: &SourceMap,
    old_mod: &SirModule,
    draft_b: &Path,
    budget: SearchBudget,
) -> CliOutcome {
    let old_target = opts.target.as_str();
    let new_target = opts.new_target.as_deref().unwrap_or(old_target);

    let (new_sources, new_sm, new_mod) =
        match compile_draft_b(opts, draft_b, old_target, new_target) {
            Ok(res) => res,
            Err(diags) => return render_clarify_diag(format, None, &diags),
        };

    let old_contract_opt = old_mod.find_contract(old_target);
    let new_contract_opt = new_mod.find_contract(new_target);
    let old_fn_opt = resolve_fn(old_mod, old_target);
    let new_fn_opt = resolve_fn(&new_mod, new_target);

    let use_contracts = match (old_contract_opt, new_contract_opt) {
        (Some(oc), Some(nc)) => {
            !oc.is_spec_sugar
                || !nc.is_spec_sugar
                || old_mod.find_function(old_target).is_none()
                || new_mod.find_function(new_target).is_none()
        }
        _ => false,
    };

    if use_contracts {
        let old_c = old_contract_opt.expect("checked above");
        let new_c = new_contract_opt.expect("checked above");
        if !contracts_compatible(old_mod, old_c, &new_mod, new_c) {
            return render_clarify_diag(
                format,
                Some(&new_sm),
                &[Diagnostic::new(
                    DiagCode::E0206SignatureMismatch,
                    format!(
                        "cannot clarify contracts '{old_target}' and '{new_target}' with incompatible signatures"
                    ),
                    Some(new_c.span),
                )],
            );
        }

        let (input_domain, output_domain) =
            match load_contract_domains(old_mod, old_sm, old_c, opts) {
                Ok(d) => d,
                Err(d) => return render_clarify_diag(format, Some(old_sm), &[d]),
            };

        let rep: ContractDiffReport = diff_contracts(
            old_mod,
            old_c,
            &new_mod,
            new_c,
            &input_domain,
            &output_domain,
            budget,
        );

        let active_rules = collect_contract_active_rules(old_mod, old_c);
        let omitted_cross = rep.omitted_cross_laws_old.clone();

        match rep.finding {
            ContractDiffFinding::EquivalentInDomain => {
                return finalize_clarify_outcome(
                    format,
                    opts,
                    "draft_contract_diff",
                    old_target,
                    Some(new_target),
                    Some(old_c),
                    old_sources,
                    old_sm,
                    old_mod,
                    Some(&new_mod),
                    "AlreadyConstrained".to_string(),
                    0,
                    active_rules,
                    omitted_cross,
                    None,
                    Vec::new(),
                    Some("contracts are equivalent over the bounded domain".to_string()),
                );
            }
            ContractDiffFinding::RefinementInDomain | ContractDiffFinding::IncompatibleChange => {
                let (dist_input, raw_pairs, note) = extract_contract_diff_witness(
                    old_mod,
                    old_c,
                    &new_mod,
                    new_c,
                    &rep,
                    &output_domain,
                    budget.fuel_per_eval,
                );
                let select_target_contract = if opts.select == Some(2) { new_c } else { old_c };
                let select_sources = if opts.select == Some(2) {
                    &new_sources
                } else {
                    old_sources
                };
                let select_mod = if opts.select == Some(2) {
                    &new_mod
                } else {
                    old_mod
                };
                let select_sm = if opts.select == Some(2) {
                    &new_sm
                } else {
                    old_sm
                };
                let other_mod = if opts.select == Some(2) {
                    Some(old_mod)
                } else {
                    Some(&new_mod)
                };

                let candidates =
                    build_candidate_outputs(old_mod, old_c, dist_input.as_ref(), &raw_pairs, opts);
                let status = if candidates.is_empty() {
                    "PreconditionDifference".to_string()
                } else {
                    "NeedsClarification".to_string()
                };
                return finalize_clarify_outcome(
                    format,
                    opts,
                    "draft_contract_diff",
                    old_target,
                    Some(new_target),
                    Some(select_target_contract),
                    select_sources,
                    select_sm,
                    select_mod,
                    other_mod,
                    status,
                    0,
                    active_rules,
                    omitted_cross,
                    dist_input,
                    candidates,
                    note,
                );
            }
            ContractDiffFinding::EvalError => {
                return render_clarify_diag(
                    format,
                    Some(old_sm),
                    &[Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        "evaluation error during contract diff".to_string(),
                        Some(old_c.span),
                    )],
                );
            }
            other => {
                return finalize_clarify_outcome(
                    format,
                    opts,
                    "draft_contract_diff",
                    old_target,
                    Some(new_target),
                    Some(old_c),
                    old_sources,
                    old_sm,
                    old_mod,
                    Some(&new_mod),
                    "Inconclusive".to_string(),
                    3,
                    active_rules,
                    omitted_cross,
                    None,
                    Vec::new(),
                    Some(format!("contract diff inconclusive ({other:?})")),
                );
            }
        }
    }

    // Candidate-to-candidate comparison (`diff_candidates`).
    let Some(old_fn) = old_fn_opt else {
        return render_clarify_diag(
            format,
            Some(old_sm),
            &[Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown target '{old_target}' in draft A"),
                None,
            )],
        );
    };
    let Some(new_fn) = new_fn_opt else {
        return render_clarify_diag(
            format,
            Some(&new_sm),
            &[Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown target '{new_target}' in draft B"),
                None,
            )],
        );
    };

    let (old_eff_params, old_eff_ret) = effective_observable_sig(old_mod, old_fn);
    let (new_eff_params, new_eff_ret) = effective_observable_sig(&new_mod, new_fn);
    let sig_ok = old_eff_params.len() == new_eff_params.len()
        && old_eff_params
            .iter()
            .zip(new_eff_params)
            .all(|(a, b)| types_compatible(old_mod, &a.ty, &new_mod, &b.ty))
        && types_compatible(old_mod, old_eff_ret, &new_mod, new_eff_ret);
    if !sig_ok {
        return render_clarify_diag(
            format,
            Some(&new_sm),
            &[Diagnostic::new(
                DiagCode::E0206SignatureMismatch,
                format!(
                    "cannot clarify '{old_target}' and '{new_target}' with incompatible signatures"
                ),
                Some(new_fn.span),
            )],
        );
    }

    let input_domain = match load_optional_input_domain(old_mod, old_sm, old_eff_params, opts) {
        Ok(d) => d,
        Err(d) => return render_clarify_diag(format, Some(old_sm), &[d]),
    };

    let rep: DiffReport = diff_candidates(
        old_mod,
        old_fn,
        &new_mod,
        new_fn,
        input_domain.as_ref(),
        &old_mod.decisions,
        budget,
    );

    let bound_contract = match old_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => old_mod.contract(cid),
        FnRole::Standalone => None,
    };
    let active_rules = bound_contract
        .map(|c| collect_contract_active_rules(old_mod, c))
        .unwrap_or_default();
    let omitted_cross = bound_contract
        .map(|c| {
            c.cross_input_laws
                .iter()
                .filter_map(|&lid| old_mod.law(lid).map(|l| l.name.clone()))
                .collect()
        })
        .unwrap_or_default();

    match rep.finding {
        DiffFinding::NoDifferenceInDomain => finalize_clarify_outcome(
            format,
            opts,
            "draft_candidate_diff",
            old_target,
            Some(new_target),
            bound_contract,
            old_sources,
            old_sm,
            old_mod,
            Some(&new_mod),
            "AlreadyConstrained".to_string(),
            0,
            active_rules,
            omitted_cross,
            None,
            Vec::new(),
            Some("candidates produce identical outputs in domain".to_string()),
        ),
        DiffFinding::DifferenceFound => {
            let w = rep
                .first_diff
                .expect("DifferenceFound guarantees first_diff");
            let mut raw_pairs = Vec::new();
            match w.old_output {
                DiffOutput::Value(v) => {
                    raw_pairs.push((format!("draft_a ({old_target})"), Some(v), false));
                }
                DiffOutput::AdapterOkViolated { condition, .. } => {
                    raw_pairs.push((
                        format!("draft_a ({old_target}) [AdapterOkViolated: {condition}]"),
                        None,
                        true,
                    ));
                }
            }
            match w.new_output {
                DiffOutput::Value(v) => {
                    raw_pairs.push((format!("draft_b ({new_target})"), Some(v), false));
                }
                DiffOutput::AdapterOkViolated { condition, .. } => {
                    raw_pairs.push((
                        format!("draft_b ({new_target}) [AdapterOkViolated: {condition}]"),
                        None,
                        true,
                    ));
                }
            }

            let candidates = if let Some(c) = bound_contract {
                build_candidate_outputs(old_mod, c, Some(&w.input), &raw_pairs, opts)
            } else {
                raw_pairs
                    .into_iter()
                    .enumerate()
                    .map(|(idx, (label, val_opt, bad))| {
                        let rendered = val_opt
                            .as_ref()
                            .map(|v| render_sir_value_vouch(old_mod, v, None))
                            .unwrap_or_else(|| "<AdapterOkViolated>".to_string());
                        ClarifyCandidateOutput {
                            index: idx + 1,
                            label,
                            value: val_opt,
                            rendered_vouch: rendered,
                            adapter_ok_violated: bad,
                            decision_snippet: None,
                        }
                    })
                    .collect()
            };

            let note = if !rep.flipped_decisions.is_empty() {
                Some(format!(
                    "flipped existing decisions: {}",
                    rep.flipped_decisions.join(", ")
                ))
            } else {
                None
            };

            finalize_clarify_outcome(
                format,
                opts,
                "draft_candidate_diff",
                old_target,
                Some(new_target),
                bound_contract,
                old_sources,
                old_sm,
                old_mod,
                Some(&new_mod),
                "NeedsClarification".to_string(),
                0,
                active_rules,
                omitted_cross,
                Some(w.input),
                candidates,
                note,
            )
        }
        DiffFinding::EvalError => render_clarify_diag(
            format,
            Some(old_sm),
            &[Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                "evaluation error during candidate diff".to_string(),
                Some(old_fn.span),
            )],
        ),
        other => finalize_clarify_outcome(
            format,
            opts,
            "draft_candidate_diff",
            old_target,
            Some(new_target),
            bound_contract,
            old_sources,
            old_sm,
            old_mod,
            Some(&new_mod),
            "Inconclusive".to_string(),
            3,
            active_rules,
            omitted_cross,
            None,
            Vec::new(),
            Some(format!("candidate diff inconclusive ({other:?})")),
        ),
    }
}

// ============================================================================
// Decision Preview, Validation, Compilation, and Atomic Persistence
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn finalize_clarify_outcome(
    format: OutputFormat,
    opts: &ClarifyOptions,
    mode: &'static str,
    target: &str,
    new_target: Option<&str>,
    contract: Option<&SirContract>,
    sources_for_compile: &[(String, String)],
    sm: &SourceMap,
    primary_mod: &SirModule,
    secondary_mod: Option<&SirModule>,
    mut status: String,
    mut exit_code: i32,
    active_rules: Vec<String>,
    omitted_cross_laws: Vec<String>,
    distinguishing_input: Option<BTreeMap<String, SirValue>>,
    candidates: Vec<ClarifyCandidateOutput>,
    note: Option<String>,
) -> CliOutcome {
    if let Some(did) = &opts.decide_id
        && (decision_exists(primary_mod, did)
            || secondary_mod.is_some_and(|m| decision_exists(m, did)))
    {
        return render_clarify_diag(
            format,
            Some(sm),
            &[Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!(
                    "decision ID '{did}' already exists; clarify never overwrites or mutates approved decisions — pick a new ID and optionally `--supersedes {did}`"
                ),
                None,
            )],
        );
    }

    if let Some(sup) = &opts.supersedes {
        if opts.decide_id.as_deref() == Some(sup.as_str()) {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "`--supersedes` cannot reference the new decision ID itself",
                    None,
                )],
            );
        }
        let found = decision_exists(primary_mod, sup)
            || secondary_mod.is_some_and(|m| decision_exists(m, sup));
        if !found {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("`--supersedes` references unknown decision '{sup}'"),
                    None,
                )],
            );
        }
    }

    if let Some(sel) = opts.select {
        if candidates.is_empty() {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "`--select {sel}` was provided, but no distinguishing witness is available (status={status})"
                    ),
                    None,
                )],
            );
        }
        if sel == 0 || sel > candidates.len() {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "`--select {sel}` out of range; expected 1..={}",
                        candidates.len()
                    ),
                    None,
                )],
            );
        }
        if candidates[sel - 1].adapter_ok_violated {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("cannot select candidate #{sel} because it violated `AdapterOk`"),
                    None,
                )],
            );
        }
    }

    let selected_preview = opts
        .select
        .and_then(|s| candidates.get(s - 1))
        .and_then(|c| c.decision_snippet.clone());

    let mut written_decision: Option<WrittenDecisionInfo> = None;

    if let Some(out_path) = &opts.write_decision {
        if !opts.confirm_human {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "clarify will not write a decision without explicit --confirm-human approval",
                    None,
                )],
            );
        }
        let Some(contract) = contract else {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("target '{target}' has no bound contract to attach a decision to"),
                    None,
                )],
            );
        };
        let Some(decide_id) = opts.decide_id.as_deref() else {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "`--write-decision` requires `--decide-id <DEC_ID>`",
                    None,
                )],
            );
        };
        let Some(sel) = opts.select else {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "`--write-decision` requires `--select <1|2>`",
                    None,
                )],
            );
        };
        let rationale = opts
            .rationale
            .as_deref()
            .map(str::trim)
            .filter(|r| !r.is_empty())
            .ok_or_else(|| {
                Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "`--write-decision` requires a non-empty `--rationale \"...\"`",
                    None,
                )
            });
        let rationale = match rationale {
            Ok(r) => r,
            Err(d) => return render_clarify_diag(format, Some(sm), &[d]),
        };
        if out_path.exists() {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "refusing to overwrite existing decision file '{}'; choose a new file path",
                        out_path.display()
                    ),
                    None,
                )],
            );
        }

        let Some(dist_in) = distinguishing_input.as_ref() else {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "no distinguishing input available to materialize decision",
                    None,
                )],
            );
        };
        let chosen = &candidates[sel - 1];
        if chosen.value.is_none() || chosen.adapter_ok_violated {
            return render_clarify_diag(
                format,
                Some(sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "selected candidate output is not a valid contract return value",
                    None,
                )],
            );
        }

        let inputs_rendered = match render_contract_inputs(primary_mod, contract, dist_in) {
            Ok(v) => v,
            Err(d) => return render_clarify_diag(format, Some(sm), &[d]),
        };
        let rendered_file = render_decision_vch(
            decide_id,
            &contract.name,
            contract.version.as_deref(),
            &inputs_rendered,
            &chosen.rendered_vouch,
            rationale,
            opts.supersedes.as_deref(),
        );

        // Compile `sources + [(out_path, rendered_file)]` FIRST to guarantee parsing,
        // typechecking, version checks, and SIR lowering succeed before writing disk.
        let mut verify_sources = sources_for_compile.to_vec();
        verify_sources.push((out_path.display().to_string(), rendered_file.clone()));
        let (verify_sm, verify_res) = compile(&verify_sources);
        let verified_mod = match verify_res {
            Ok(m) => m,
            Err(diags) => return render_clarify_diag(format, Some(&verify_sm), &diags),
        };
        if !decision_exists(&verified_mod, decide_id) {
            return render_clarify_diag(
                format,
                Some(&verify_sm),
                &[Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!(
                        "internal error: compiled module did not register decision '{decide_id}'"
                    ),
                    None,
                )],
            );
        }

        if let Err(e) = atomic_write_file(out_path, &format!("{rendered_file}\n")) {
            return render_clarify_diag(
                format,
                Some(&verify_sm),
                &[Diagnostic::new(DiagCode::E0001IoOrCli, e, None)],
            );
        }

        status = "DecisionWritten".to_string();
        exit_code = 0;
        written_decision = Some(WrittenDecisionInfo {
            path: out_path.display().to_string(),
            decision_id: decide_id.to_string(),
            contract: contract.name.clone(),
            contract_version: contract.version.clone(),
            selected: sel,
            rationale: rationale.to_string(),
            supersedes: opts.supersedes.clone(),
        });
    }

    let report = ClarifyReport {
        command: "clarify",
        mode,
        target: target.to_string(),
        new_target: new_target.map(ToString::to_string),
        contract: contract.map(|c| c.name.clone()),
        contract_version: contract.and_then(|c| c.version.clone()),
        status,
        active_rules,
        omitted_cross_laws,
        distinguishing_input,
        candidate_outputs: candidates,
        selected_preview,
        written_decision,
        note,
        exit_code,
    };

    render_clarify_report(format, &report)
}

fn build_candidate_outputs(
    module: &SirModule,
    contract: &SirContract,
    dist_input: Option<&BTreeMap<String, SirValue>>,
    raw: &[(String, Option<SirValue>, bool)],
    opts: &ClarifyOptions,
) -> Vec<ClarifyCandidateOutput> {
    let inputs_rendered_opt =
        dist_input.and_then(|m| render_contract_inputs(module, contract, m).ok());
    let dec_id = opts.decide_id.as_deref().unwrap_or("DEC_NEW");
    let rationale = opts
        .rationale
        .as_deref()
        .filter(|r| !r.trim().is_empty())
        .unwrap_or("human-approved clarification decision");

    raw.iter()
        .enumerate()
        .map(|(i, (label, val_opt, bad))| {
            let rendered_vouch = val_opt
                .as_ref()
                .map(|v| render_sir_value_vouch(module, v, Some(&contract.ret_ty)))
                .unwrap_or_else(|| "<AdapterOkViolated>".to_string());
            let snippet = if !bad && let Some(in_parts) = &inputs_rendered_opt {
                Some(render_decision_vch(
                    dec_id,
                    &contract.name,
                    contract.version.as_deref(),
                    in_parts,
                    &rendered_vouch,
                    rationale,
                    opts.supersedes.as_deref(),
                ))
            } else {
                None
            };
            ClarifyCandidateOutput {
                index: i + 1,
                label: label.clone(),
                value: val_opt.clone(),
                rendered_vouch,
                adapter_ok_violated: *bad,
                decision_snippet: snippet,
            }
        })
        .collect()
}

type DiffWitnessTuple = (
    Option<BTreeMap<String, SirValue>>,
    Vec<(String, Option<SirValue>, bool)>,
    Option<String>,
);

fn extract_contract_diff_witness(
    old_mod: &SirModule,
    old_c: &SirContract,
    new_mod: &SirModule,
    new_c: &SirContract,
    rep: &ContractDiffReport,
    output_domain: &OutputDomainSpec,
    fuel: u64,
) -> DiffWitnessTuple {
    // 1. Prefer an input `x` with an output in `S_old(x) \ S_new(x)` AND an output in `S_new(x) \ S_old(x)`.
    for rem in &rep.removed_behaviors {
        if let Some(add) = rep.added_behaviors.iter().find(|a| a.input == rem.input) {
            return (
                Some(rem.input.clone()),
                vec![
                    (
                        format!("draft_a ({})", old_c.name),
                        Some(rem.output.clone()),
                        false,
                    ),
                    (
                        format!("draft_b ({})", new_c.name),
                        Some(add.output.clone()),
                        false,
                    ),
                ],
                None,
            );
        }
    }

    // 2. Otherwise inspect `removed_behaviors` (`old_y` allowed in A, not in B) and find any valid B output.
    if let Some(rem) = rep.removed_behaviors.first() {
        let new_cand =
            find_first_allowed_contract_output(new_mod, new_c, &rem.input, output_domain, fuel);
        let mut pairs = vec![(
            format!("draft_a ({})", old_c.name),
            Some(rem.output.clone()),
            false,
        )];
        let note = if let Some(ny) = new_cand {
            pairs.push((format!("draft_b ({})", new_c.name), Some(ny), false));
            None
        } else {
            Some(format!(
                "draft B ('{}') permits no output in bounded output domain for this input",
                new_c.name
            ))
        };
        return (Some(rem.input.clone()), pairs, note);
    }

    // 3. Otherwise inspect `added_behaviors` (`new_y` allowed in B, not in A) and find any valid A output.
    if let Some(add) = rep.added_behaviors.first() {
        let old_cand =
            find_first_allowed_contract_output(old_mod, old_c, &add.input, output_domain, fuel);
        let mut pairs = Vec::new();
        let note = if let Some(oy) = old_cand {
            pairs.push((format!("draft_a ({})", old_c.name), Some(oy), false));
            None
        } else {
            Some(format!(
                "draft A ('{}') permits no output in bounded output domain for this input",
                old_c.name
            ))
        };
        pairs.push((
            format!("draft_b ({})", new_c.name),
            Some(add.output.clone()),
            false,
        ));
        return (Some(add.input.clone()), pairs, note);
    }

    // 4. Precondition-only differences.
    if let Some(p_in) = rep
        .precondition_strengthened
        .first()
        .or_else(|| rep.precondition_weakened.first())
    {
        return (
            Some(p_in.clone()),
            Vec::new(),
            Some(
                "contracts differ only in input preconditions (`requires`) over bounded domain"
                    .to_string(),
            ),
        );
    }

    (None, Vec::new(), None)
}

fn find_first_allowed_contract_output(
    module: &SirModule,
    contract: &SirContract,
    input_map: &BTreeMap<String, SirValue>,
    output_domain: &OutputDomainSpec,
    fuel: u64,
) -> Option<SirValue> {
    let mut base_locals = BTreeMap::new();
    let mut x_vals = Vec::with_capacity(contract.params.len());
    for p in &contract.params {
        let v = remap_sir_value(input_map.get(&p.name)?, module);
        base_locals.insert(p.id, v.clone());
        x_vals.push(v);
    }

    let empty = BTreeMap::new();
    for &did in &contract.decisions {
        if let Some(dec) = module.decision(did) {
            let mut dx = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                dx.push(evaluate_expr_with_locals(module, ie, &empty, fuel, None).ok()?);
            }
            if dx == x_vals {
                match &dec.expect {
                    DecisionExpect::Exact(e) => {
                        let v = evaluate_expr_with_locals(module, e, &empty, fuel, None).ok()?;
                        return Some(v);
                    }
                    DecisionExpect::Where { .. } => {}
                }
            }
        }
    }

    for raw_y in output_domain.iter_values() {
        let y = remap_sir_value(&raw_y, module);
        let mut ok = true;
        for ens in &contract.ensures {
            let mut ens_locals = base_locals.clone();
            ens_locals.insert(ens.binder_id, y.clone());
            if evaluate_expr_with_locals(module, &ens.expr, &ens_locals, fuel, None)
                != Ok(SirValue::Bool(true))
            {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        for &lid in &contract.pointwise_laws {
            let Some(law) = module.law(lid) else {
                continue;
            };
            if let vouch_sir::NormalizedLawKind::Pointwise {
                slot_bindings,
                result_binder,
                requires,
                predicate,
            } = &law.kind
            {
                let mut law_locals = BTreeMap::new();
                let mut slot_matches = true;
                for (slot, xv) in slot_bindings.iter().zip(&x_vals) {
                    match slot {
                        vouch_sir::SlotPattern::BindParam(pid) => {
                            law_locals.insert(*pid, xv.clone());
                        }
                        vouch_sir::SlotPattern::ClosedConst(ce) => {
                            if evaluate_expr_with_locals(module, ce, &empty, fuel, None)
                                .ok()
                                .as_ref()
                                != Some(xv)
                            {
                                slot_matches = false;
                                break;
                            }
                        }
                    }
                }
                if !slot_matches {
                    continue;
                }
                law_locals.insert(*result_binder, y.clone());
                let req_ok = requires.iter().all(|r| {
                    evaluate_expr_with_locals(module, &r.expr, &law_locals, fuel, None)
                        == Ok(SirValue::Bool(true))
                });
                if req_ok
                    && evaluate_expr_with_locals(module, predicate, &law_locals, fuel, None)
                        != Ok(SirValue::Bool(true))
                {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return Some(y);
        }
    }
    None
}

// ============================================================================
// Vouch Source Rendering for `SirValue` & `decision` Blocks
// ============================================================================

/// Render a `SirValue` into valid Vouch source expression syntax matching `expected_ty`
/// when available so `decision` blocks compile cleanly via `vouch_sir::compile`.
pub fn render_sir_value_vouch(
    module: &SirModule,
    val: &SirValue,
    expected_ty: Option<&ValType>,
) -> String {
    match val {
        SirValue::Bool(b) => {
            if *b {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
        SirValue::Int(n) => n.to_string(),
        SirValue::I64(n) => format!("{n}i64"),
        SirValue::U64(u) => format!("{u}u64"),
        SirValue::U32(u) => format!("{u}u32"),
        SirValue::U8(u) => format!("{u}u8"),
        SirValue::Bytes(bs) => {
            if bs.is_empty() {
                "Bytes::empty()".to_string()
            } else {
                let parts: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
                format!("Bytes::from_list([{}])", parts.join(", "))
            }
        }
        SirValue::Tuple(vs) => {
            let inner_tys: Option<&[ValType]> = match expected_ty {
                Some(ValType::Tuple(ts)) => Some(ts.as_slice()),
                _ => None,
            };
            let parts: Vec<String> = vs
                .iter()
                .enumerate()
                .map(|(i, v)| render_sir_value_vouch(module, v, inner_tys.and_then(|ts| ts.get(i))))
                .collect();
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        SirValue::Option(None) => "None".to_string(),
        SirValue::Option(Some(inner)) => {
            let inner_ty = match expected_ty {
                Some(ValType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!("Some({})", render_sir_value_vouch(module, inner, inner_ty))
        }
        SirValue::List(items) => {
            let elem_ty = match expected_ty {
                Some(ValType::List(t)) => Some(t.as_ref()),
                _ => None,
            };
            let parts: Vec<String> = items
                .iter()
                .map(|v| render_sir_value_vouch(module, v, elem_ty))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        SirValue::Map(entries) => {
            if entries.is_empty() {
                return "Map {}".to_string();
            }
            let (kty, vty) = match expected_ty {
                Some(ValType::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        render_sir_value_vouch(module, k, kty),
                        render_sir_value_vouch(module, v, vty)
                    )
                })
                .collect();
            format!("Map {{ {} }}", parts.join(", "))
        }
        SirValue::Struct { id, name, fields } => {
            let sdecl = module.struct_decl(*id).or_else(|| module.find_struct(name));
            if fields.is_empty() {
                return format!("{name} {{}}");
            }
            let parts: Vec<String> = fields
                .iter()
                .map(|(fname, fval)| {
                    let fty = sdecl
                        .and_then(|sd| sd.fields.iter().find(|(n, _)| n == fname).map(|(_, t)| t));
                    format!("{fname}: {}", render_sir_value_vouch(module, fval, fty))
                })
                .collect();
            format!("{name} {{ {} }}", parts.join(", "))
        }
        SirValue::Enum {
            id,
            enum_name,
            variant_idx,
            variant_name,
            payload,
        } => {
            let Some(pv) = payload else {
                return format!("{enum_name}::{variant_name}");
            };
            let edecl = module
                .enum_decl(*id)
                .or_else(|| module.find_enum(enum_name));
            let pty_opt = edecl
                .and_then(|ed| {
                    ed.variants
                        .get(*variant_idx)
                        .filter(|(n, _)| n == variant_name)
                        .or_else(|| ed.variants.iter().find(|(n, _)| n == variant_name))
                })
                .and_then(|(_, p)| p.as_ref());

            if let Some(ValType::Tuple(ts)) = pty_opt
                && let SirValue::Tuple(vs) = pv.as_ref()
                && ts.len() == vs.len()
                && vs.len() >= 2
            {
                let args: Vec<String> = vs
                    .iter()
                    .zip(ts)
                    .map(|(v, t)| render_sir_value_vouch(module, v, Some(t)))
                    .collect();
                return format!("{enum_name}::{variant_name}({})", args.join(", "));
            }
            format!(
                "{enum_name}::{variant_name}({})",
                render_sir_value_vouch(module, pv, pty_opt)
            )
        }
        SirValue::Checked {
            pred_name, value, ..
        } => {
            let inner_ty = match expected_ty {
                Some(ValType::Checked { inner, .. }) => Some(inner.as_ref()),
                _ => None,
            };
            let inner_ty_src = inner_ty
                .map(render_val_type_vouch)
                .unwrap_or_else(|| infer_val_type_vouch(value));
            format!(
                "Checked::<{inner_ty_src}, {pred_name}>::from_proved({})",
                render_sir_value_vouch(module, value, inner_ty)
            )
        }
    }
}

/// Render a `ValType` in valid Vouch source type syntax.
pub fn render_val_type_vouch(ty: &ValType) -> String {
    match ty {
        ValType::Bool => "bool".to_string(),
        ValType::Int => "Int".to_string(),
        ValType::I64 => "i64".to_string(),
        ValType::U64 => "u64".to_string(),
        ValType::U32 => "u32".to_string(),
        ValType::U8 => "u8".to_string(),
        ValType::Bytes => "Bytes".to_string(),
        ValType::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(render_val_type_vouch).collect();
            format!("({})", parts.join(", "))
        }
        ValType::Option(t) => format!("Option<{}>", render_val_type_vouch(t)),
        ValType::List(t) => format!("List<{}>", render_val_type_vouch(t)),
        ValType::Map(k, v) => format!(
            "Map<{}, {}>",
            render_val_type_vouch(k),
            render_val_type_vouch(v)
        ),
        ValType::Struct(_, name) | ValType::Enum(_, name) => name.clone(),
        ValType::Checked {
            inner, pred_name, ..
        } => format!("Checked<{}, {pred_name}>", render_val_type_vouch(inner)),
    }
}

fn infer_val_type_vouch(val: &SirValue) -> String {
    match val {
        SirValue::Bool(_) => "bool".to_string(),
        SirValue::Int(_) => "Int".to_string(),
        SirValue::I64(_) => "i64".to_string(),
        SirValue::U64(_) => "u64".to_string(),
        SirValue::U32(_) => "u32".to_string(),
        SirValue::U8(_) => "u8".to_string(),
        SirValue::Bytes(_) => "Bytes".to_string(),
        SirValue::Tuple(vs) => {
            let parts: Vec<String> = vs.iter().map(infer_val_type_vouch).collect();
            format!("({})", parts.join(", "))
        }
        SirValue::Option(Some(v)) => format!("Option<{}>", infer_val_type_vouch(v)),
        SirValue::Option(None) => "Option<Int>".to_string(),
        SirValue::List(vs) => {
            let elem = vs
                .first()
                .map(infer_val_type_vouch)
                .unwrap_or_else(|| "Int".to_string());
            format!("List<{elem}>")
        }
        SirValue::Map(m) => {
            if let Some((k, v)) = m.iter().next() {
                format!(
                    "Map<{}, {}>",
                    infer_val_type_vouch(k),
                    infer_val_type_vouch(v)
                )
            } else {
                "Map<u64, Int>".to_string()
            }
        }
        SirValue::Struct { name, .. } => name.clone(),
        SirValue::Enum { enum_name, .. } => enum_name.clone(),
        SirValue::Checked {
            pred_name, value, ..
        } => format!("Checked<{}, {pred_name}>", infer_val_type_vouch(value)),
    }
}

/// Render a complete `.vch` `decision` block ready for human review and `vouch_sir::compile`.
pub fn render_decision_vch(
    decision_id: &str,
    contract_name: &str,
    contract_version: Option<&str>,
    inputs_rendered: &[String],
    expect_rendered: &str,
    rationale: &str,
    supersedes: Option<&str>,
) -> String {
    let target_ref = match contract_version {
        Some(v) => format!("{contract_name}@{v}"),
        None => contract_name.to_string(),
    };
    let escaped_rat = escape_vouch_string(rationale);
    let mut out = String::new();
    if let Some(sup) = supersedes {
        out.push_str(&format!("// supersedes: {sup}\n"));
    }
    out.push_str(&format!(
        "decision {decision_id} for {target_ref} {{\n    input: ({}),\n    expect: {expect_rendered},\n    rationale: \"{escaped_rat}\",\n}}",
        inputs_rendered.join(", ")
    ));
    out
}

fn render_contract_inputs(
    module: &SirModule,
    contract: &SirContract,
    input_map: &BTreeMap<String, SirValue>,
) -> Result<Vec<String>, Diagnostic> {
    let mut rendered = Vec::with_capacity(contract.params.len());
    for p in &contract.params {
        let Some(val) = input_map.get(&p.name) else {
            return Err(Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("distinguishing input missing parameter '{}'", p.name),
                None,
            ));
        };
        rendered.push(render_sir_value_vouch(module, val, Some(&p.ty)));
    }
    Ok(rendered)
}

fn escape_vouch_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

fn is_valid_vouch_ident(s: &str) -> bool {
    if s.is_empty() || s == "_" || VOUCH_KEYWORDS.contains(&s) {
        return false;
    }
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

// ============================================================================
// Shared Helpers
// ============================================================================

fn load_sources_dedup(paths: &[PathBuf]) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for p in paths {
        if p.is_dir() {
            let mut entries: Vec<PathBuf> = fs::read_dir(p)
                .map_err(|e| {
                    Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read directory '{}': {e}", p.display()),
                        None,
                    )
                })?
                .filter_map(|e| e.ok().map(|de| de.path()))
                .filter(|path| path.extension().and_then(|s| s.to_str()) == Some("vch"))
                .collect();
            entries.sort();
            for ep in entries {
                let canon = fs::canonicalize(&ep).unwrap_or_else(|_| ep.clone());
                if !seen.insert(canon) {
                    continue;
                }
                let content = fs::read_to_string(&ep).map_err(|e| {
                    Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read '{}': {e}", ep.display()),
                        None,
                    )
                })?;
                out.push((ep.display().to_string(), content));
            }
        } else {
            let canon = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
            if !seen.insert(canon) {
                continue;
            }
            let content = fs::read_to_string(p).map_err(|e| {
                Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read '{}': {e}", p.display()),
                    None,
                )
            })?;
            out.push((p.display().to_string(), content));
        }
    }
    Ok(out)
}

fn atomic_write_file(path: &Path, content: &str) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)
        .map_err(|e| format!("failed to create directory '{}': {e}", parent.display()))?;
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("decision.vch");
    let tmp_path = parent.join(format!(".{file_name}.tmp.{}", std::process::id()));
    fs::write(&tmp_path, content).map_err(|e| {
        format!(
            "failed to write temporary file '{}': {e}",
            tmp_path.display()
        )
    })?;
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!(
            "failed to rename '{}' -> '{}': {e}",
            tmp_path.display(),
            path.display()
        )
    })?;
    Ok(())
}

fn decision_exists(module: &SirModule, decision_id: &str) -> bool {
    module.decisions.iter().any(|d| d.name == decision_id)
}

fn resolve_fn<'a>(module: &'a SirModule, name: &str) -> Option<&'a SirFunction> {
    if let Some(f) = module.find_function(name) {
        return Some(f);
    }
    if let Some(c) = module.find_contract(name)
        && let Some(fid) = c.spec_body_fn
    {
        return module.function(fid);
    }
    None
}

fn effective_observable_sig<'a>(
    module: &'a SirModule,
    func: &'a SirFunction,
) -> (&'a [vouch_sir::SirParam], &'a ValType) {
    if let Some(via) = &func.via
        && let Some(c) = module.contract(via.contract_id)
    {
        return (&c.params, &c.ret_ty);
    }
    (&func.params, &func.ret_ty)
}

fn load_contract_domains(
    module: &SirModule,
    _sm: &SourceMap,
    contract: &SirContract,
    opts: &ClarifyOptions,
) -> Result<(InputDomainSpec, OutputDomainSpec), Diagnostic> {
    let loaded = if let Some(df) = &opts.domain_file {
        let raw = fs::read_to_string(df).map_err(|e| {
            Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to read domain file '{}': {e}", df.display()),
                None,
            )
        })?;
        load_toml_domains(module, &raw, &contract.params, Some(&contract.ret_ty))?
    } else {
        LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = &opts.inline_input {
        parse_inline_input_domain(raw_in, &contract.params)?
    } else if let Some(d) = loaded.input {
        d
    } else if contract.params.is_empty() {
        InputDomainSpec::Product {
            param_domains: vec![],
        }
    } else if contract.params.iter().all(|p| p.ty == ValType::Bool) {
        InputDomainSpec::Product {
            param_domains: contract
                .params
                .iter()
                .map(|p| (p.name.clone(), ScalarDomain::bool_full()))
                .collect(),
        }
    } else {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!(
                "missing `--input` or `--domain` for contract '{}'",
                contract.name
            ),
            Some(contract.span),
        ));
    };

    let output_domain = if let Some(raw_out) = &opts.inline_output {
        OutputDomainSpec::Scalar(parse_scalar_domain(raw_out, &contract.ret_ty)?)
    } else if let Some(d) = loaded.output {
        d
    } else if contract.ret_ty == ValType::Bool {
        OutputDomainSpec::Scalar(ScalarDomain::bool_full())
    } else {
        return Err(Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!(
                "missing `--output` or `--domain` to bound return type {} of '{}'",
                contract.ret_ty, contract.name
            ),
            Some(contract.span),
        ));
    };

    Ok((input_domain, output_domain))
}

fn load_optional_input_domain(
    module: &SirModule,
    _sm: &SourceMap,
    params: &[vouch_sir::SirParam],
    opts: &ClarifyOptions,
) -> Result<Option<InputDomainSpec>, Diagnostic> {
    let toml_in = if let Some(df) = &opts.domain_file {
        let raw = fs::read_to_string(df).map_err(|e| {
            Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to read domain file '{}': {e}", df.display()),
                None,
            )
        })?;
        load_toml_domains(module, &raw, params, None)?.input
    } else {
        None
    };

    if let Some(raw_in) = &opts.inline_input {
        Ok(Some(parse_inline_input_domain(raw_in, params)?))
    } else {
        Ok(toml_in)
    }
}

fn collect_contract_active_rules(module: &SirModule, contract: &SirContract) -> Vec<String> {
    let mut rules = Vec::new();
    for r in &contract.requires {
        rules.push(format!("requires {}", r.source_text));
    }
    for e in &contract.ensures {
        rules.push(format!("ensures |{}| {}", e.binder_name, e.source_text));
    }
    for &lid in &contract.pointwise_laws {
        if let Some(l) = module.law(lid) {
            rules.push(format!("law {}", l.name));
        }
    }
    for &did in &contract.decisions {
        if let Some(d) = module.decision(did) {
            rules.push(format!("decision {}", d.name));
        }
    }
    rules
}

fn contracts_compatible(
    old_mod: &SirModule,
    old_c: &SirContract,
    new_mod: &SirModule,
    new_c: &SirContract,
) -> bool {
    old_c.params.len() == new_c.params.len()
        && old_c
            .params
            .iter()
            .zip(&new_c.params)
            .all(|(a, b)| types_compatible(old_mod, &a.ty, new_mod, &b.ty))
        && types_compatible(old_mod, &old_c.ret_ty, new_mod, &new_c.ret_ty)
}

fn types_compatible(
    old_mod: &SirModule,
    old_ty: &ValType,
    new_mod: &SirModule,
    new_ty: &ValType,
) -> bool {
    match (old_ty, new_ty) {
        (ValType::Bool, ValType::Bool)
        | (ValType::Int, ValType::Int)
        | (ValType::I64, ValType::I64)
        | (ValType::U64, ValType::U64)
        | (ValType::U32, ValType::U32)
        | (ValType::U8, ValType::U8)
        | (ValType::Bytes, ValType::Bytes) => true,
        (ValType::Tuple(a), ValType::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| types_compatible(old_mod, x, new_mod, y))
        }
        (ValType::Option(a), ValType::Option(b)) | (ValType::List(a), ValType::List(b)) => {
            types_compatible(old_mod, a, new_mod, b)
        }
        (ValType::Map(ka, va), ValType::Map(kb, vb)) => {
            types_compatible(old_mod, ka, new_mod, kb) && types_compatible(old_mod, va, new_mod, vb)
        }
        (ValType::Struct(sa, na), ValType::Struct(sb, nb)) => {
            na == nb
                && match (old_mod.struct_decl(*sa), new_mod.struct_decl(*sb)) {
                    (Some(da), Some(db)) => {
                        da.fields.len() == db.fields.len()
                            && da
                                .fields
                                .iter()
                                .zip(&db.fields)
                                .all(|((fa, ta), (fb, tb))| {
                                    fa == fb && types_compatible(old_mod, ta, new_mod, tb)
                                })
                    }
                    _ => false,
                }
        }
        (ValType::Enum(ea, na), ValType::Enum(eb, nb)) => {
            na == nb
                && match (old_mod.enum_decl(*ea), new_mod.enum_decl(*eb)) {
                    (Some(da), Some(db)) => {
                        da.variants.len() == db.variants.len()
                            && da
                                .variants
                                .iter()
                                .zip(&db.variants)
                                .all(|((va, pa), (vb, pb))| {
                                    va == vb
                                        && match (pa, pb) {
                                            (Some(ta), Some(tb)) => {
                                                types_compatible(old_mod, ta, new_mod, tb)
                                            }
                                            (None, None) => true,
                                            _ => false,
                                        }
                                })
                    }
                    _ => false,
                }
        }
        (
            ValType::Checked {
                inner: ia,
                pred_id: pa,
                pred_name: na,
            },
            ValType::Checked {
                inner: ib,
                pred_id: pb,
                pred_name: nb,
            },
        ) => {
            na == nb
                && types_compatible(old_mod, ia, new_mod, ib)
                && match (old_mod.function(*pa), new_mod.function(*pb)) {
                    (Some(fa), Some(fb)) => fa.semantic_digest == fb.semantic_digest,
                    _ => false,
                }
        }
        _ => false,
    }
}

fn remap_sir_value(val: &SirValue, target_mod: &SirModule) -> SirValue {
    match val {
        SirValue::Bool(_)
        | SirValue::Int(_)
        | SirValue::I64(_)
        | SirValue::U64(_)
        | SirValue::U32(_)
        | SirValue::U8(_)
        | SirValue::Bytes(_) => val.clone(),
        SirValue::Tuple(vs) => {
            SirValue::Tuple(vs.iter().map(|v| remap_sir_value(v, target_mod)).collect())
        }
        SirValue::Option(opt) => SirValue::Option(
            opt.as_ref()
                .map(|v| Box::new(remap_sir_value(v, target_mod))),
        ),
        SirValue::List(vs) => {
            SirValue::List(vs.iter().map(|v| remap_sir_value(v, target_mod)).collect())
        }
        SirValue::Map(entries) => SirValue::Map(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        remap_sir_value(k, target_mod),
                        remap_sir_value(v, target_mod),
                    )
                })
                .collect(),
        ),
        SirValue::Struct { id, name, fields } => {
            let new_id = target_mod.find_struct(name).map_or(*id, |s| s.id);
            SirValue::Struct {
                id: new_id,
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(fnm, fv)| (fnm.clone(), remap_sir_value(fv, target_mod)))
                    .collect(),
            }
        }
        SirValue::Enum {
            id,
            enum_name,
            variant_idx,
            variant_name,
            payload,
        } => {
            let (new_id, new_vidx) = if let Some(ed) = target_mod.find_enum(enum_name) {
                let vidx = ed
                    .variants
                    .iter()
                    .position(|(vn, _)| vn == variant_name)
                    .unwrap_or(*variant_idx);
                (ed.id, vidx)
            } else {
                (*id, *variant_idx)
            };
            SirValue::Enum {
                id: new_id,
                enum_name: enum_name.clone(),
                variant_idx: new_vidx,
                variant_name: variant_name.clone(),
                payload: payload
                    .as_ref()
                    .map(|p| Box::new(remap_sir_value(p, target_mod))),
            }
        }
        SirValue::Checked {
            pred_id,
            pred_name,
            value,
        } => {
            let new_pred_id = target_mod
                .find_function(pred_name)
                .map_or(*pred_id, |f| f.id);
            SirValue::Checked {
                pred_id: new_pred_id,
                pred_name: pred_name.clone(),
                value: Box::new(remap_sir_value(value, target_mod)),
            }
        }
    }
}

// ============================================================================
// Output Rendering
// ============================================================================

#[derive(Serialize)]
struct ClarifyJsonDiagnostic {
    code: String,
    message: String,
    location: Option<SourceLocation>,
}

fn render_clarify_diag(
    format: OutputFormat,
    sm: Option<&SourceMap>,
    diags: &[Diagnostic],
) -> CliOutcome {
    match format {
        OutputFormat::Text => {
            let lines: Vec<String> = diags
                .iter()
                .map(|d| match sm {
                    Some(m) => m.format_diagnostic(d),
                    None => format!("error[{}]: {}", d.code, d.message),
                })
                .collect();
            CliOutcome {
                exit_code: 2,
                stdout: String::new(),
                stderr: lines.join("\n") + "\n",
            }
        }
        OutputFormat::Json => {
            let items: Vec<ClarifyJsonDiagnostic> = diags
                .iter()
                .map(|d| ClarifyJsonDiagnostic {
                    code: d.code.to_string(),
                    message: d.message.clone(),
                    location: d.span.and_then(|sp| sm.and_then(|m| m.locate(sp))),
                })
                .collect();
            let payload = serde_json::json!({
                "command": "clarify",
                "diagnostics": items,
                "exit_code": 2,
            });
            CliOutcome {
                exit_code: 2,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
    }
}

fn render_clarify_report(format: OutputFormat, report: &ClarifyReport) -> CliOutcome {
    match format {
        OutputFormat::Json => CliOutcome {
            exit_code: report.exit_code,
            stdout: serde_json::to_string_pretty(report).unwrap() + "\n",
            stderr: String::new(),
        },
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "clarify {} [{}] => {}",
                report.target, report.mode, report.status
            );
            if !report.active_rules.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  active rules: {}",
                    report.active_rules.join("; ")
                );
            }
            if !report.omitted_cross_laws.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  omitted cross-input laws: {}",
                    report.omitted_cross_laws.join(", ")
                );
            }
            if let Some(inp) = &report.distinguishing_input {
                let rendered = inp
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(&mut out, "  distinguishing input: ({rendered})");
            }
            for cand in &report.candidate_outputs {
                let _ = writeln!(
                    &mut out,
                    "  choice [{}] ({}): {}",
                    cand.index, cand.label, cand.rendered_vouch
                );
                if let Some(snip) = &cand.decision_snippet {
                    for line in snip.lines() {
                        let _ = writeln!(&mut out, "    {line}");
                    }
                }
            }
            if let Some(w) = &report.written_decision {
                let _ = writeln!(
                    &mut out,
                    "  wrote decision {} for {} to {} (choice #{})",
                    w.decision_id, w.contract, w.path, w.selected
                );
            }
            if let Some(n) = &report.note {
                let _ = writeln!(&mut out, "  note: {n}");
            }
            CliOutcome {
                exit_code: report.exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};
    use vouch_sir::compile_single;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Self {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vouch_clarify_test_{tag}_{}_{}",
                std::process::id(),
                id
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.0.join(rel)
        }

        fn write(&self, rel: &str, content: &str) -> PathBuf {
            let p = self.0.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&p, content).unwrap();
            p
        }

        fn copy_from_ws(&self, ws_rel: &str, local_rel: &str) -> PathBuf {
            let src = workspace_root().join(ws_rel);
            let dst = self.0.join(local_rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::copy(&src, &dst).unwrap_or_else(|e| {
                panic!("copy {} -> {}: {e}", src.display(), dst.display());
            });
            dst
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn run_clarify_json(opts: &ClarifyOptions) -> (i32, serde_json::Value) {
        let out = exec_clarify(OutputFormat::Json, opts);
        let val: serde_json::Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "expected JSON output (exit={}): {e}\nstdout={}\nstderr={}",
                out.exit_code, out.stdout, out.stderr
            )
        });
        (out.exit_code, val)
    }

    #[test]
    fn mode_a_abs_loose_ambiguity_and_strict_already_constrained() {
        let loose = workspace_root().join("examples/abs/loose.vch");
        let (code_l, jl) = run_clarify_json(&ClarifyOptions {
            files: vec![loose.clone()],
            target: "abs".to_string(),
            inline_input: Some("x=-3..=3".to_string()),
            inline_output: Some("-3..=3".to_string()),
            ..Default::default()
        });
        assert_eq!(code_l, 0, "{jl}");
        assert_eq!(jl["status"], "NeedsClarification");
        assert!(jl["distinguishing_input"].is_object());
        assert_eq!(jl["candidate_outputs"].as_array().unwrap().len(), 2);
        assert!(
            jl["candidate_outputs"][0]["decision_snippet"]
                .as_str()
                .unwrap()
                .contains("decision DEC_NEW for abs")
        );

        let text_out = exec_clarify(
            OutputFormat::Text,
            &ClarifyOptions {
                files: vec![loose],
                target: "abs".to_string(),
                inline_input: Some("x=-3..=3".to_string()),
                inline_output: Some("-3..=3".to_string()),
                ..Default::default()
            },
        );
        assert_eq!(text_out.exit_code, 0);
        assert!(text_out.stdout.contains("NeedsClarification"));
        assert!(text_out.stdout.contains("choice [1]"));

        let strict = workspace_root().join("examples/abs/strict.vch");
        let (code_s, js) = run_clarify_json(&ClarifyOptions {
            files: vec![strict],
            target: "abs".to_string(),
            inline_input: Some("x=-3..=3".to_string()),
            inline_output: Some("-3..=3".to_string()),
            ..Default::default()
        });
        assert_eq!(code_s, 0, "{js}");
        assert_eq!(js["status"], "AlreadyConstrained");
    }

    #[test]
    fn mode_a_human_approval_gate_write_compile_duplicate_and_supersedes() {
        let tmp = Scratch::new("mode_a_write");
        let v1 = tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
        let dom = tmp.copy_from_ws("examples/settlement/small.toml", "small.toml");
        let dec1 = tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-001.vch",
            "decisions/DEC-001.vch",
        );

        // Under `small.toml`, `settle` allows both `Reject` and `Commit(...)`.
        // Wait: `v1.vch` has `contract settle` without `must_commit` law, so `settle` is ambiguous!
        let out_dec = tmp.path("decisions/DEC_004.vch");

        // 1. Without `--confirm-human`: MUST fail closed (exit 2) and NOT write file.
        let (c_no_confirm, j_no_confirm) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            target: "settle".to_string(),
            domain_file: Some(dom.clone()),
            decisions_path: Some(tmp.path("decisions")),
            decide_id: Some("DEC_004".to_string()),
            select: Some(2),
            rationale: Some("approve commit on funded transfer".to_string()),
            write_decision: Some(out_dec.clone()),
            confirm_human: false,
            ..Default::default()
        });
        assert_eq!(c_no_confirm, 2, "{j_no_confirm}");
        assert!(!out_dec.exists());

        // 2. Reusing existing decision ID `DEC_001`: MUST fail closed (exit 2).
        let (c_dup, j_dup) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            target: "settle".to_string(),
            domain_file: Some(dom.clone()),
            decisions_path: Some(dec1),
            decide_id: Some("DEC_001".to_string()),
            select: Some(2),
            rationale: Some("try overwrite".to_string()),
            write_decision: Some(out_dec.clone()),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_dup, 2, "must reject existing DEC_001: {j_dup}");
        assert!(!out_dec.exists());

        // 3. Unknown `--supersedes`: MUST fail closed (exit 2).
        let (c_bad_sup, _) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            target: "settle".to_string(),
            domain_file: Some(dom.clone()),
            decisions_path: Some(tmp.path("decisions")),
            decide_id: Some("DEC_004".to_string()),
            select: Some(2),
            rationale: Some("supersede missing".to_string()),
            write_decision: Some(out_dec.clone()),
            supersedes: Some("DEC_MISSING".to_string()),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_bad_sup, 2);
        assert!(!out_dec.exists());

        // 4. Valid `--confirm-human` + `--supersedes DEC_001`: compiles, writes atomically, and re-compiles!
        let (c_ok, j_ok) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            target: "settle".to_string(),
            domain_file: Some(dom.clone()),
            decisions_path: Some(tmp.path("decisions")),
            decide_id: Some("DEC_004".to_string()),
            select: Some(2),
            rationale: Some("confirm Commit outcome over Reject".to_string()),
            write_decision: Some(out_dec.clone()),
            supersedes: Some("DEC_001".to_string()),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_ok, 0, "{j_ok}");
        assert_eq!(j_ok["status"], "DecisionWritten");
        assert!(out_dec.exists());

        let written_src = fs::read_to_string(&out_dec).unwrap();
        assert!(written_src.contains("decision DEC_004 for settle"));
        assert!(written_src.contains("// supersedes: DEC_001"));

        // Verify the resulting directory of decisions compiles and tightens `settle` on small.toml
        // (pointwise unique with cross-laws omitted => Inconclusive/3; global solve => AlreadyConstrained/0).
        let (c_partial, j_partial) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            target: "settle".to_string(),
            domain_file: Some(dom.clone()),
            decisions_path: Some(tmp.path("decisions")),
            ..Default::default()
        });
        assert_eq!(c_partial, 3, "{j_partial}");
        assert_eq!(j_partial["status"], "Inconclusive");

        let (c_after, j_after) = run_clarify_json(&ClarifyOptions {
            files: vec![v1],
            target: "settle".to_string(),
            domain_file: Some(dom),
            decisions_path: Some(tmp.path("decisions")),
            solve_cross_laws: true,
            ..Default::default()
        });
        assert_eq!(c_after, 0, "{j_after}");
        assert_eq!(j_after["status"], "AlreadyConstrained");
    }

    #[test]
    fn mode_a_cross_laws_and_complex_value_rendering_roundtrip() {
        let tmp = Scratch::new("cross_and_types");
        let spec_file = tmp.write(
            "types.vch",
            r#"
pub total fn is_pos(x: Int) -> bool { x > 0 }
pub type PosInt = Checked<Int, is_pos>

pub struct Pair { a: u64, b: Int }
pub enum Res { Done(PosInt), Empty }

contract choose(p: Pair, opt: Option<Int>, tags: List<u64>, m: Map<u64, Int>) -> Res
"#,
        );

        let src_v1 = fs::read_to_string(&spec_file).unwrap();
        let (sm, res) = compile_single("types.vch", &src_v1);
        let module = res.expect("types.vch compiles");
        let contract = module.find_contract("choose").unwrap();

        let pair_val = SirValue::Struct {
            id: module.find_struct("Pair").unwrap().id,
            name: "Pair".to_string(),
            fields: vec![
                ("a".to_string(), SirValue::U64(7)),
                ("b".to_string(), SirValue::Int((-3).into())),
            ],
        };
        let opt_val = SirValue::Option(Some(Box::new(SirValue::Int(42.into()))));
        let tags_val = SirValue::List(vec![SirValue::U64(1), SirValue::U64(2)]);
        let map_val = SirValue::Map(BTreeMap::from([(
            SirValue::U64(9),
            SirValue::Int(100.into()),
        )]));
        let res_val = SirValue::Enum {
            id: module.find_enum("Res").unwrap().id,
            enum_name: "Res".to_string(),
            variant_idx: 0,
            variant_name: "Done".to_string(),
            payload: Some(Box::new(SirValue::Checked {
                pred_id: module.find_function("is_pos").unwrap().id,
                pred_name: "is_pos".to_string(),
                value: Box::new(SirValue::Int(5.into())),
            })),
        };

        let mut in_map = BTreeMap::new();
        in_map.insert("p".to_string(), pair_val);
        in_map.insert("opt".to_string(), opt_val);
        in_map.insert("tags".to_string(), tags_val);
        in_map.insert("m".to_string(), map_val);

        let inputs_rendered = render_contract_inputs(&module, contract, &in_map).unwrap();
        let expect_rendered = render_sir_value_vouch(&module, &res_val, Some(&contract.ret_ty));
        let dec_src = render_decision_vch(
            "DEC_COMPLEX",
            "choose",
            None,
            &inputs_rendered,
            &expect_rendered,
            "line 1\n\"quoted\"",
            None,
        );
        let (_sm2, compile_res) = compile(&[
            ("types.vch".to_string(), src_v1),
            ("dec_complex.vch".to_string(), dec_src),
        ]);
        let mod2 =
            compile_res.unwrap_or_else(|d| panic!("rendered decision failed compile: {d:?}"));
        assert!(decision_exists(&mod2, "DEC_COMPLEX"));
        let _ = sm;

        // Also test `--solve-cross-laws` on an under-constrained deterministic contract with cross law.
        let cross_vch = tmp.write(
            "cross.vch",
            r#"
contract f(x: Int) -> Int
    requires x >= 0 && x <= 2
    ensures |y| y >= 0 && y <= 1

law same_on_zero_two(a: Int) for f
    requires a == 0
{
    f(a) == f(a + 2)
}
"#,
        );
        let (cc, jc) = run_clarify_json(&ClarifyOptions {
            files: vec![cross_vch],
            target: "f".to_string(),
            inline_input: Some("x=0..=2".to_string()),
            inline_output: Some("0..=1".to_string()),
            solve_cross_laws: true,
            ..Default::default()
        });
        assert_eq!(cc, 0, "{jc}");
        assert_eq!(jc["status"], "NeedsClarification");
        assert_eq!(jc["candidate_outputs"].as_array().unwrap().len(), 2);
    }

    #[test]
    fn mode_b_competing_candidates_and_competing_contracts() {
        let tmp = Scratch::new("mode_b");
        let v1 = tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
        let dom = tmp.copy_from_ws("examples/settlement/small.toml", "small.toml");
        // Write a competing net-vs-inorder input domain where `settle_model` commits & `in_order` rejects!
        let net_dom = tmp.write(
            "net.toml",
            r#"
[[inputs]]
before = [{ id = 1, balance = 1 }, { id = 2, balance = 0 }, { id = 3, balance = 0 }]
txs = [{ from = 2, to = 3, amount = 1 }, { from = 1, to = 2, amount = 1 }]
"#,
        );
        let out_dec = tmp.path("decisions/DEC_NET.vch");
        let (c_cand, j_cand) = run_clarify_json(&ClarifyOptions {
            files: vec![v1.clone()],
            draft_b: Some(v1),
            target: "settle_model".to_string(),
            new_target: Some("in_order".to_string()),
            domain_file: Some(net_dom),
            decide_id: Some("DEC_NET".to_string()),
            select: Some(1),
            rationale: Some("select net settlement over sequential order".to_string()),
            write_decision: Some(out_dec.clone()),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_cand, 0, "{j_cand}");
        assert_eq!(j_cand["status"], "DecisionWritten");
        assert_eq!(j_cand["candidate_outputs"].as_array().unwrap().len(), 2);
        assert!(out_dec.exists());

        // Competing contracts: `loose.vch` vs `strict.vch`.
        let loose = workspace_root().join("examples/abs/loose.vch");
        let strict = workspace_root().join("examples/abs/strict.vch");
        let (c_ctr, j_ctr) = run_clarify_json(&ClarifyOptions {
            files: vec![loose],
            draft_b: Some(strict),
            target: "abs".to_string(),
            inline_input: Some("x=-2..=2".to_string()),
            inline_output: Some("-2..=2".to_string()),
            ..Default::default()
        });
        assert_eq!(c_ctr, 0, "{j_ctr}");
        assert_eq!(j_ctr["status"], "NeedsClarification");
        assert_eq!(j_ctr["mode"], "draft_contract_diff");
        assert!(!j_ctr["candidate_outputs"].as_array().unwrap().is_empty());

        let _ = dom;
    }

    #[test]
    fn mode_b_adapter_ok_violated_cannot_be_selected_and_empty_map_tuple_compile() {
        let tmp = Scratch::new("edge_cases");
        let v1 = tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
        let fast = tmp.copy_from_ws("examples/settlement/fast.vch", "fast.vch");
        let dec3 = tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-003.vch",
            "decisions/DEC-003.vch",
        );

        let out_bad = tmp.path("decisions/DEC_BAD.vch");
        let (c_bad, j_bad) = run_clarify_json(&ClarifyOptions {
            files: vec![v1, fast.clone()],
            draft_b: Some(fast),
            target: "settle_batch".to_string(),
            new_target: Some("settle_batch_no_rollback".to_string()),
            decisions_path: Some(dec3),
            decide_id: Some("DEC_NEW".to_string()),
            select: Some(2),
            rationale: Some("should fail because draft_b violated AdapterOk".to_string()),
            write_decision: Some(out_bad.clone()),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_bad, 2, "must reject selecting AdapterOkViolated: {j_bad}");
        assert!(!out_bad.exists());

        // Single-element tuple and empty Map compilation check.
        let src = r#"
contract edge(t: (Int,), m: Map<u64, Int>) -> (Int,)
"#;
        let (_sm, res) = compile_single("edge.vch", src);
        let module = res.unwrap();
        let c = module.find_contract("edge").unwrap();
        let mut in_map = BTreeMap::new();
        in_map.insert(
            "t".to_string(),
            SirValue::Tuple(vec![SirValue::Int(7.into())]),
        );
        in_map.insert("m".to_string(), SirValue::Map(BTreeMap::new()));
        let inputs = render_contract_inputs(&module, c, &in_map).unwrap();
        let exp = render_sir_value_vouch(
            &module,
            &SirValue::Tuple(vec![SirValue::Int(7.into())]),
            Some(&c.ret_ty),
        );
        let dec = render_decision_vch("DEC_EDGE", "edge", None, &inputs, &exp, "ok", None);
        let (_sm2, res2) = compile(&[
            ("edge.vch".to_string(), src.to_string()),
            ("dec.vch".to_string(), dec),
        ]);
        res2.unwrap_or_else(|d| panic!("single-tuple & empty map decision failed: {d:?}"));

        // Existing file overwrite refusal, invalid ID, and empty rationale.
        let existing_file = tmp.write("decisions/EXISTING.vch", "// existing");
        let loose = workspace_root().join("examples/abs/loose.vch");
        let (c_ov, _) = run_clarify_json(&ClarifyOptions {
            files: vec![loose.clone()],
            target: "abs".to_string(),
            inline_input: Some("x=-1..=1".to_string()),
            inline_output: Some("-1..=1".to_string()),
            decide_id: Some("DEC_ABS_1".to_string()),
            select: Some(1),
            rationale: Some("test".to_string()),
            write_decision: Some(existing_file),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_ov, 2, "must refuse overwriting existing file");

        let (c_bad_id, _) = run_clarify_json(&ClarifyOptions {
            files: vec![loose.clone()],
            target: "abs".to_string(),
            inline_input: Some("x=-1..=1".to_string()),
            inline_output: Some("-1..=1".to_string()),
            decide_id: Some("DEC-BAD".to_string()),
            ..Default::default()
        });
        assert_eq!(c_bad_id, 2, "must reject hyphenated identifier");

        let (c_empty_rat, _) = run_clarify_json(&ClarifyOptions {
            files: vec![loose],
            target: "abs".to_string(),
            inline_input: Some("x=-1..=1".to_string()),
            inline_output: Some("-1..=1".to_string()),
            decide_id: Some("DEC_ABS_1".to_string()),
            select: Some(1),
            rationale: Some("   ".to_string()),
            write_decision: Some(tmp.path("decisions/NEW_DEC.vch")),
            confirm_human: true,
            ..Default::default()
        });
        assert_eq!(c_empty_rat, 2, "must reject empty rationale");
    }
}

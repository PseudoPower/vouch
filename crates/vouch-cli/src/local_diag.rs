//! Local obligation counterexample diagnostics (§6.1 "先复现，再定位").

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use serde::Serialize;

use vouch_explore::{
    CheckFinding, CorpusCase, DEFAULT_SHRINK_ORDER, InputDomainSpec, MinimalityStatus,
    SamplingProfile, ScalarDomain, SearchBudget, ShrinkBudget, SirValue, evaluate_expr_with_locals,
    falsify_candidate,
};
use vouch_front::ast::{EnumId as FrontEnumId, StructId as FrontStructId, ValType};
use vouch_front::sema::FnRole;
use vouch_front::span::SourceMap;
use vouch_kernel::{
    AdmittedEnv, DefId, KernelError, ProofObligation, PropertyKind, VarId, VclBinOp,
    VclContainerOp, VclEnv, VclProp, VclTerm, VclType, VclUnaryOp, VclValue, admit_env,
    admit_prefix_for_obligations, compute_obligation_digest, compute_vcl_env_digests, eval_closed,
    format_prop, format_term, try_subst_term_many,
};
use vouch_lower::{lower_function_env_with_obligations, lower_val_type};
use vouch_sir::{
    NormalizedLawKind, SirContract, SirFunction, SirLaw, SirModule, SirParam, SlotPattern,
};

use crate::sir_to_vcl_val_in_module;

const MAX_DOMAIN_DEPTH: usize = 4;
const MAX_LOCAL_WITNESS_REPLAYS: usize = 64;
const MAX_EXPLICIT_BINDER_CAP: usize = 100_000;
const NESTED_QUANTIFIER_REASON: &str = "nested quantifier inside known/goal not directly evaluable";
const REACHABILITY_UNKNOWN_HINT: &str = "局部存在满足 known ∧ ¬goal 的赋值，但未能从函数入口重现；请检查循环不变量、子契约或辅助引理前提是否过弱";

/// Classification of local obligation counterexample search (§6.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum LocalDiagStatus {
    Falsified,
    ReachabilityUnknown,
    BoundedVerified,
    Unknown,
}

/// Summary of the finite candidate domain explored for one quantified binder.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DomainBoundSummary {
    pub binder: String,
    pub ty: String,
    pub domain: String,
    pub exhaustive: bool,
}

/// Concrete local assignment satisfying `known ∧ ¬goal`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LocalWitness {
    pub assignment: BTreeMap<String, String>,
    pub known_terms: Vec<String>,
    pub goal_term: String,
}

/// Outcome of attempting to reproduce a local witness from the function's public entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntryReplayOutcome {
    pub reproduced: bool,
    pub finding: String,
    pub details: Option<String>,
    pub shrunk_input: Option<BTreeMap<String, SirValue>>,
}

/// Per-obligation local counterexample diagnostic result.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LocalObligationDiag {
    pub obligation_id: String,
    pub property_kind: PropertyKind,
    pub obligation_digest: String,
    pub status: LocalDiagStatus,
    pub binders: Vec<DomainBoundSummary>,
    pub known_facts: Vec<String>,
    pub goal_expr: String,
    pub assignments_tested: u64,
    pub known_satisfied_count: u64,
    pub local_witness: Option<LocalWitness>,
    pub entry_replay: Option<EntryReplayOutcome>,
    pub diagnostic_hint: String,
}

/// Aggregated local diagnostics report across selected obligations of a target function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LocalDiagnosticsReport {
    pub target: String,
    pub env_digest: String,
    pub checked_obligations: usize,
    pub results: Vec<LocalObligationDiag>,
}

/// Select obligations matching an optional selector (`display_id`, `theorem_key`, or unique suffix).
///
/// When `selector` is `None`, returns all obligations in order.
pub fn filter_obligations<'a>(
    obs: &'a [ProofObligation],
    selector: Option<&str>,
) -> Vec<&'a ProofObligation> {
    let Some(sel) = selector else {
        return obs.iter().collect();
    };

    let exact_display: Vec<&ProofObligation> =
        obs.iter().filter(|o| o.id.display_id() == sel).collect();
    if !exact_display.is_empty() {
        return exact_display;
    }

    let exact_key: Vec<&ProofObligation> =
        obs.iter().filter(|o| o.id.theorem_key() == sel).collect();
    if !exact_key.is_empty() {
        return exact_key;
    }

    let by_law: Vec<&ProofObligation> = obs
        .iter()
        .filter(|o| !o.id.law_name.is_empty() && o.id.law_name == sel)
        .collect();
    if by_law.len() == 1 {
        return by_law;
    }
    if by_law.len() > 1 {
        return Vec::new();
    }

    let key_suffix = format!("::{sel}");
    let by_key_suffix: Vec<&ProofObligation> = obs
        .iter()
        .filter(|o| o.id.theorem_key().ends_with(&key_suffix))
        .collect();
    if by_key_suffix.len() == 1 {
        return by_key_suffix;
    }

    Vec::new()
}

/// Lower `target_fn` with its VCL proof obligations and run local counterexample diagnostics (§6.1)
/// on all matching obligations (or all obligations when `obligation_selector` is `None`).
pub fn diagnose_obligations(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    obligation_selector: Option<&str>,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    budget: SearchBudget,
) -> Result<LocalDiagnosticsReport, String> {
    let lowered_with_ob = lower_function_env_with_obligations(module, sm, target_fn.id)
        .map_err(|e| format!("failed to lower '{}' with obligations: {e}", target_fn.name))?;

    let (admitted_prefix, env_digest) = match admit_env(&lowered_with_ob.lowered.env) {
        Ok(adm) => {
            let digest = adm.env_digest().to_string();
            (adm, digest)
        }
        Err(KernelError::UnresolvedCheckedConstruct { .. }) => {
            let prefix = admit_prefix_for_obligations(&lowered_with_ob.lowered.env)
                .map_err(|ke| format!("kernel prefix admission failed: {ke}"))?;
            let (_, full_digest) = compute_vcl_env_digests(&lowered_with_ob.lowered.env)
                .map_err(|ke| format!("kernel digest computation failed: {ke}"))?;
            (prefix, full_digest)
        }
        Err(ke) => return Err(format!("kernel admission failed: {ke}")),
    };

    let selected = filter_obligations(&lowered_with_ob.obligations, obligation_selector);
    if let Some(sel) = obligation_selector
        && selected.is_empty()
    {
        let available: Vec<String> = lowered_with_ob
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        return Err(format!(
            "obligation selector '{sel}' did not uniquely match any obligation for '{}' (available: [{}])",
            target_fn.name,
            available.join(", ")
        ));
    }

    let mut results = Vec::with_capacity(selected.len());
    for ob in selected {
        results.push(diagnose_single_obligation(
            module,
            target_fn,
            &lowered_with_ob.lowered.env,
            &admitted_prefix,
            ob,
            input_domain,
            sampling_profile,
            budget,
        ));
    }

    Ok(LocalDiagnosticsReport {
        target: target_fn.name.clone(),
        env_digest,
        checked_obligations: results.len(),
        results,
    })
}

/// Diagnose a single `ProofObligation` against `admitted_prefix` and replay any local witness
/// from `target_fn`'s entry point via `vouch-explore`.
#[allow(clippy::too_many_arguments)]
pub fn diagnose_single_obligation(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    admitted_prefix: &AdmittedEnv,
    ob: &ProofObligation,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    budget: SearchBudget,
) -> LocalObligationDiag {
    let obligation_id = ob.id.display_id();
    let obligation_digest = compute_obligation_digest(admitted_prefix, ob);

    let decomposed = decompose_obligation(module, target_fn, vcl_env, ob);
    let mut var_names: BTreeMap<VarId, String> = BTreeMap::new();
    for (vid, name, _) in &decomposed.binders {
        var_names.insert(*vid, name.clone());
    }
    let known_facts: Vec<String> = decomposed
        .known
        .iter()
        .map(|p| format_prop(p, vcl_env, &var_names))
        .collect();
    let goal_expr = format_prop(&decomposed.goal, vcl_env, &var_names);

    let binder_plan = build_binder_plan(
        module,
        target_fn,
        vcl_env,
        admitted_prefix,
        &decomposed.binders,
        input_domain,
        sampling_profile,
        budget,
    );

    let binders = binder_plan.summaries.clone();
    let finish_diag = |status: LocalDiagStatus,
                       assignments_tested: u64,
                       known_satisfied_count: u64,
                       local_witness: Option<LocalWitness>,
                       entry_replay: Option<EntryReplayOutcome>,
                       diagnostic_hint: String| LocalObligationDiag {
        obligation_id: obligation_id.clone(),
        property_kind: ob.id.property_kind,
        obligation_digest: obligation_digest.clone(),
        status,
        binders: binders.clone(),
        known_facts: known_facts.clone(),
        goal_expr: goal_expr.clone(),
        assignments_tested,
        known_satisfied_count,
        local_witness,
        entry_replay,
        diagnostic_hint,
    };

    if prop_contains_forall(&decomposed.goal) || decomposed.known.iter().any(prop_contains_forall) {
        return finish_diag(
            LocalDiagStatus::Unknown,
            0,
            0,
            None,
            None,
            NESTED_QUANTIFIER_REASON.to_string(),
        );
    }

    let mut known_bool_terms = Vec::with_capacity(decomposed.known.len());
    for kp in &decomposed.known {
        match prop_to_bool_term(kp) {
            Ok(t) => known_bool_terms.push(t),
            Err(reason) => {
                return finish_diag(
                    LocalDiagStatus::Unknown,
                    0,
                    0,
                    None,
                    None,
                    reason.to_string(),
                );
            }
        }
    }
    let goal_bool_term = match prop_to_bool_term(&decomposed.goal) {
        Ok(t) => t,
        Err(reason) => {
            return finish_diag(
                LocalDiagStatus::Unknown,
                0,
                0,
                None,
                None,
                reason.to_string(),
            );
        }
    };

    let mut eval_errors: Vec<String> = binder_plan.eval_errors.clone();
    let missing_defs = collect_missing_defs_in_prop(&ob.goal, vcl_env, admitted_prefix);
    if !missing_defs.is_empty() {
        eval_errors.push(format!(
            "obligation references definition(s) not admitted in kernel prefix: {}",
            missing_defs.join(", ")
        ));
    }

    if budget.max_inputs == 0 {
        return finish_diag(
            LocalDiagStatus::Unknown,
            0,
            0,
            None,
            None,
            "search budget max_inputs is 0; no assignments tested".to_string(),
        );
    }

    let mut assignments_tested = 0u64;
    let mut known_satisfied_count = 0u64;
    let mut first_unreproduced: Option<(LocalWitness, EntryReplayOutcome)> = None;
    let mut replay_attempts = 0usize;
    let mut did_general_entry_search = false;
    let mut seen_projected_inputs: BTreeSet<String> = BTreeSet::new();
    let mut structural_eval_abort = false;

    let mut assignments = AssignmentIter::new(&binder_plan.source, budget.max_inputs);
    for values in &mut assignments {
        assignments_tested += 1;

        let mut known_holds = true;
        let mut known_errored = false;
        for kt in &known_bool_terms {
            let closed_k = wrap_let_bindings(&decomposed.binders, &values, kt.clone());
            match eval_closed(admitted_prefix, &closed_k, budget.fuel_per_eval) {
                Ok((VclValue::Bool(true), _)) => {}
                Ok((VclValue::Bool(false), _)) => {
                    known_holds = false;
                    break;
                }
                Ok((other, _)) => {
                    eval_errors.push(format!(
                        "known premise evaluated to non-Bool value '{}'",
                        format_vcl_value_pretty(&other, vcl_env)
                    ));
                    known_errored = true;
                    break;
                }
                Err(err) => {
                    let abort = is_structural_kernel_error(&err);
                    eval_errors.push(format!("known premise evaluation error: {err}"));
                    known_errored = true;
                    if abort {
                        structural_eval_abort = true;
                    }
                    break;
                }
            }
        }

        if structural_eval_abort {
            break;
        }
        if known_errored || !known_holds {
            continue;
        }

        known_satisfied_count += 1;

        let closed_goal = wrap_let_bindings(&decomposed.binders, &values, goal_bool_term.clone());
        match eval_closed(admitted_prefix, &closed_goal, budget.fuel_per_eval) {
            Ok((VclValue::Bool(true), _)) => {}
            Ok((VclValue::Bool(false), _)) => {
                let witness = build_local_witness(
                    vcl_env,
                    &var_names,
                    &decomposed.binders,
                    &values,
                    &known_bool_terms,
                    &goal_bool_term,
                );

                if replay_attempts < MAX_LOCAL_WITNESS_REPLAYS {
                    let projected = project_witness_to_corpus(
                        module,
                        target_fn,
                        vcl_env,
                        ob,
                        &decomposed.binders,
                        &values,
                        budget.fuel_per_eval,
                    );
                    let proj_key = projected
                        .iter()
                        .map(|c| {
                            format!(
                                "{}:{}:{}",
                                c.failure_kind,
                                c.condition,
                                format_sir_map(&c.input)
                            )
                        })
                        .collect::<Vec<_>>()
                        .join("|");
                    let is_new_proj =
                        !projected.is_empty() && seen_projected_inputs.insert(proj_key);

                    if replay_attempts == 0 || is_new_proj {
                        replay_attempts += 1;
                        let allow_general = !did_general_entry_search;
                        did_general_entry_search = true;
                        let outcome = run_entry_replay(
                            module,
                            target_fn,
                            &projected,
                            if allow_general { input_domain } else { None },
                            if allow_general {
                                sampling_profile
                            } else {
                                None
                            },
                            allow_general,
                            budget,
                        );
                        if outcome.reproduced {
                            let detail_msg = outcome
                                .details
                                .as_deref()
                                .unwrap_or("entry check falsified");
                            let hint = format!(
                                "local obligation witness reproduced from entry '{}': {detail_msg}",
                                target_fn.name
                            );
                            return finish_diag(
                                LocalDiagStatus::Falsified,
                                assignments_tested,
                                known_satisfied_count,
                                Some(witness),
                                Some(outcome),
                                hint,
                            );
                        }
                        if first_unreproduced.is_none() {
                            first_unreproduced = Some((witness, outcome));
                        }
                    }
                }
            }
            Ok((other, _)) => {
                eval_errors.push(format!(
                    "goal evaluated to non-Bool value '{}'",
                    format_vcl_value_pretty(&other, vcl_env)
                ));
            }
            Err(err) => {
                let abort = is_structural_kernel_error(&err);
                eval_errors.push(format!("goal evaluation error: {err}"));
                if abort {
                    break;
                }
            }
        }
    }

    if let Some((witness, outcome)) = first_unreproduced {
        return finish_diag(
            LocalDiagStatus::ReachabilityUnknown,
            assignments_tested,
            known_satisfied_count,
            Some(witness),
            Some(outcome),
            REACHABILITY_UNKNOWN_HINT.to_string(),
        );
    }

    let product_truncated = assignments.was_truncated() || binder_plan.truncated;
    if !eval_errors.is_empty() {
        return finish_diag(
            LocalDiagStatus::Unknown,
            assignments_tested,
            known_satisfied_count,
            None,
            None,
            format!(
                "local evaluation encountered error(s); cannot verify bounded domain: {}",
                eval_errors[0]
            ),
        );
    }

    let all_binders_exhaustive = binders.iter().all(|b| b.exhaustive);
    if all_binders_exhaustive && !product_truncated {
        let hint = if known_satisfied_count == 0 {
            "bounded domain exhausted (vacuous: known_satisfied=0)".to_string()
        } else {
            "bounded domain exhausted without satisfying known && !goal".to_string()
        };
        return finish_diag(
            LocalDiagStatus::BoundedVerified,
            assignments_tested,
            known_satisfied_count,
            None,
            None,
            hint,
        );
    }

    let non_exhaustive_names: Vec<&str> = binders
        .iter()
        .filter(|b| !b.exhaustive)
        .map(|b| b.binder.as_str())
        .collect();
    let hint = if product_truncated {
        format!(
            "domain enumeration truncated at max_inputs={} without finding known && !goal",
            budget.max_inputs
        )
    } else if !non_exhaustive_names.is_empty() {
        format!(
            "non-exhaustive heuristic/sampled domain for binder(s) [{}]; no counterexample found",
            non_exhaustive_names.join(", ")
        )
    } else {
        "bounded search incomplete without counterexample".to_string()
    };

    finish_diag(
        LocalDiagStatus::Unknown,
        assignments_tested,
        known_satisfied_count,
        None,
        None,
        hint,
    )
}

struct DecomposedObligation {
    binders: Vec<(VarId, String, VclType)>,
    known: Vec<VclProp>,
    goal: VclProp,
}

fn decompose_obligation(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    ob: &ProofObligation,
) -> DecomposedObligation {
    let mut raw_params = Vec::new();
    let mut cur = ob.goal.clone();
    while let VclProp::Forall { var, ty, body } = cur {
        raw_params.push((var, ty));
        cur = *body;
    }

    let names = recover_binder_names(module, target_fn, vcl_env, ob, &raw_params);
    let binders = raw_params
        .into_iter()
        .zip(names)
        .map(|((var, ty), name)| (var, name, ty))
        .collect();

    let mut known = Vec::new();
    while let VclProp::Implies(lhs, rhs) = cur {
        flatten_and_prop(&lhs, &mut known);
        cur = *rhs;
    }

    DecomposedObligation {
        binders,
        known,
        goal: cur,
    }
}

fn flatten_and_prop(prop: &VclProp, out: &mut Vec<VclProp>) {
    match prop {
        VclProp::And(a, b) => {
            flatten_and_prop(a, out);
            flatten_and_prop(b, out);
        }
        other => out.push(other.clone()),
    }
}

fn recover_binder_names(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    ob: &ProofObligation,
    params: &[(VarId, VclType)],
) -> Vec<String> {
    let contract = module
        .contracts
        .iter()
        .find(|c| c.name == ob.id.contract_name && c.version == ob.id.contract_version);

    let candidate_names: Option<Vec<String>> = match ob.id.property_kind {
        PropertyKind::ContractEnsures | PropertyKind::AdapterOk => contract
            .map(|c| c.params.iter().map(|p| p.name.clone()).collect())
            .or_else(|| {
                (target_fn.params.len() == params.len())
                    .then(|| target_fn.params.iter().map(|p| p.name.clone()).collect())
            }),
        PropertyKind::CheckerSoundness => contract.and_then(|c| {
            if let Some(idx_str) = ob.id.law_name.strip_prefix("ensures_")
                && let Ok(idx) = idx_str.parse::<usize>()
                && let Some(ens) = c.ensures.get(idx)
            {
                let mut names: Vec<String> = c.params.iter().map(|p| p.name.clone()).collect();
                names.push(if ens.binder_name.is_empty() {
                    "result".to_string()
                } else {
                    ens.binder_name.clone()
                });
                Some(names)
            } else {
                let raw_law = ob
                    .id
                    .law_name
                    .strip_prefix("law::")
                    .unwrap_or(&ob.id.law_name);
                module
                    .laws
                    .iter()
                    .find(|l| l.target_contract == c.id && l.name == raw_law)
                    .map(|l| {
                        let mut names: Vec<String> =
                            l.params.iter().map(|p| p.name.clone()).collect();
                        names.push("result".to_string());
                        names
                    })
            }
        }),
        PropertyKind::ContractLaw => contract.and_then(|c| {
            module
                .laws
                .iter()
                .find(|l| l.target_contract == c.id && l.name == ob.id.law_name)
                .map(|l| l.params.iter().map(|p| p.name.clone()).collect())
        }),
        PropertyKind::CheckedConstruct | PropertyKind::UserTheorem => vcl_env
            .defs
            .iter()
            .find(|d| d.id == ob.target_def)
            .map(|d| d.params.iter().map(|(_, n, _)| n.clone()).collect())
            .or_else(|| {
                module
                    .find_function(&ob.id.target_name)
                    .map(|f| f.params.iter().map(|p| p.name.clone()).collect())
            }),
    };

    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(params.len());
    match candidate_names {
        Some(names) if names.len() == params.len() => {
            for (name, (vid, _)) in names.into_iter().zip(params) {
                if !name.is_empty() && seen.insert(name.clone()) {
                    out.push(name);
                } else {
                    let fallback = format!("var_{}", vid.0);
                    seen.insert(fallback.clone());
                    out.push(fallback);
                }
            }
        }
        _ => {
            for (vid, _) in params {
                out.push(format!("var_{}", vid.0));
            }
        }
    }
    out
}

fn prop_contains_forall(prop: &VclProp) -> bool {
    let mut stack = vec![prop];
    while let Some(cur) = stack.pop() {
        match cur {
            VclProp::Forall { .. } => return true,
            VclProp::Not(inner) => stack.push(inner),
            VclProp::And(a, b) | VclProp::Implies(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            VclProp::Eq(_, _) | VclProp::BoolTrue(_) => {}
        }
    }
    false
}

fn prop_to_bool_term(prop: &VclProp) -> Result<VclTerm, &'static str> {
    match prop {
        VclProp::Eq(lhs, rhs) => Ok(VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
            origin: None,
        }),
        VclProp::BoolTrue(t) => Ok(t.clone()),
        VclProp::Not(inner) => Ok(VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr: Box::new(prop_to_bool_term(inner)?),
            origin: None,
        }),
        VclProp::And(a, b) => Ok(VclTerm::and_short_circuit(
            prop_to_bool_term(a)?,
            prop_to_bool_term(b)?,
            None,
        )),
        VclProp::Implies(a, b) => Ok(VclTerm::If {
            cond: Box::new(prop_to_bool_term(a)?),
            then_branch: Box::new(prop_to_bool_term(b)?),
            else_branch: Box::new(VclTerm::bool_lit(true)),
            origin: None,
        }),
        VclProp::Forall { .. } => Err(NESTED_QUANTIFIER_REASON),
    }
}

fn wrap_let_bindings(
    binders: &[(VarId, String, VclType)],
    values: &[VclValue],
    mut body: VclTerm,
) -> VclTerm {
    for ((var, _, ty), val) in binders.iter().zip(values.iter()).rev() {
        body = VclTerm::Let {
            var: *var,
            ty: ty.clone(),
            val: Box::new(VclTerm::Lit {
                value: val.clone(),
                origin: None,
            }),
            body: Box::new(body),
            origin: None,
        };
    }
    body
}

fn is_structural_kernel_error(err: &KernelError) -> bool {
    matches!(
        err,
        KernelError::UnknownDefinition { .. }
            | KernelError::UnknownTypeDecl { .. }
            | KernelError::UnboundVariable { .. }
            | KernelError::TypeMismatch { .. }
            | KernelError::ArityMismatch { .. }
    )
}

fn collect_missing_defs_in_prop(
    prop: &VclProp,
    vcl_env: &VclEnv,
    admitted: &AdmittedEnv,
) -> Vec<String> {
    let mut missing_ids = BTreeSet::new();
    let mut prop_stack = vec![prop];
    let mut term_stack: Vec<&VclTerm> = Vec::new();
    let mut type_stack: Vec<&VclType> = Vec::new();
    let mut val_stack: Vec<&VclValue> = Vec::new();

    while let Some(p) = prop_stack.pop() {
        match p {
            VclProp::Eq(a, b) => {
                term_stack.push(a);
                term_stack.push(b);
            }
            VclProp::BoolTrue(t) => term_stack.push(t),
            VclProp::Not(inner) => prop_stack.push(inner),
            VclProp::And(a, b) | VclProp::Implies(a, b) => {
                prop_stack.push(b);
                prop_stack.push(a);
            }
            VclProp::Forall { ty, body, .. } => {
                type_stack.push(ty);
                prop_stack.push(body);
            }
        }
    }

    while let Some(t) = term_stack.pop() {
        match t {
            VclTerm::Lit { value, .. } => val_stack.push(value),
            VclTerm::Var { .. } => {}
            VclTerm::NoneLit { elem_ty, .. } => type_stack.push(elem_ty),
            VclTerm::Let { ty, val, body, .. } => {
                type_stack.push(ty);
                term_stack.push(body);
                term_stack.push(val);
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
            | VclTerm::CheckedValue { expr, .. } => term_stack.push(expr),
            VclTerm::IntCast {
                expr,
                from_ty,
                to_ty,
                ..
            } => {
                type_stack.push(from_ty);
                type_stack.push(to_ty);
                term_stack.push(expr);
            }
            VclTerm::SomeLit { elem_ty, value, .. } => {
                type_stack.push(elem_ty);
                term_stack.push(value);
            }
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                term_stack.push(rhs);
                term_stack.push(lhs);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                term_stack.push(else_branch);
                term_stack.push(then_branch);
                term_stack.push(cond);
            }
            VclTerm::Call { callee, args, .. } => {
                if admitted.get(*callee).is_none() {
                    missing_ids.insert(*callee);
                }
                for a in args {
                    term_stack.push(a);
                }
            }
            VclTerm::TupleLit { items, .. } | VclTerm::StructLit { fields: items, .. } => {
                for i in items {
                    term_stack.push(i);
                }
            }
            VclTerm::ListLit { elem_ty, items, .. } => {
                type_stack.push(elem_ty);
                for i in items {
                    term_stack.push(i);
                }
            }
            VclTerm::MapLit {
                key_ty,
                val_ty,
                entries,
                ..
            } => {
                type_stack.push(key_ty);
                type_stack.push(val_ty);
                for (k, v) in entries {
                    term_stack.push(k);
                    term_stack.push(v);
                }
            }
            VclTerm::EnumLit { payload, .. } => {
                if let Some(p) = payload {
                    term_stack.push(p);
                }
            }
            VclTerm::StepContinue {
                ret_ty,
                state_ty,
                state: expr,
                ..
            }
            | VclTerm::StepReturn {
                ret_ty,
                state_ty,
                value: expr,
                ..
            } => {
                type_stack.push(ret_ty);
                type_stack.push(state_ty);
                term_stack.push(expr);
            }
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                term_stack.push(scrutinee);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        term_stack.push(g);
                    }
                    term_stack.push(&arm.body);
                }
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListLen { list }
                | VclContainerOp::ListSumInt { list }
                | VclContainerOp::BytesLen { bytes: list }
                | VclContainerOp::BytesIsEmpty { bytes: list }
                | VclContainerOp::BytesToList { bytes: list }
                | VclContainerOp::BytesFromList { list }
                | VclContainerOp::MapLen { map: list }
                | VclContainerOp::MapKeys { map: list }
                | VclContainerOp::MapValues { map: list } => term_stack.push(list),
                VclContainerOp::ListConcat { lhs, rhs }
                | VclContainerOp::ListGet {
                    list: lhs,
                    index: rhs,
                }
                | VclContainerOp::ListContains {
                    list: lhs,
                    elem: rhs,
                }
                | VclContainerOp::ListPush {
                    list: lhs,
                    elem: rhs,
                }
                | VclContainerOp::BytesGet {
                    bytes: lhs,
                    index: rhs,
                }
                | VclContainerOp::MapContains { map: lhs, key: rhs }
                | VclContainerOp::MapGet { map: lhs, key: rhs }
                | VclContainerOp::MapRemove { map: lhs, key: rhs } => {
                    term_stack.push(rhs);
                    term_stack.push(lhs);
                }
                VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                }
                | VclContainerOp::MapSet { map, key, val } => {
                    term_stack.push(val);
                    term_stack.push(key);
                    term_stack.push(map);
                }
            },
            VclTerm::FoldUntil {
                coll,
                init,
                step_def,
                env_args,
                ..
            }
            | VclTerm::ListFold {
                coll,
                init,
                step_def,
                env_args,
                ..
            } => {
                if admitted.get(*step_def).is_none() {
                    missing_ids.insert(*step_def);
                }
                term_stack.push(coll);
                term_stack.push(init);
                for a in env_args {
                    term_stack.push(a);
                }
            }
            VclTerm::ListMap {
                list,
                map_def,
                env_args,
                ..
            }
            | VclTerm::ListFilter {
                list,
                pred_def: map_def,
                env_args,
                ..
            }
            | VclTerm::MapMapValues {
                map: list,
                map_def,
                env_args,
                ..
            } => {
                if admitted.get(*map_def).is_none() {
                    missing_ids.insert(*map_def);
                }
                term_stack.push(list);
                for a in env_args {
                    term_stack.push(a);
                }
            }
            VclTerm::CheckedCheck {
                inner_ty,
                pred,
                expr,
                ..
            }
            | VclTerm::CheckedFromProved {
                inner_ty,
                pred,
                expr,
                ..
            } => {
                type_stack.push(inner_ty);
                if admitted.get(*pred).is_none() {
                    missing_ids.insert(*pred);
                }
                term_stack.push(expr);
            }
        }
    }

    while let Some(ty) = type_stack.pop() {
        match ty {
            VclType::Unit
            | VclType::Bool
            | VclType::Int
            | VclType::I64
            | VclType::U64
            | VclType::U32
            | VclType::U8
            | VclType::Bytes
            | VclType::Struct(_)
            | VclType::Enum(_) => {}
            VclType::Tuple(ts) => {
                for t in ts {
                    type_stack.push(t);
                }
            }
            VclType::Option(t) | VclType::List(t) => type_stack.push(t),
            VclType::Map(k, v) => {
                type_stack.push(k);
                type_stack.push(v);
            }
            VclType::Step { ret_ty, state_ty } => {
                type_stack.push(ret_ty);
                type_stack.push(state_ty);
            }
            VclType::Checked { inner, pred } => {
                if admitted.get(*pred).is_none() {
                    missing_ids.insert(*pred);
                }
                type_stack.push(inner);
            }
        }
    }

    while let Some(v) = val_stack.pop() {
        match v {
            VclValue::Unit
            | VclValue::Bool(_)
            | VclValue::Int(_)
            | VclValue::I64(_)
            | VclValue::U64(_)
            | VclValue::U32(_)
            | VclValue::U8(_)
            | VclValue::Bytes(_) => {}
            VclValue::Tuple(vs) | VclValue::Struct { fields: vs, .. } => {
                for x in vs {
                    val_stack.push(x);
                }
            }
            VclValue::Option { elem_ty, value } => {
                type_stack.push(elem_ty);
                if let Some(inner) = value {
                    val_stack.push(inner);
                }
            }
            VclValue::List { elem_ty, items } => {
                type_stack.push(elem_ty);
                for x in items {
                    val_stack.push(x);
                }
            }
            VclValue::Map {
                key_ty,
                val_ty,
                entries,
            } => {
                type_stack.push(key_ty);
                type_stack.push(val_ty);
                for (k, val) in entries {
                    val_stack.push(k);
                    val_stack.push(val);
                }
            }
            VclValue::Enum { payload, .. } => {
                if let Some(p) = payload {
                    val_stack.push(p);
                }
            }
            VclValue::Step {
                ret_ty,
                state_ty,
                payload,
                ..
            } => {
                type_stack.push(ret_ty);
                type_stack.push(state_ty);
                val_stack.push(payload);
            }
            VclValue::Checked {
                inner_ty,
                pred,
                value,
            } => {
                type_stack.push(inner_ty);
                if admitted.get(*pred).is_none() {
                    missing_ids.insert(*pred);
                }
                val_stack.push(value);
            }
        }
    }

    missing_ids
        .into_iter()
        .map(|id| {
            vcl_env
                .defs
                .iter()
                .find(|d| d.id == id)
                .map(|d| d.name.clone())
                .unwrap_or_else(|| format!("Def#{}", id.0))
        })
        .collect()
}

enum AssignmentSource {
    Product(Vec<Vec<VclValue>>),
    ExplicitRows(Vec<Vec<VclValue>>),
}

struct BinderPlan {
    summaries: Vec<DomainBoundSummary>,
    source: AssignmentSource,
    truncated: bool,
    eval_errors: Vec<String>,
}

struct GeneratedDomain {
    values: Vec<VclValue>,
    summary: String,
    exhaustive: bool,
    truncated: bool,
    eval_errors: Vec<String>,
}

#[allow(clippy::too_many_arguments)]
fn build_binder_plan(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    admitted_prefix: &AdmittedEnv,
    binders: &[(VarId, String, VclType)],
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    budget: SearchBudget,
) -> BinderPlan {
    let per_binder_cap = (budget.max_inputs.max(1) as usize).min(MAX_EXPLICIT_BINDER_CAP);

    if binders.is_empty() {
        return BinderPlan {
            summaries: Vec::new(),
            source: AssignmentSource::ExplicitRows(vec![Vec::new()]),
            truncated: false,
            eval_errors: Vec::new(),
        };
    }

    // Handle `ExplicitPoints` when all binders align with the supplied points.
    if let Some(InputDomainSpec::ExplicitPoints {
        param_names,
        points,
        display,
    }) = input_domain
        && let Some(binder_to_point_idx) =
            align_explicit_points(module, target_fn, vcl_env, binders, param_names)
    {
        let mut rows = Vec::new();
        let mut eval_errors = Vec::new();
        let mut truncated = false;

        for pt in points {
            if rows.len() >= per_binder_cap {
                truncated = true;
                break;
            }
            let mut row = Vec::with_capacity(binders.len());
            let mut ok = true;
            for (b_idx, (_, b_name, b_ty)) in binders.iter().enumerate() {
                let p_idx = binder_to_point_idx[b_idx];
                match sir_val_for_vcl_type(module, vcl_env, &pt[p_idx], b_ty) {
                    Ok(v) => row.push(v),
                    Err(e) => {
                        eval_errors.push(format!("explicit point for '{b_name}': {e}"));
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                rows.push(row);
            }
        }

        let summaries = binders
            .iter()
            .map(|(_, name, ty)| DomainBoundSummary {
                binder: name.clone(),
                ty: format_vcl_type_pretty(ty, vcl_env),
                domain: format!("explicit points ({display})"),
                exhaustive: false,
            })
            .collect();

        return BinderPlan {
            summaries,
            source: AssignmentSource::ExplicitRows(rows),
            truncated,
            eval_errors,
        };
    }

    let matched_scalars = match input_domain {
        Some(InputDomainSpec::Product { param_domains }) => {
            align_product_domains(target_fn, binders, param_domains)
        }
        _ => vec![None; binders.len()],
    };

    let explicit_col_values = match input_domain {
        Some(InputDomainSpec::ExplicitPoints {
            param_names,
            points,
            ..
        }) => extract_matching_explicit_columns(module, vcl_env, binders, param_names, points),
        _ => vec![None; binders.len()],
    };

    let mut summaries = Vec::with_capacity(binders.len());
    let mut columns = Vec::with_capacity(binders.len());
    let mut eval_errors = Vec::new();
    let mut any_truncated = false;

    for (idx, (_, name, ty)) in binders.iter().enumerate() {
        let generated = if let Some(scalar) = matched_scalars[idx] {
            generate_domain_from_scalar(
                scalar,
                ty,
                vcl_env,
                admitted_prefix,
                per_binder_cap,
                budget.fuel_per_eval,
            )
        } else if let Some((vals, summary)) = &explicit_col_values[idx] {
            GeneratedDomain {
                values: vals.clone(),
                summary: summary.clone(),
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        } else {
            generate_domain_for_type(
                ty,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                per_binder_cap,
                0,
                budget.fuel_per_eval,
            )
        };

        any_truncated |= generated.truncated;
        eval_errors.extend(generated.eval_errors);
        summaries.push(DomainBoundSummary {
            binder: name.clone(),
            ty: format_vcl_type_pretty(ty, vcl_env),
            domain: generated.summary,
            exhaustive: generated.exhaustive,
        });
        columns.push(generated.values);
    }

    BinderPlan {
        summaries,
        source: AssignmentSource::Product(columns),
        truncated: any_truncated,
        eval_errors,
    }
}

fn scalar_matches_vcl_type(scalar: &ScalarDomain, vcl_ty: &VclType) -> bool {
    let s_vcl = lower_val_type(&scalar.ty());
    match vcl_ty {
        VclType::Checked { inner, .. } => s_vcl == **inner,
        _ => s_vcl == *vcl_ty,
    }
}

fn align_product_domains<'a>(
    target_fn: &SirFunction,
    binders: &[(VarId, String, VclType)],
    param_domains: &'a [(String, ScalarDomain)],
) -> Vec<Option<&'a ScalarDomain>> {
    let mut out = vec![None; binders.len()];

    // 1. Exact 1-to-1 match by binder name and compatible type.
    if param_domains.len() == binders.len() {
        let mut by_name = Vec::with_capacity(binders.len());
        let mut all_ok = true;
        for (_, bname, bty) in binders {
            if let Some((_, dom)) = param_domains
                .iter()
                .find(|(pname, d)| pname == bname && scalar_matches_vcl_type(d, bty))
            {
                by_name.push(Some(dom));
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            return by_name;
        }
    }

    // 2. Candidate-order `via` mapping into contract binder order.
    if let Some(via) = &target_fn.via
        && param_domains.len() == target_fn.params.len()
        && binders.len() == via.contract_param_map.len()
    {
        let cand_names: Vec<&str> = target_fn.params.iter().map(|p| p.name.as_str()).collect();
        let dom_names: Vec<&str> = param_domains.iter().map(|(n, _)| n.as_str()).collect();
        if dom_names == cand_names {
            let mut permuted = Vec::with_capacity(binders.len());
            let mut all_ok = true;
            for (b_idx, (_, _, bty)) in binders.iter().enumerate() {
                let c_idx = via.contract_param_map[b_idx];
                let dom = &param_domains[c_idx].1;
                if scalar_matches_vcl_type(dom, bty) {
                    permuted.push(Some(dom));
                } else {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                return permuted;
            }
        }
    }

    // 3. Positional fallback when lengths and types match.
    if param_domains.len() == binders.len()
        && param_domains
            .iter()
            .zip(binders)
            .all(|((_, dom), (_, _, bty))| scalar_matches_vcl_type(dom, bty))
    {
        return param_domains.iter().map(|(_, d)| Some(d)).collect();
    }

    // 4. Partial name+type matching (e.g., CheckerSoundness adds `result` at the end).
    for (i, (_, bname, bty)) in binders.iter().enumerate() {
        let mut matches: Vec<&ScalarDomain> = param_domains
            .iter()
            .filter(|(pname, d)| pname == bname && scalar_matches_vcl_type(d, bty))
            .map(|(_, d)| d)
            .collect();
        if matches.len() == 1 {
            out[i] = matches.pop();
        }
    }
    out
}

fn align_explicit_points(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    binders: &[(VarId, String, VclType)],
    param_names: &[String],
) -> Option<Vec<usize>> {
    if param_names.len() != binders.len() {
        return None;
    }

    // 1. Match by binder name.
    let mut name_map = Vec::with_capacity(binders.len());
    let mut all_named = true;
    for (_, bname, _) in binders {
        if let Some(pos) = param_names.iter().position(|pn| pn == bname) {
            name_map.push(pos);
        } else {
            all_named = false;
            break;
        }
    }
    if all_named {
        let unique: BTreeSet<usize> = name_map.iter().copied().collect();
        if unique.len() == binders.len() {
            return Some(name_map);
        }
    }

    // 2. Match via `via.contract_param_map` when points are in candidate parameter order.
    if let Some(via) = &target_fn.via
        && target_fn.params.len() == param_names.len()
        && via.contract_param_map.len() == binders.len()
    {
        let cand_names: Vec<&str> = target_fn.params.iter().map(|p| p.name.as_str()).collect();
        let dom_names: Vec<&str> = param_names.iter().map(String::as_str).collect();
        if dom_names == cand_names {
            let compatible = binders.iter().enumerate().all(|(b_idx, (_, _, bty))| {
                let p_idx = via.contract_param_map[b_idx];
                vcl_ty_compatible_with_sir(module, vcl_env, bty, &target_fn.params[p_idx].ty)
            });
            if compatible {
                return Some(via.contract_param_map.clone());
            }
        }
    }

    // 3. Positional match if `target_fn` params align in length and type.
    if target_fn.params.len() == binders.len()
        && binders
            .iter()
            .zip(&target_fn.params)
            .all(|((_, _, bty), sp)| vcl_ty_compatible_with_sir(module, vcl_env, bty, &sp.ty))
    {
        return Some((0..binders.len()).collect());
    }

    None
}

fn extract_matching_explicit_columns(
    module: &SirModule,
    vcl_env: &VclEnv,
    binders: &[(VarId, String, VclType)],
    param_names: &[String],
    points: &[Vec<SirValue>],
) -> Vec<Option<(Vec<VclValue>, String)>> {
    let mut out = vec![None; binders.len()];
    for (b_idx, (_, bname, bty)) in binders.iter().enumerate() {
        let Some(col_idx) = param_names.iter().position(|pn| pn == bname) else {
            continue;
        };
        let mut seen = BTreeSet::new();
        let mut vals = Vec::new();
        let mut all_ok = !points.is_empty();
        for pt in points {
            let Some(sv) = pt.get(col_idx) else {
                all_ok = false;
                break;
            };
            match sir_val_for_vcl_type(module, vcl_env, sv, bty) {
                Ok(vv) => {
                    if seen.insert(vv.clone()) {
                        vals.push(vv);
                    }
                }
                Err(_) => {
                    all_ok = false;
                    break;
                }
            }
        }
        if all_ok && !vals.is_empty() {
            let desc = format!("explicit sample column ({} distinct)", vals.len());
            out[b_idx] = Some((vals, desc));
        }
    }
    out
}

fn vcl_ty_compatible_with_sir(
    module: &SirModule,
    vcl_env: &VclEnv,
    vcl_ty: &VclType,
    sir_ty: &ValType,
) -> bool {
    if lower_val_type(sir_ty) == *vcl_ty {
        return true;
    }
    match (vcl_ty, sir_ty) {
        (VclType::Struct(vsid), ValType::Struct(ssid, sname)) => {
            vsid.0 == ssid.0
                || vcl_env
                    .structs
                    .iter()
                    .find(|s| s.id == *vsid)
                    .is_some_and(|s| &s.name == sname)
                || module
                    .struct_decl(*ssid)
                    .is_some_and(|s| &s.name == sname && s.id.0 == vsid.0)
        }
        (VclType::Enum(veid), ValType::Enum(seid, ename)) => {
            veid.0 == seid.0
                || vcl_env
                    .enums
                    .iter()
                    .find(|e| e.id == *veid)
                    .is_some_and(|e| &e.name == ename)
        }
        _ => false,
    }
}

fn sir_val_for_vcl_type(
    module: &SirModule,
    vcl_env: &VclEnv,
    sv: &SirValue,
    target_ty: &VclType,
) -> Result<VclValue, String> {
    let val_ty = vcl_ty_to_val_type(module, vcl_env, target_ty)?;
    let vcl_val = sir_to_vcl_val_in_module(module, sv, &val_ty);
    if vcl_val.ty() != *target_ty {
        return Err(format!(
            "value '{sv}' converted to type {}, expected {}",
            vcl_val.ty(),
            target_ty
        ));
    }
    Ok(vcl_val)
}

fn generate_domain_from_scalar(
    scalar: &ScalarDomain,
    target_ty: &VclType,
    vcl_env: &VclEnv,
    admitted_prefix: &AdmittedEnv,
    per_binder_cap: usize,
    fuel: u64,
) -> GeneratedDomain {
    let mut values = Vec::new();
    let mut truncated = false;
    let mut exhaustive;
    let mut summary = scalar.display_str().to_string();

    match scalar {
        ScalarDomain::Bool { values: bools, .. } => {
            exhaustive = true;
            for &b in bools {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::Bool(b));
            }
        }
        ScalarDomain::IntRange { min, max, .. } => {
            let total = (max - min) + BigInt::from(1);
            let cap_big = BigInt::from(per_binder_cap);
            exhaustive = total <= cap_big;
            let mut cur = min.clone();
            while &cur <= max {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::Int(cur.clone()));
                cur += 1;
            }
            if truncated {
                summary = format!("{summary} (truncated to {per_binder_cap})");
            }
        }
        ScalarDomain::U64Range { min, max, .. } => {
            let total = (u128::from(*max) - u128::from(*min)) + 1;
            exhaustive = total <= per_binder_cap as u128;
            let mut cur = *min;
            loop {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::U64(cur));
                if cur == *max {
                    break;
                }
                cur += 1;
            }
            if truncated {
                summary = format!("{summary} (truncated to {per_binder_cap})");
            }
        }
        ScalarDomain::I64Range { min, max, .. } => {
            let total = (*max as i128 - *min as i128) + 1;
            exhaustive = total <= per_binder_cap as i128;
            let mut cur = *min;
            loop {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::I64(cur));
                if cur == *max {
                    break;
                }
                cur += 1;
            }
            if truncated {
                summary = format!("{summary} (truncated to {per_binder_cap})");
            }
        }
        ScalarDomain::U32Range { min, max, .. } => {
            let total = (u64::from(*max) - u64::from(*min)) + 1;
            exhaustive = total <= per_binder_cap as u64;
            let mut cur = *min;
            loop {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::U32(cur));
                if cur == *max {
                    break;
                }
                cur += 1;
            }
            if truncated {
                summary = format!("{summary} (truncated to {per_binder_cap})");
            }
        }
        ScalarDomain::U8Range { min, max, .. } => {
            let total = (u16::from(*max) - u16::from(*min)) + 1;
            exhaustive = total <= per_binder_cap as u16;
            let mut cur = *min;
            loop {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    exhaustive = false;
                    break;
                }
                values.push(VclValue::U8(cur));
                if cur == *max {
                    break;
                }
                cur += 1;
            }
            if truncated {
                summary = format!("{summary} (truncated to {per_binder_cap})");
            }
        }
    }

    if let VclType::Checked { inner, pred } = target_ty {
        let (filtered, pred_errors) =
            filter_checked_candidates(values, inner, *pred, vcl_env, admitted_prefix, fuel);
        let ok = exhaustive && pred_errors.is_empty();
        return GeneratedDomain {
            values: filtered,
            summary: format!("Checked<{summary}, {}>", def_name_in_env(vcl_env, *pred)),
            exhaustive: ok,
            truncated,
            eval_errors: pred_errors,
        };
    }

    GeneratedDomain {
        values,
        summary,
        exhaustive,
        truncated,
        eval_errors: Vec::new(),
    }
}

#[allow(clippy::too_many_arguments)]
fn generate_domain_for_type(
    ty: &VclType,
    module: &SirModule,
    vcl_env: &VclEnv,
    admitted_prefix: &AdmittedEnv,
    sampling_profile: Option<&SamplingProfile>,
    per_binder_cap: usize,
    depth: usize,
    fuel: u64,
) -> GeneratedDomain {
    match ty {
        VclType::Unit => GeneratedDomain {
            values: vec![VclValue::Unit],
            summary: "()".to_string(),
            exhaustive: true,
            truncated: false,
            eval_errors: Vec::new(),
        },
        VclType::Bool => {
            let all = [VclValue::Bool(false), VclValue::Bool(true)];
            let take = all.len().min(per_binder_cap);
            let truncated = take < all.len();
            GeneratedDomain {
                values: all[..take].to_vec(),
                summary: "false..=true".to_string(),
                exhaustive: !truncated,
                truncated,
                eval_errors: Vec::new(),
            }
        }
        VclType::Int => {
            let raw: Vec<i64> = if let Some(prof) = sampling_profile {
                let mut xs = Vec::new();
                for n in prof.balance_min..=prof.balance_max {
                    xs.push(n);
                    if xs.len() >= per_binder_cap {
                        break;
                    }
                }
                xs
            } else {
                vec![0, 1, -1, 2, -2]
            };
            let take = raw.len().min(per_binder_cap);
            let summary = if let Some(prof) = sampling_profile {
                format!("sampled Int ({}..={})", prof.balance_min, prof.balance_max)
            } else {
                "sampled Int [0, 1, -1, 2, -2]".to_string()
            };
            GeneratedDomain {
                values: raw[..take]
                    .iter()
                    .copied()
                    .map(BigInt::from)
                    .map(VclValue::Int)
                    .collect(),
                summary,
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::U64 => {
            let mut keys: Vec<u64> = if let Some(prof) = sampling_profile {
                prof.u64_keys.clone()
            } else {
                vec![0, 1, 2]
            };
            let mut dedup = Vec::new();
            let mut seen = BTreeSet::new();
            for k in keys.drain(..) {
                if seen.insert(k) {
                    dedup.push(k);
                }
            }
            let take = dedup.len().min(per_binder_cap);
            let summary = format!("sampled u64 {:?}", &dedup[..take]);
            GeneratedDomain {
                values: dedup[..take].iter().copied().map(VclValue::U64).collect(),
                summary,
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::I64 => {
            let raw = [0i64, 1, -1, 2, -2];
            let take = raw.len().min(per_binder_cap);
            GeneratedDomain {
                values: raw[..take].iter().copied().map(VclValue::I64).collect(),
                summary: format!("sampled i64 {:?}", &raw[..take]),
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::U32 => {
            let raw = [0u32, 1, 2, 3];
            let take = raw.len().min(per_binder_cap);
            GeneratedDomain {
                values: raw[..take].iter().copied().map(VclValue::U32).collect(),
                summary: format!("sampled u32 {:?}", &raw[..take]),
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::U8 => {
            let raw = [0u8, 1, 2, 255];
            let take = raw.len().min(per_binder_cap);
            GeneratedDomain {
                values: raw[..take].iter().copied().map(VclValue::U8).collect(),
                summary: format!("sampled u8 {:?}", &raw[..take]),
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::Bytes => {
            let raw: Vec<Vec<u8>> = vec![vec![], vec![0], vec![1, 2]];
            let take = raw.len().min(per_binder_cap);
            GeneratedDomain {
                values: raw.into_iter().take(take).map(VclValue::Bytes).collect(),
                summary: "sampled Bytes".to_string(),
                exhaustive: false,
                truncated: false,
                eval_errors: Vec::new(),
            }
        }
        VclType::Tuple(elem_tys) => {
            if elem_tys.is_empty() {
                return GeneratedDomain {
                    values: vec![VclValue::Tuple(vec![])],
                    summary: "()".to_string(),
                    exhaustive: true,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            if depth >= MAX_DOMAIN_DEPTH {
                return GeneratedDomain {
                    values: Vec::new(),
                    summary: "tuple (depth limit)".to_string(),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let mut elem_domains = Vec::with_capacity(elem_tys.len());
            let mut eval_errors = Vec::new();
            for ety in elem_tys {
                let d = generate_domain_for_type(
                    ety,
                    module,
                    vcl_env,
                    admitted_prefix,
                    sampling_profile,
                    per_binder_cap,
                    depth + 1,
                    fuel,
                );
                eval_errors.extend(d.eval_errors.clone());
                elem_domains.push(d);
            }
            let all_elem_exh = elem_domains.iter().all(|d| d.exhaustive && !d.truncated);
            let lists: Vec<Vec<VclValue>> = elem_domains.iter().map(|d| d.values.clone()).collect();
            let (rows, prod_truncated) = bounded_product_rows(&lists, per_binder_cap);
            let elem_descs: Vec<String> = elem_domains.into_iter().map(|d| d.summary).collect();
            GeneratedDomain {
                values: rows.into_iter().map(VclValue::Tuple).collect(),
                summary: format!("({})", elem_descs.join(", ")),
                exhaustive: all_elem_exh && !prod_truncated,
                truncated: prod_truncated,
                eval_errors,
            }
        }
        VclType::Option(inner) => {
            if depth >= MAX_DOMAIN_DEPTH {
                return GeneratedDomain {
                    values: vec![VclValue::Option {
                        elem_ty: (**inner).clone(),
                        value: None,
                    }],
                    summary: "Option (depth limit)".to_string(),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let inner_dom = generate_domain_for_type(
                inner,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                per_binder_cap.saturating_sub(1).max(1),
                depth + 1,
                fuel,
            );
            let mut values = Vec::new();
            let mut truncated = inner_dom.truncated;
            if per_binder_cap > 0 {
                values.push(VclValue::Option {
                    elem_ty: (**inner).clone(),
                    value: None,
                });
            } else {
                truncated = true;
            }
            for iv in inner_dom.values {
                if values.len() >= per_binder_cap {
                    truncated = true;
                    break;
                }
                values.push(VclValue::Option {
                    elem_ty: (**inner).clone(),
                    value: Some(Box::new(iv)),
                });
            }
            GeneratedDomain {
                values,
                summary: format!("Option<{}>", inner_dom.summary),
                exhaustive: inner_dom.exhaustive && !truncated,
                truncated,
                eval_errors: inner_dom.eval_errors,
            }
        }
        VclType::Struct(sid) => {
            let Some(sdecl) = vcl_env.structs.iter().find(|s| s.id == *sid) else {
                return GeneratedDomain {
                    values: Vec::new(),
                    summary: format!("unknown Struct#{}", sid.0),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: vec![format!("unknown struct id {}", sid.0)],
                };
            };
            if sdecl.fields.is_empty() {
                return GeneratedDomain {
                    values: vec![VclValue::Struct {
                        id: *sid,
                        fields: Vec::new(),
                    }],
                    summary: format!("{} {{}}", sdecl.name),
                    exhaustive: true,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            if depth >= MAX_DOMAIN_DEPTH {
                return GeneratedDomain {
                    values: Vec::new(),
                    summary: format!("{} (depth limit)", sdecl.name),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let mut field_domains = Vec::with_capacity(sdecl.fields.len());
            let mut eval_errors = Vec::new();
            for (fname, fty) in &sdecl.fields {
                let d = if let Some(prof) = sampling_profile
                    && fname == "amount"
                    && *fty == VclType::Int
                {
                    let mut vals = Vec::new();
                    let mut seen = BTreeSet::new();
                    for &n in &prof.tx_amounts {
                        if seen.insert(n) {
                            vals.push(VclValue::Int(BigInt::from(n)));
                        }
                    }
                    GeneratedDomain {
                        values: vals,
                        summary: format!("sampled tx_amounts {:?}", prof.tx_amounts),
                        exhaustive: false,
                        truncated: false,
                        eval_errors: Vec::new(),
                    }
                } else {
                    generate_domain_for_type(
                        fty,
                        module,
                        vcl_env,
                        admitted_prefix,
                        sampling_profile,
                        per_binder_cap,
                        depth + 1,
                        fuel,
                    )
                };
                eval_errors.extend(d.eval_errors.clone());
                field_domains.push((fname.clone(), d));
            }
            let all_fields_exh = field_domains
                .iter()
                .all(|(_, d)| d.exhaustive && !d.truncated);
            let lists: Vec<Vec<VclValue>> = field_domains
                .iter()
                .map(|(_, d)| d.values.clone())
                .collect();
            let (rows, prod_truncated) = bounded_product_rows(&lists, per_binder_cap);
            let field_descs: Vec<String> = field_domains
                .into_iter()
                .map(|(n, d)| format!("{n}: {}", d.summary))
                .collect();
            GeneratedDomain {
                values: rows
                    .into_iter()
                    .map(|fields| VclValue::Struct { id: *sid, fields })
                    .collect(),
                summary: format!("{} {{ {} }}", sdecl.name, field_descs.join(", ")),
                exhaustive: all_fields_exh && !prod_truncated,
                truncated: prod_truncated,
                eval_errors,
            }
        }
        VclType::Enum(eid) => {
            let Some(edecl) = vcl_env.enums.iter().find(|e| e.id == *eid) else {
                return GeneratedDomain {
                    values: Vec::new(),
                    summary: format!("unknown Enum#{}", eid.0),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: vec![format!("unknown enum id {}", eid.0)],
                };
            };
            let mut values = Vec::new();
            let mut eval_errors = Vec::new();
            let mut all_variants_exh = true;
            let mut truncated = false;
            let mut variant_descs = Vec::new();

            for (vidx, (vname, pty_opt)) in edecl.variants.iter().enumerate() {
                match pty_opt {
                    None => {
                        variant_descs.push(vname.clone());
                        if values.len() >= per_binder_cap {
                            truncated = true;
                            all_variants_exh = false;
                        } else {
                            values.push(VclValue::Enum {
                                id: *eid,
                                variant_idx: vidx,
                                payload: None,
                            });
                        }
                    }
                    Some(pty) => {
                        if depth >= MAX_DOMAIN_DEPTH {
                            all_variants_exh = false;
                            variant_descs.push(format!("{vname}(...)"));
                            continue;
                        }
                        let pdom = generate_domain_for_type(
                            pty,
                            module,
                            vcl_env,
                            admitted_prefix,
                            sampling_profile,
                            per_binder_cap,
                            depth + 1,
                            fuel,
                        );
                        eval_errors.extend(pdom.eval_errors);
                        if !pdom.exhaustive || pdom.truncated {
                            all_variants_exh = false;
                        }
                        variant_descs.push(format!("{vname}({})", pdom.summary));
                        for pv in pdom.values {
                            if values.len() >= per_binder_cap {
                                truncated = true;
                                all_variants_exh = false;
                                break;
                            }
                            values.push(VclValue::Enum {
                                id: *eid,
                                variant_idx: vidx,
                                payload: Some(Box::new(pv)),
                            });
                        }
                    }
                }
            }

            GeneratedDomain {
                values,
                summary: format!("enum {} {{ {} }}", edecl.name, variant_descs.join(" | ")),
                exhaustive: all_variants_exh && !truncated,
                truncated,
                eval_errors,
            }
        }
        VclType::List(elem_ty) => {
            let empty_list = VclValue::List {
                elem_ty: (**elem_ty).clone(),
                items: Vec::new(),
            };
            if depth >= MAX_DOMAIN_DEPTH || per_binder_cap <= 1 {
                return GeneratedDomain {
                    values: if per_binder_cap == 0 {
                        Vec::new()
                    } else {
                        vec![empty_list]
                    },
                    summary: format!("sampled List<{}>", format_vcl_type_pretty(elem_ty, vcl_env)),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let max_items = per_binder_cap.min(16);
            let max_len = sampling_profile.map_or(1, |p| p.list_max_len.min(2));
            let elem_dom = generate_domain_for_type(
                elem_ty,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                6,
                depth + 1,
                fuel,
            );
            let mut lists = vec![empty_list];
            let mut cur_level: Vec<Vec<VclValue>> = vec![Vec::new()];
            for _len in 1..=max_len {
                let mut next_level = Vec::new();
                'build: for prefix in &cur_level {
                    for elem in elem_dom.values.iter().take(6) {
                        if lists.len() >= max_items {
                            break 'build;
                        }
                        let mut row = prefix.clone();
                        row.push(elem.clone());
                        lists.push(VclValue::List {
                            elem_ty: (**elem_ty).clone(),
                            items: row.clone(),
                        });
                        next_level.push(row);
                    }
                }
                cur_level = next_level;
            }
            GeneratedDomain {
                summary: format!(
                    "sampled List<{}> (len <= {max_len}, {} lists)",
                    format_vcl_type_pretty(elem_ty, vcl_env),
                    lists.len()
                ),
                values: lists,
                exhaustive: false,
                truncated: false,
                eval_errors: elem_dom.eval_errors,
            }
        }
        VclType::Map(key_ty, val_ty) => {
            let empty_map = VclValue::Map {
                key_ty: (**key_ty).clone(),
                val_ty: (**val_ty).clone(),
                entries: BTreeMap::new(),
            };
            if depth >= MAX_DOMAIN_DEPTH || per_binder_cap <= 1 {
                return GeneratedDomain {
                    values: if per_binder_cap == 0 {
                        Vec::new()
                    } else {
                        vec![empty_map]
                    },
                    summary: format!(
                        "sampled Map<{}, {}>",
                        format_vcl_type_pretty(key_ty, vcl_env),
                        format_vcl_type_pretty(val_ty, vcl_env)
                    ),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let max_maps = per_binder_cap.min(24);
            if let Some(prof) = sampling_profile
                && let Ok(sir_map_ty) = vcl_ty_to_val_type(module, vcl_env, ty)
            {
                let sampled_sir = prof.sample_type(module, &sir_map_ty, max_maps);
                let mut seen = BTreeSet::new();
                let mut maps = Vec::new();
                if seen.insert(empty_map.clone()) {
                    maps.push(empty_map.clone());
                }
                for sv in sampled_sir {
                    if maps.len() >= max_maps {
                        break;
                    }
                    let vv = sir_to_vcl_val_in_module(module, &sv, &sir_map_ty);
                    if vv.ty() == *ty && seen.insert(vv.clone()) {
                        maps.push(vv);
                    }
                }
                return GeneratedDomain {
                    summary: format!(
                        "sampled Map<{}, {}> ({} maps)",
                        format_vcl_type_pretty(key_ty, vcl_env),
                        format_vcl_type_pretty(val_ty, vcl_env),
                        maps.len()
                    ),
                    values: maps,
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }

            let key_dom = generate_domain_for_type(
                key_ty,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                3,
                depth + 1,
                fuel,
            );
            let val_dom = generate_domain_for_type(
                val_ty,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                3,
                depth + 1,
                fuel,
            );
            let mut eval_errors = key_dom.eval_errors;
            eval_errors.extend(val_dom.eval_errors);

            let mut seen = BTreeSet::new();
            let mut maps = Vec::new();
            if seen.insert(empty_map.clone()) {
                maps.push(empty_map);
            }
            let keys: Vec<&VclValue> = key_dom.values.iter().take(3).collect();
            let vals: Vec<&VclValue> = val_dom.values.iter().take(3).collect();

            'one: for k in &keys {
                for v in &vals {
                    if maps.len() >= max_maps {
                        break 'one;
                    }
                    let mv = VclValue::Map {
                        key_ty: (**key_ty).clone(),
                        val_ty: (**val_ty).clone(),
                        entries: BTreeMap::from([((*k).clone(), (*v).clone())]),
                    };
                    if seen.insert(mv.clone()) {
                        maps.push(mv);
                    }
                }
            }
            if keys.len() >= 2 && maps.len() < max_maps {
                'two: for v0 in &vals {
                    for v1 in &vals {
                        if maps.len() >= max_maps {
                            break 'two;
                        }
                        let mv = VclValue::Map {
                            key_ty: (**key_ty).clone(),
                            val_ty: (**val_ty).clone(),
                            entries: BTreeMap::from([
                                (keys[0].clone(), (*v0).clone()),
                                (keys[1].clone(), (*v1).clone()),
                            ]),
                        };
                        if seen.insert(mv.clone()) {
                            maps.push(mv);
                        }
                    }
                }
            }

            GeneratedDomain {
                summary: format!(
                    "sampled Map<{}, {}> ({} maps)",
                    format_vcl_type_pretty(key_ty, vcl_env),
                    format_vcl_type_pretty(val_ty, vcl_env),
                    maps.len()
                ),
                values: maps,
                exhaustive: false,
                truncated: false,
                eval_errors,
            }
        }
        VclType::Checked { inner, pred } => {
            if depth >= MAX_DOMAIN_DEPTH {
                return GeneratedDomain {
                    values: Vec::new(),
                    summary: format!(
                        "Checked<{}, {}> (depth limit)",
                        format_vcl_type_pretty(inner, vcl_env),
                        def_name_in_env(vcl_env, *pred)
                    ),
                    exhaustive: false,
                    truncated: false,
                    eval_errors: Vec::new(),
                };
            }
            let inner_dom = generate_domain_for_type(
                inner,
                module,
                vcl_env,
                admitted_prefix,
                sampling_profile,
                per_binder_cap,
                depth + 1,
                fuel,
            );
            let (filtered, pred_errors) = filter_checked_candidates(
                inner_dom.values,
                inner,
                *pred,
                vcl_env,
                admitted_prefix,
                fuel,
            );
            let mut eval_errors = inner_dom.eval_errors;
            let pred_ok = pred_errors.is_empty();
            eval_errors.extend(pred_errors);
            GeneratedDomain {
                summary: format!(
                    "Checked<{}, {}> ({} valid)",
                    inner_dom.summary,
                    def_name_in_env(vcl_env, *pred),
                    filtered.len()
                ),
                values: filtered,
                exhaustive: inner_dom.exhaustive && !inner_dom.truncated && pred_ok,
                truncated: inner_dom.truncated,
                eval_errors,
            }
        }
        VclType::Step { .. } => GeneratedDomain {
            values: Vec::new(),
            summary: format_vcl_type_pretty(ty, vcl_env),
            exhaustive: false,
            truncated: false,
            eval_errors: vec!["Step binder type is not supported for local sampling".to_string()],
        },
    }
}

fn filter_checked_candidates(
    candidates: Vec<VclValue>,
    inner_ty: &VclType,
    pred: DefId,
    vcl_env: &VclEnv,
    admitted_prefix: &AdmittedEnv,
    fuel: u64,
) -> (Vec<VclValue>, Vec<String>) {
    if admitted_prefix.get(pred).is_none() {
        return (
            Vec::new(),
            vec![format!(
                "Checked predicate '{}' is not admitted in prefix",
                def_name_in_env(vcl_env, pred)
            )],
        );
    }

    let mut valid = Vec::new();
    let mut errors = Vec::new();
    for iv in candidates {
        let call = VclTerm::Call {
            callee: pred,
            args: vec![VclTerm::Lit {
                value: iv.clone(),
                origin: None,
            }],
            origin: None,
        };
        match eval_closed(admitted_prefix, &call, fuel) {
            Ok((VclValue::Bool(true), _)) => valid.push(VclValue::Checked {
                inner_ty: inner_ty.clone(),
                pred,
                value: Box::new(iv),
            }),
            Ok((VclValue::Bool(false), _)) => {}
            Ok((other, _)) => errors.push(format!(
                "Checked predicate '{}' returned non-Bool '{}'",
                def_name_in_env(vcl_env, pred),
                other
            )),
            Err(e) => errors.push(format!(
                "Checked predicate '{}' evaluation failed: {e}",
                def_name_in_env(vcl_env, pred)
            )),
        }
    }
    (valid, errors)
}

fn bounded_product_rows(lists: &[Vec<VclValue>], cap: usize) -> (Vec<Vec<VclValue>>, bool) {
    if cap == 0 {
        return (Vec::new(), !lists.iter().any(Vec::is_empty));
    }
    let mut acc: Vec<Vec<VclValue>> = vec![Vec::new()];
    let mut truncated = false;
    for col in lists {
        if col.is_empty() {
            return (Vec::new(), false);
        }
        let mut next = Vec::new();
        'outer: for prefix in &acc {
            for val in col {
                if next.len() >= cap {
                    truncated = true;
                    break 'outer;
                }
                let mut row = prefix.clone();
                row.push(val.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    (acc, truncated)
}

enum AssignmentIter<'a> {
    Product {
        columns: &'a [Vec<VclValue>],
        indices: Vec<usize>,
        done: bool,
        emitted: u64,
        limit: u64,
        truncated: bool,
    },
    Explicit {
        rows: &'a [Vec<VclValue>],
        cursor: usize,
        limit: u64,
        truncated: bool,
    },
}

impl<'a> AssignmentIter<'a> {
    fn new(source: &'a AssignmentSource, max_inputs: u64) -> Self {
        match source {
            AssignmentSource::Product(columns) => {
                let empty = columns.is_empty() || columns.iter().any(Vec::is_empty);
                let truncated = !empty && max_inputs == 0;
                Self::Product {
                    columns,
                    indices: vec![0; columns.len()],
                    done: empty || max_inputs == 0,
                    emitted: 0,
                    limit: max_inputs,
                    truncated,
                }
            }
            AssignmentSource::ExplicitRows(rows) => {
                let truncated = (rows.len() as u64) > max_inputs;
                Self::Explicit {
                    rows,
                    cursor: 0,
                    limit: max_inputs,
                    truncated,
                }
            }
        }
    }

    fn was_truncated(&self) -> bool {
        match self {
            AssignmentIter::Product { truncated, .. }
            | AssignmentIter::Explicit { truncated, .. } => *truncated,
        }
    }
}

impl Iterator for AssignmentIter<'_> {
    type Item = Vec<VclValue>;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            AssignmentIter::Product {
                columns,
                indices,
                done,
                emitted,
                limit,
                truncated,
            } => {
                if *done {
                    return None;
                }
                if *emitted >= *limit {
                    *done = true;
                    *truncated = true;
                    return None;
                }
                let row: Vec<VclValue> = columns
                    .iter()
                    .zip(indices.iter())
                    .map(|(col, &idx)| col[idx].clone())
                    .collect();
                *emitted += 1;

                // Advance mixed-radix odometer from rightmost dimension.
                let mut advanced = false;
                for pos in (0..columns.len()).rev() {
                    if indices[pos] + 1 < columns[pos].len() {
                        indices[pos] += 1;
                        indices[(pos + 1)..].fill(0);
                        advanced = true;
                        break;
                    }
                }
                if !advanced {
                    *done = true;
                } else if *emitted >= *limit {
                    *done = true;
                    *truncated = true;
                }
                Some(row)
            }
            AssignmentIter::Explicit {
                rows,
                cursor,
                limit,
                ..
            } => {
                if (*cursor as u64) >= *limit || *cursor >= rows.len() {
                    None
                } else {
                    let row = rows[*cursor].clone();
                    *cursor += 1;
                    Some(row)
                }
            }
        }
    }
}

fn build_local_witness(
    vcl_env: &VclEnv,
    var_names: &BTreeMap<VarId, String>,
    binders: &[(VarId, String, VclType)],
    values: &[VclValue],
    known_terms: &[VclTerm],
    goal_term: &VclTerm,
) -> LocalWitness {
    let mut assignment = BTreeMap::new();
    let mut subst_map = BTreeMap::new();
    for ((vid, name, _), val) in binders.iter().zip(values.iter()) {
        assignment.insert(name.clone(), format_vcl_value_pretty(val, vcl_env));
        subst_map.insert(
            *vid,
            VclTerm::Lit {
                value: val.clone(),
                origin: None,
            },
        );
    }

    let format_subst = |t: &VclTerm| -> String {
        match try_subst_term_many(t, &subst_map) {
            Ok(inst) => format_term(&inst, vcl_env, var_names),
            Err(_) => format_term(t, vcl_env, var_names),
        }
    };

    LocalWitness {
        assignment,
        known_terms: known_terms.iter().map(format_subst).collect(),
        goal_term: format_subst(goal_term),
    }
}

fn project_witness_to_corpus(
    module: &SirModule,
    target_fn: &SirFunction,
    vcl_env: &VclEnv,
    ob: &ProofObligation,
    binders: &[(VarId, String, VclType)],
    values: &[VclValue],
    fuel: u64,
) -> Vec<CorpusCase> {
    let bound_contract: Option<&SirContract> = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
        FnRole::Standalone => None,
    };

    let make_case =
        |failure_kind: String, condition: String, input: BTreeMap<String, SirValue>| CorpusCase {
            target: target_fn.name.clone(),
            contract: bound_contract.map(|c| c.name.clone()),
            contract_digest: bound_contract.map(|c| c.semantic_digest.clone()),
            failure_kind,
            condition,
            shrink_order: DEFAULT_SHRINK_ORDER.to_string(),
            minimality: MinimalityStatus::LocalMinimum,
            input,
        };

    match ob.id.property_kind {
        PropertyKind::ContractEnsures | PropertyKind::AdapterOk => {
            let params: Option<&[SirParam]> = bound_contract
                .map(|c| c.params.as_slice())
                .or(Some(target_fn.params.as_slice()));
            if let Some(params) = params
                && let Some(input) = convert_prefix_params(module, vcl_env, params, values)
            {
                return vec![make_case(
                    "LocalObligationWitness".to_string(),
                    ob.id.display_id(),
                    input,
                )];
            }
            Vec::new()
        }
        PropertyKind::CheckerSoundness => {
            let Some(contract) = bound_contract else {
                return Vec::new();
            };
            if ob.id.law_name.starts_with("ensures_") {
                if values.len() >= contract.params.len()
                    && let Some(input) =
                        convert_prefix_params(module, vcl_env, &contract.params, values)
                {
                    return vec![make_case(
                        "LocalObligationWitness".to_string(),
                        ob.id.display_id(),
                        input,
                    )];
                }
                return Vec::new();
            }
            let raw_law = ob
                .id
                .law_name
                .strip_prefix("law::")
                .unwrap_or(&ob.id.law_name);
            let Some(law) = module
                .laws
                .iter()
                .find(|l| l.target_contract == contract.id && l.name == raw_law)
            else {
                return Vec::new();
            };
            project_pointwise_law_to_contract(
                module, vcl_env, contract, law, values, fuel, &make_case,
            )
            .into_iter()
            .collect()
        }
        PropertyKind::ContractLaw => {
            let Some(contract) = bound_contract else {
                return Vec::new();
            };
            let Some(law) = module
                .laws
                .iter()
                .find(|l| l.target_contract == contract.id && l.name == ob.id.law_name)
            else {
                return Vec::new();
            };
            match &law.kind {
                NormalizedLawKind::Pointwise { .. } => project_pointwise_law_to_contract(
                    module, vcl_env, contract, law, values, fuel, &make_case,
                )
                .into_iter()
                .collect(),
                NormalizedLawKind::CrossInput => {
                    let mut out = Vec::new();
                    if let Some(law_input) =
                        convert_prefix_params(module, vcl_env, &law.params, values)
                    {
                        out.push(make_case(
                            "CrossLawViolated".to_string(),
                            format!("law {}", law.name),
                            law_input,
                        ));
                    }
                    // Also project individual call-event inputs onto `contract.params`.
                    if let Some(law_locals) = build_law_locals(module, vcl_env, law, values) {
                        for ev in &law.call_events {
                            if ev.args.len() != contract.params.len() {
                                continue;
                            }
                            let mut call_input = BTreeMap::new();
                            let mut ok = true;
                            for (cp, arg_expr) in contract.params.iter().zip(&ev.args) {
                                match evaluate_expr_with_locals(
                                    module,
                                    arg_expr,
                                    &law_locals,
                                    fuel,
                                    None,
                                ) {
                                    Ok(v) => {
                                        call_input.insert(cp.name.clone(), v);
                                    }
                                    Err(_) => {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                            if ok {
                                out.push(make_case(
                                    "LocalObligationWitness".to_string(),
                                    ob.id.display_id(),
                                    call_input,
                                ));
                            }
                        }
                    }
                    out
                }
                NormalizedLawKind::SingleCallUninverted => Vec::new(),
            }
        }
        PropertyKind::CheckedConstruct | PropertyKind::UserTheorem => {
            if ob.target_def == DefId(target_fn.id.0)
                && binders.len() == target_fn.params.len()
                && let Some(input) =
                    convert_prefix_params(module, vcl_env, &target_fn.params, values)
            {
                return vec![make_case(
                    "LocalObligationWitness".to_string(),
                    ob.id.display_id(),
                    input,
                )];
            }
            Vec::new()
        }
    }
}

fn convert_prefix_params(
    module: &SirModule,
    vcl_env: &VclEnv,
    params: &[SirParam],
    values: &[VclValue],
) -> Option<BTreeMap<String, SirValue>> {
    if values.len() < params.len() {
        return None;
    }
    let mut map = BTreeMap::new();
    for (param, val) in params.iter().zip(values.iter()) {
        let sir_val = vcl_to_sir_val(module, vcl_env, val, &param.ty).ok()?;
        map.insert(param.name.clone(), sir_val);
    }
    Some(map)
}

fn build_law_locals(
    module: &SirModule,
    vcl_env: &VclEnv,
    law: &SirLaw,
    values: &[VclValue],
) -> Option<BTreeMap<vouch_sir::SirLocalId, SirValue>> {
    if values.len() < law.params.len() {
        return None;
    }
    let mut locals = BTreeMap::new();
    for (lp, val) in law.params.iter().zip(values.iter()) {
        let sv = vcl_to_sir_val(module, vcl_env, val, &lp.ty).ok()?;
        locals.insert(lp.id, sv);
    }
    Some(locals)
}

fn project_pointwise_law_to_contract<F>(
    module: &SirModule,
    vcl_env: &VclEnv,
    contract: &SirContract,
    law: &SirLaw,
    values: &[VclValue],
    fuel: u64,
    make_case: &F,
) -> Option<CorpusCase>
where
    F: Fn(String, String, BTreeMap<String, SirValue>) -> CorpusCase,
{
    let NormalizedLawKind::Pointwise { slot_bindings, .. } = &law.kind else {
        return None;
    };
    if slot_bindings.len() != contract.params.len() {
        return None;
    }
    let law_locals = build_law_locals(module, vcl_env, law, values)?;
    let empty = BTreeMap::new();
    let mut input = BTreeMap::new();
    for (cp, slot) in contract.params.iter().zip(slot_bindings) {
        let sv = match slot {
            SlotPattern::BindParam(lp_id) => law_locals.get(lp_id)?.clone(),
            SlotPattern::ClosedConst(expr) => {
                evaluate_expr_with_locals(module, expr, &empty, fuel, None).ok()?
            }
        };
        input.insert(cp.name.clone(), sv);
    }
    Some(make_case(
        "LocalObligationWitness".to_string(),
        format!("law {}", law.name),
        input,
    ))
}

fn run_entry_replay(
    module: &SirModule,
    target_fn: &SirFunction,
    projected_corpus: &[CorpusCase],
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    allow_sampled_fallback: bool,
    budget: SearchBudget,
) -> EntryReplayOutcome {
    let fallback_domain: Option<InputDomainSpec> =
        if projected_corpus.is_empty() && input_domain.is_none() && allow_sampled_fallback {
            let fallback_profile = SamplingProfile {
                balance_min: -2,
                balance_max: 2,
                ..SamplingProfile::default()
            };
            let prof = sampling_profile.unwrap_or(&fallback_profile);
            Some(prof.sample_input_domain(
                module,
                &target_fn.params,
                budget.max_inputs.min(64) as usize,
            ))
        } else {
            None
        };
    let effective_domain = input_domain.or(fallback_domain.as_ref());

    let shrink_budget = ShrinkBudget {
        max_steps: 500,
        fuel_per_eval: budget.fuel_per_eval,
    };
    let report = falsify_candidate(
        module,
        target_fn,
        effective_domain,
        sampling_profile,
        projected_corpus,
        budget,
        shrink_budget,
    );

    match report.finding {
        CheckFinding::Falsified => {
            let shrunk_input = report
                .shrink
                .as_ref()
                .map(|s| s.shrunk_input.clone())
                .or_else(|| report.check.failure.as_ref().map(|f| f.input.clone()));
            let details = report
                .shrink
                .as_ref()
                .map(|s| format!("{}: {}", s.final_failure.kind, s.final_failure.condition))
                .or_else(|| {
                    report
                        .check
                        .failure
                        .as_ref()
                        .map(|f| format!("{}: {}", f.kind, f.condition))
                });
            EntryReplayOutcome {
                reproduced: true,
                finding: "Falsified".to_string(),
                details,
                shrunk_input,
            }
        }
        CheckFinding::BoundedPassed => EntryReplayOutcome {
            reproduced: false,
            finding: "BoundedPassed".to_string(),
            details: Some("entry check passed on projected/sampled entry inputs".to_string()),
            shrunk_input: None,
        },
        CheckFinding::VacuousInputDomain => EntryReplayOutcome {
            reproduced: false,
            finding: "VacuousInputDomain".to_string(),
            details: Some(
                "projected/sampled entry inputs did not satisfy entry preconditions".to_string(),
            ),
            shrunk_input: None,
        },
        CheckFinding::BudgetExhausted => EntryReplayOutcome {
            reproduced: false,
            finding: "BudgetExhausted".to_string(),
            details: Some("entry replay budget exhausted".to_string()),
            shrunk_input: None,
        },
        CheckFinding::EvalError => EntryReplayOutcome {
            reproduced: false,
            finding: "EvalError".to_string(),
            details: report.check.error.map(|e| e.to_string()),
            shrunk_input: None,
        },
    }
}

fn vcl_ty_to_val_type(
    module: &SirModule,
    vcl_env: &VclEnv,
    ty: &VclType,
) -> Result<ValType, String> {
    match ty {
        VclType::Unit => Ok(ValType::Tuple(Vec::new())),
        VclType::Bool => Ok(ValType::Bool),
        VclType::Int => Ok(ValType::Int),
        VclType::I64 => Ok(ValType::I64),
        VclType::U64 => Ok(ValType::U64),
        VclType::U32 => Ok(ValType::U32),
        VclType::U8 => Ok(ValType::U8),
        VclType::Bytes => Ok(ValType::Bytes),
        VclType::Tuple(ts) => {
            let mut out = Vec::with_capacity(ts.len());
            for t in ts {
                out.push(vcl_ty_to_val_type(module, vcl_env, t)?);
            }
            Ok(ValType::Tuple(out))
        }
        VclType::Option(inner) => Ok(ValType::Option(Box::new(vcl_ty_to_val_type(
            module, vcl_env, inner,
        )?))),
        VclType::List(elem) => Ok(ValType::List(Box::new(vcl_ty_to_val_type(
            module, vcl_env, elem,
        )?))),
        VclType::Map(k, v) => Ok(ValType::Map(
            Box::new(vcl_ty_to_val_type(module, vcl_env, k)?),
            Box::new(vcl_ty_to_val_type(module, vcl_env, v)?),
        )),
        VclType::Struct(sid) => {
            if let Some(sd) = module.struct_decl(FrontStructId(sid.0)) {
                return Ok(ValType::Struct(sd.id, sd.name.clone()));
            }
            if let Some(vs) = vcl_env.structs.iter().find(|s| s.id == *sid)
                && let Some(sd) = module.find_struct(&vs.name)
            {
                return Ok(ValType::Struct(sd.id, sd.name.clone()));
            }
            Err(format!("unknown Struct#{} in SirModule", sid.0))
        }
        VclType::Enum(eid) => {
            if let Some(ed) = module.enum_decl(FrontEnumId(eid.0)) {
                return Ok(ValType::Enum(ed.id, ed.name.clone()));
            }
            if let Some(ve) = vcl_env.enums.iter().find(|e| e.id == *eid)
                && let Some(ed) = module.find_enum(&ve.name)
            {
                return Ok(ValType::Enum(ed.id, ed.name.clone()));
            }
            Err(format!("unknown Enum#{} in SirModule", eid.0))
        }
        VclType::Checked { inner, pred } => {
            let inner_sir = vcl_ty_to_val_type(module, vcl_env, inner)?;
            let pred_fn = module
                .function(vouch_sir::SirFnId(pred.0))
                .or_else(|| {
                    vcl_env
                        .defs
                        .iter()
                        .find(|d| d.id == *pred)
                        .and_then(|d| module.find_function(&d.name))
                })
                .ok_or_else(|| format!("unknown Checked predicate Def#{} in SirModule", pred.0))?;
            Ok(ValType::Checked {
                inner: Box::new(inner_sir),
                pred_id: pred_fn.id,
                pred_name: pred_fn.name.clone(),
            })
        }
        VclType::Step { .. } => Err("VclType::Step has no SIR ValType".to_string()),
    }
}

fn vcl_to_sir_val(
    module: &SirModule,
    vcl_env: &VclEnv,
    val: &VclValue,
    ty: &ValType,
) -> Result<SirValue, String> {
    match (val, ty) {
        (VclValue::Unit, ValType::Tuple(ts)) if ts.is_empty() => Ok(SirValue::Tuple(Vec::new())),
        (VclValue::Bool(b), ValType::Bool) => Ok(SirValue::Bool(*b)),
        (VclValue::Int(n), ValType::Int) => Ok(SirValue::Int(n.clone())),
        (VclValue::I64(n), ValType::I64) => Ok(SirValue::I64(*n)),
        (VclValue::U64(u), ValType::U64) => Ok(SirValue::U64(*u)),
        (VclValue::U32(u), ValType::U32) => Ok(SirValue::U32(*u)),
        (VclValue::U8(u), ValType::U8) => Ok(SirValue::U8(*u)),
        (VclValue::Bytes(bs), ValType::Bytes) => Ok(SirValue::Bytes(bs.clone())),
        (VclValue::Tuple(vs), ValType::Tuple(ts)) if vs.len() == ts.len() => {
            let mut out = Vec::with_capacity(vs.len());
            for (v, t) in vs.iter().zip(ts) {
                out.push(vcl_to_sir_val(module, vcl_env, v, t)?);
            }
            Ok(SirValue::Tuple(out))
        }
        (VclValue::Option { value, .. }, ValType::Option(inner_ty)) => match value {
            None => Ok(SirValue::Option(None)),
            Some(inner) => Ok(SirValue::Option(Some(Box::new(vcl_to_sir_val(
                module, vcl_env, inner, inner_ty,
            )?)))),
        },
        (VclValue::List { items, .. }, ValType::List(elem_ty)) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(vcl_to_sir_val(module, vcl_env, item, elem_ty)?);
            }
            Ok(SirValue::List(out))
        }
        (VclValue::Map { entries, .. }, ValType::Map(kty, vty)) => {
            let mut out = BTreeMap::new();
            for (k, v) in entries {
                out.insert(
                    vcl_to_sir_val(module, vcl_env, k, kty)?,
                    vcl_to_sir_val(module, vcl_env, v, vty)?,
                );
            }
            Ok(SirValue::Map(out))
        }
        (VclValue::Struct { id, fields }, ValType::Struct(sid, sname)) => {
            let sdecl = module
                .struct_decl(*sid)
                .or_else(|| module.struct_decl(FrontStructId(id.0)))
                .or_else(|| module.find_struct(sname))
                .ok_or_else(|| format!("unknown struct '{sname}'"))?;
            if fields.len() != sdecl.fields.len() {
                return Err(format!(
                    "struct '{}' field count mismatch: got {}, expected {}",
                    sdecl.name,
                    fields.len(),
                    sdecl.fields.len()
                ));
            }
            let mut sir_fields = Vec::with_capacity(fields.len());
            for (fv, (fname, fty)) in fields.iter().zip(&sdecl.fields) {
                sir_fields.push((fname.clone(), vcl_to_sir_val(module, vcl_env, fv, fty)?));
            }
            Ok(SirValue::Struct {
                id: sdecl.id,
                name: sdecl.name.clone(),
                fields: sir_fields,
            })
        }
        (
            VclValue::Enum {
                id,
                variant_idx,
                payload,
            },
            ValType::Enum(eid, ename),
        ) => {
            let edecl = module
                .enum_decl(*eid)
                .or_else(|| module.enum_decl(FrontEnumId(id.0)))
                .or_else(|| module.find_enum(ename))
                .ok_or_else(|| format!("unknown enum '{ename}'"))?;
            let (vname, pty_opt) = edecl.variants.get(*variant_idx).ok_or_else(|| {
                format!("variant index {variant_idx} out of bounds for '{ename}'")
            })?;
            let sir_payload = match (payload, pty_opt) {
                (None, None) => None,
                (Some(pv), Some(pty)) => Some(Box::new(vcl_to_sir_val(module, vcl_env, pv, pty)?)),
                _ => {
                    return Err(format!(
                        "enum '{}::{}' payload presence mismatch",
                        edecl.name, vname
                    ));
                }
            };
            Ok(SirValue::Enum {
                id: edecl.id,
                enum_name: edecl.name.clone(),
                variant_idx: *variant_idx,
                variant_name: vname.clone(),
                payload: sir_payload,
            })
        }
        (
            VclValue::Checked { pred, value, .. },
            ValType::Checked {
                inner,
                pred_id,
                pred_name,
            },
        ) => {
            let pred_fn = module
                .function(*pred_id)
                .or_else(|| module.function(vouch_sir::SirFnId(pred.0)))
                .or_else(|| {
                    vcl_env
                        .defs
                        .iter()
                        .find(|d| d.id == *pred)
                        .and_then(|d| module.find_function(&d.name))
                })
                .or_else(|| module.find_function(pred_name))
                .ok_or_else(|| format!("unknown Checked predicate '{pred_name}'"))?;
            Ok(SirValue::Checked {
                pred_id: pred_fn.id,
                pred_name: pred_fn.name.clone(),
                value: Box::new(vcl_to_sir_val(module, vcl_env, value, inner)?),
            })
        }
        _ => Err(format!(
            "cannot convert VclValue '{}' to SIR type '{ty}'",
            format_vcl_value_pretty(val, vcl_env)
        )),
    }
}

fn def_name_in_env(vcl_env: &VclEnv, id: DefId) -> String {
    vcl_env
        .defs
        .iter()
        .find(|d| d.id == id)
        .map(|d| d.name.clone())
        .unwrap_or_else(|| format!("Def#{}", id.0))
}

fn format_vcl_type_pretty(ty: &VclType, vcl_env: &VclEnv) -> String {
    match ty {
        VclType::Unit => "()".to_string(),
        VclType::Bool => "Bool".to_string(),
        VclType::Int => "Int".to_string(),
        VclType::I64 => "i64".to_string(),
        VclType::U64 => "u64".to_string(),
        VclType::U32 => "u32".to_string(),
        VclType::U8 => "u8".to_string(),
        VclType::Bytes => "Bytes".to_string(),
        VclType::Tuple(ts) => {
            let parts: Vec<String> = ts
                .iter()
                .map(|t| format_vcl_type_pretty(t, vcl_env))
                .collect();
            format!("({})", parts.join(", "))
        }
        VclType::Option(inner) => format!("Option<{}>", format_vcl_type_pretty(inner, vcl_env)),
        VclType::List(elem) => format!("List<{}>", format_vcl_type_pretty(elem, vcl_env)),
        VclType::Map(k, v) => format!(
            "Map<{}, {}>",
            format_vcl_type_pretty(k, vcl_env),
            format_vcl_type_pretty(v, vcl_env)
        ),
        VclType::Struct(id) => vcl_env
            .structs
            .iter()
            .find(|s| s.id == *id)
            .map(|s| s.name.clone())
            .unwrap_or_else(|| format!("Struct#{}", id.0)),
        VclType::Enum(id) => vcl_env
            .enums
            .iter()
            .find(|e| e.id == *id)
            .map(|e| e.name.clone())
            .unwrap_or_else(|| format!("Enum#{}", id.0)),
        VclType::Step { ret_ty, state_ty } => format!(
            "Step<{}, {}>",
            format_vcl_type_pretty(ret_ty, vcl_env),
            format_vcl_type_pretty(state_ty, vcl_env)
        ),
        VclType::Checked { inner, pred } => format!(
            "Checked<{}, {}>",
            format_vcl_type_pretty(inner, vcl_env),
            def_name_in_env(vcl_env, *pred)
        ),
    }
}

fn format_vcl_value_pretty(val: &VclValue, vcl_env: &VclEnv) -> String {
    match val {
        VclValue::Unit => "()".to_string(),
        VclValue::Bool(b) => b.to_string(),
        VclValue::Int(n) => n.to_string(),
        VclValue::I64(n) => format!("{n}i64"),
        VclValue::U64(u) => format!("{u}u64"),
        VclValue::U32(u) => format!("{u}u32"),
        VclValue::U8(u) => format!("{u}u8"),
        VclValue::Bytes(bs) => format!("Bytes({} bytes)", bs.len()),
        VclValue::Tuple(vs) => {
            let parts: Vec<String> = vs
                .iter()
                .map(|v| format_vcl_value_pretty(v, vcl_env))
                .collect();
            format!("({})", parts.join(", "))
        }
        VclValue::Option {
            value: Some(inner), ..
        } => format!("Some({})", format_vcl_value_pretty(inner, vcl_env)),
        VclValue::Option { value: None, .. } => "None".to_string(),
        VclValue::List { items, .. } => {
            let parts: Vec<String> = items
                .iter()
                .map(|v| format_vcl_value_pretty(v, vcl_env))
                .collect();
            format!("[{}]", parts.join(", "))
        }
        VclValue::Map { entries, .. } => {
            let parts: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        format_vcl_value_pretty(k, vcl_env),
                        format_vcl_value_pretty(v, vcl_env)
                    )
                })
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
        VclValue::Struct { id, fields } => {
            if let Some(sdecl) = vcl_env.structs.iter().find(|s| s.id == *id) {
                let parts: Vec<String> = sdecl
                    .fields
                    .iter()
                    .zip(fields)
                    .map(|((fname, _), fv)| {
                        format!("{fname}: {}", format_vcl_value_pretty(fv, vcl_env))
                    })
                    .collect();
                format!("{} {{ {} }}", sdecl.name, parts.join(", "))
            } else {
                val.to_string()
            }
        }
        VclValue::Enum {
            id,
            variant_idx,
            payload,
        } => {
            let label = vcl_env
                .enums
                .iter()
                .find(|e| e.id == *id)
                .and_then(|e| {
                    e.variants
                        .get(*variant_idx)
                        .map(|(vn, _)| format!("{}::{vn}", e.name))
                })
                .unwrap_or_else(|| format!("Enum#{}::{variant_idx}", id.0));
            match payload {
                Some(p) => format!("{label}({})", format_vcl_value_pretty(p, vcl_env)),
                None => label,
            }
        }
        VclValue::Step {
            is_return, payload, ..
        } => {
            let tag = if *is_return { "Return" } else { "Continue" };
            format!("{tag}({})", format_vcl_value_pretty(payload, vcl_env))
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => format!(
            "Checked<{}, {}>({})",
            format_vcl_type_pretty(inner_ty, vcl_env),
            def_name_in_env(vcl_env, *pred),
            format_vcl_value_pretty(value, vcl_env)
        ),
    }
}

fn format_sir_map(map: &BTreeMap<String, SirValue>) -> String {
    map.iter()
        .map(|(k, v)| format!("{k}={v}"))
        .collect::<Vec<_>>()
        .join(",")
}

#[cfg(test)]
mod tests {
    use super::*;
    use vouch_kernel::{ObligationId, VclDef};
    use vouch_sir::compile_single;

    fn compile_and_target(src: &str, target: &str) -> (SourceMap, SirModule, SirFunction) {
        let (sm, res) = compile_single("diag_test.vch", src);
        let module = res.unwrap_or_else(|diags| panic!("compile failed: {diags:?}"));
        let func = module
            .find_function(target)
            .cloned()
            .unwrap_or_else(|| panic!("target '{target}' not found"));
        (sm, module, func)
    }

    #[test]
    fn filter_obligations_supports_display_id_key_unique_and_ambiguous_suffix() {
        let mk = |kind: PropertyKind, target: &str, contract: &str, law: &str| ProofObligation {
            id: ObligationId {
                property_kind: kind,
                target_name: target.to_string(),
                target_version: None,
                contract_name: contract.to_string(),
                contract_version: None,
                law_name: law.to_string(),
            },
            target_def: DefId(0),
            goal: VclProp::BoolTrue(VclTerm::bool_lit(true)),
        };

        let obs = vec![
            mk(PropertyKind::ContractEnsures, "f", "c", "ensures_0"),
            mk(PropertyKind::CheckerSoundness, "f", "c", "ensures_0"),
            mk(PropertyKind::ContractLaw, "f", "c", "unique_law"),
            mk(PropertyKind::AdapterOk, "f", "c", ""),
        ];

        assert_eq!(filter_obligations(&obs, None).len(), 4);
        assert_eq!(
            filter_obligations(&obs, Some("ensures:c/ensures_0@f"))
                .iter()
                .map(|o| o.id.property_kind)
                .collect::<Vec<_>>(),
            vec![PropertyKind::ContractEnsures]
        );
        assert_eq!(
            filter_obligations(&obs, Some("f::checker_soundness::ensures_0"))
                .iter()
                .map(|o| o.id.property_kind)
                .collect::<Vec<_>>(),
            vec![PropertyKind::CheckerSoundness]
        );
        assert_eq!(
            filter_obligations(&obs, Some("unique_law"))
                .iter()
                .map(|o| o.id.law_name.as_str())
                .collect::<Vec<_>>(),
            vec!["unique_law"]
        );
        // Ambiguous `ensures_0` across ContractEnsures and CheckerSoundness yields empty.
        assert!(filter_obligations(&obs, Some("ensures_0")).is_empty());
        // Disambiguated `theorem_key` suffixes work.
        assert_eq!(
            filter_obligations(&obs, Some("ensures::ensures_0")).len(),
            1
        );
        assert_eq!(filter_obligations(&obs, Some("adapter_ok")).len(), 1);
        assert!(filter_obligations(&obs, Some("missing")).is_empty());
    }

    #[test]
    fn falsified_on_ensures_and_via_adapter_ok_and_cross_law() {
        // 1. ContractEnsures violation reproduced & shrunk from entry.
        let ensures_src = r#"
contract pos_c(x: Int) -> Int
    requires x >= 0
    ensures |r| r > 0

total fn buggy_id(x: Int) -> Int implements pos_c {
    x
}
"#;
        let (sm, module, target) = compile_and_target(ensures_src, "buggy_id");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(report.checked_obligations, 1);
        let d = &report.results[0];
        assert_eq!(d.status, LocalDiagStatus::Falsified);
        assert!(d.local_witness.is_some());
        let replay = d.entry_replay.as_ref().unwrap();
        assert!(replay.reproduced);
        assert_eq!(replay.finding, "Falsified");
        assert_eq!(
            replay.shrunk_input.as_ref().unwrap().get("x"),
            Some(&SirValue::Int(BigInt::from(0)))
        );

        // 2. `via` AdapterOk violation (mutating inout ledger on Rejected branch).
        let via_src = r#"
pub type Ledger = Map<u64, Int>
pub enum Outcome { Commit(Ledger), Reject }
pub enum Status { Committed, Rejected }

pub total fn nonneg(l: Ledger) -> bool {
    forall (_, b) in l: b >= 0
}

contract settle_c(before: Ledger, flag: bool) -> Outcome
    requires nonneg(before)

pub total fn dirty_reject(inout l: Ledger, flag: bool) -> Status
    implements settle_c(old(l), flag) via |s| {
        Status::Committed => Outcome::Commit(l),
        Status::Rejected => Outcome::Reject,
    }
{
    if flag {
        Status::Committed
    } else {
        l.set(1u64, 99);
        Status::Rejected
    }
}
"#;
        let (sm, module, target) = compile_and_target(via_src, "dirty_reject");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("adapter_ok"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(report.checked_obligations, 1);
        let d = &report.results[0];
        assert_eq!(d.property_kind, PropertyKind::AdapterOk);
        assert_eq!(d.status, LocalDiagStatus::Falsified);
        let replay = d.entry_replay.as_ref().unwrap();
        assert!(replay.reproduced);
        assert!(
            replay
                .details
                .as_deref()
                .unwrap_or("")
                .contains("AdapterOkViolated")
        );

        // 3. Cross-input law falsification.
        let cross_src = r#"
contract op_c(x: Int) -> Int
    requires x >= 0

law add_hom(a: Int, b: Int) for op_c
    requires a >= 0 && b >= 0
{
    op_c(a + b) == op_c(a) + op_c(b)
}

total fn bad_op(x: Int) -> Int implements op_c {
    x + 1
}
"#;
        let (sm, module, target) = compile_and_target(cross_src, "bad_op");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("add_hom"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        let d = &report.results[0];
        assert_eq!(d.property_kind, PropertyKind::ContractLaw);
        assert_eq!(d.status, LocalDiagStatus::Falsified);
        assert!(d.entry_replay.as_ref().unwrap().reproduced);
    }

    #[test]
    fn reachability_unknown_when_local_witness_does_not_replay_from_entry() {
        // Case 1: Helper `Checked::from_proved` lacks precondition on `helper`,
        // but `safe_entry` guards every call to `helper` so entry never fails.
        let helper_src = r#"
pub total fn is_pos(x: Int) -> bool { x > 0 }

total fn helper_unchecked(z: Int) -> Checked<Int, is_pos> {
    Checked::from_proved(z)
}

contract safe_c(x: Int) -> Int
    ensures |r| r > 0

total fn safe_entry(x: Int) -> Int implements safe_c {
    let c = if x > 0 { helper_unchecked(x) } else { helper_unchecked(1) };
    c.value()
}
"#;
        let (sm, module, target) = compile_and_target(helper_src, "safe_entry");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("checked_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(report.checked_obligations, 1);
        let d = &report.results[0];
        assert_eq!(d.property_kind, PropertyKind::CheckedConstruct);
        assert_eq!(d.status, LocalDiagStatus::ReachabilityUnknown);
        assert!(d.local_witness.is_some());
        assert!(!d.entry_replay.as_ref().unwrap().reproduced);
        assert_eq!(d.diagnostic_hint, REACHABILITY_UNKNOWN_HINT);

        // Case 2: CheckerSoundness has a weak checker (`accepts_any`), while `good_impl`
        // actually satisfies `ensures`, so `(x, bogus_r)` fails locally without entry failure.
        let checker_src = r#"
contract nonneg_c(x: Int) -> Int
    requires x >= 0
    ensures |r| r >= 0

total fn weak_checker(x: Int, y: Int) -> bool { true }
total fn fallback_zero(x: Int) -> Int implements nonneg_c { 0 }

@verify(witness = weak_checker, fallback = fallback_zero)
total fn good_impl(x: Int) -> Int implements nonneg_c {
    x + 1
}
"#;
        let (sm, module, target) = compile_and_target(checker_src, "good_impl");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("good_impl::checker_soundness::ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        let d = &report.results[0];
        assert_eq!(d.property_kind, PropertyKind::CheckerSoundness);
        assert_eq!(d.status, LocalDiagStatus::ReachabilityUnknown);
        assert!(d.local_witness.is_some());
        assert!(!d.entry_replay.as_ref().unwrap().reproduced);
    }

    #[test]
    fn bounded_verified_exhaustive_domains_and_vacuous_detection() {
        let bool_enum_src = r#"
pub enum Mode { Alpha, Beta }

contract mode_c(flag: bool, m: Mode) -> bool
    requires flag
    ensures |r| r

total fn mode_ok(flag: bool, m: Mode) -> bool implements mode_c {
    flag
}
"#;
        let (sm, module, target) = compile_and_target(bool_enum_src, "mode_ok");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        let d = &report.results[0];
        assert_eq!(d.status, LocalDiagStatus::BoundedVerified);
        assert_eq!(d.assignments_tested, 4);
        assert_eq!(d.known_satisfied_count, 2);
        assert!(d.binders.iter().all(|b| b.exhaustive));
        assert_eq!(
            d.diagnostic_hint,
            "bounded domain exhausted without satisfying known && !goal"
        );

        // Explicit bounded ScalarDomain::IntRange => BoundedVerified (non-vacuous and vacuous).
        let int_src = r#"
contract inc_c(x: Int) -> Int
    requires x >= 0
    ensures |r| r > x

total fn inc_ok(x: Int) -> Int implements inc_c {
    x + 1
}
"#;
        let (sm, module, target) = compile_and_target(int_src, "inc_ok");
        let non_vacuous_dom = InputDomainSpec::Product {
            param_domains: vec![(
                "x".to_string(),
                ScalarDomain::int_range(0.into(), 4.into(), "0..=4").unwrap(),
            )],
        };
        let rep1 = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            Some(&non_vacuous_dom),
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep1.results[0].status, LocalDiagStatus::BoundedVerified);
        assert_eq!(rep1.results[0].assignments_tested, 5);
        assert_eq!(rep1.results[0].known_satisfied_count, 5);
        assert!(rep1.results[0].binders[0].exhaustive);

        // Disjoint bounded domain where `requires x >= 0` is always false => vacuous note.
        let vacuous_dom = InputDomainSpec::Product {
            param_domains: vec![(
                "x".to_string(),
                ScalarDomain::int_range((-5).into(), (-1).into(), "-5..=-1").unwrap(),
            )],
        };
        let rep2 = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            Some(&vacuous_dom),
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep2.results[0].status, LocalDiagStatus::BoundedVerified);
        assert_eq!(rep2.results[0].assignments_tested, 5);
        assert_eq!(rep2.results[0].known_satisfied_count, 0);
        assert_eq!(
            rep2.results[0].diagnostic_hint,
            "bounded domain exhausted (vacuous: known_satisfied=0)"
        );
    }

    #[test]
    fn unknown_for_heuristic_int_truncation_nested_quantifier_and_unadmitted_callee() {
        let int_src = r#"
contract inc_c(x: Int) -> Int
    requires x >= 0
    ensures |r| r > x

total fn inc_ok(x: Int) -> Int implements inc_c {
    x + 1
}
"#;
        let (sm, module, target) = compile_and_target(int_src, "inc_ok");

        // 1. Heuristic sampling on `Int` MUST return `Unknown`, never `BoundedVerified`.
        let rep_heuristic = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep_heuristic.results[0].status, LocalDiagStatus::Unknown);
        assert!(!rep_heuristic.results[0].binders[0].exhaustive);

        // 2. Truncated bounded domain (`max_inputs = 3` on `0..=10`) MUST return `Unknown`.
        let wide_dom = InputDomainSpec::Product {
            param_domains: vec![(
                "x".to_string(),
                ScalarDomain::int_range(0.into(), 10.into(), "0..=10").unwrap(),
            )],
        };
        let tiny_budget = SearchBudget {
            max_inputs: 3,
            ..SearchBudget::default()
        };
        let rep_trunc = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            Some(&wide_dom),
            None,
            tiny_budget,
        )
        .unwrap();
        assert_eq!(rep_trunc.results[0].status, LocalDiagStatus::Unknown);
        assert!(
            rep_trunc.results[0]
                .diagnostic_hint
                .contains("truncated at max_inputs=3")
        );

        // 3. Nested `VclProp::Forall` inside `known` / `goal` MUST fail closed as `Unknown`.
        let lowered = lower_function_env_with_obligations(&module, &sm, target.id).unwrap();
        let admitted = admit_env(&lowered.lowered.env).unwrap();
        let nested_ob = ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::UserTheorem,
                target_name: target.name.clone(),
                target_version: None,
                contract_name: "inc_c".to_string(),
                contract_version: None,
                law_name: "nested_q".to_string(),
            },
            target_def: lowered.lowered.target_def,
            goal: VclProp::Forall {
                var: VarId(0),
                ty: VclType::Bool,
                body: Box::new(VclProp::Implies(
                    Box::new(VclProp::BoolTrue(VclTerm::var(VarId(0)))),
                    Box::new(VclProp::Forall {
                        var: VarId(1),
                        ty: VclType::Bool,
                        body: Box::new(VclProp::BoolTrue(VclTerm::var(VarId(1)))),
                    }),
                )),
            },
        };
        let nested_diag = diagnose_single_obligation(
            &module,
            &target,
            &lowered.lowered.env,
            &admitted,
            &nested_ob,
            None,
            None,
            SearchBudget::default(),
        );
        assert_eq!(nested_diag.status, LocalDiagStatus::Unknown);
        assert!(
            nested_diag
                .diagnostic_hint
                .contains("nested quantifier inside known/goal not directly evaluable")
        );

        // 4. Unadmitted callee in `ob.goal` (e.g., `ContractEnsures` on a fn with unproved `CheckedFromProved`)
        // MUST record an eval error and return `Unknown`, NEVER `BoundedVerified` even on `Bool` domain!
        let unadmitted_src = r#"
pub total fn is_true(b: bool) -> bool { b }

contract bool_c(b: bool) -> bool
    requires !b
    ensures |r| r

total fn bad_checked_fn(b: bool) -> bool implements bool_c {
    let w = Checked::<bool, is_true>::from_proved(b);
    w.value()
}
"#;
        let (sm_u, mod_u, fn_u) = compile_and_target(unadmitted_src, "bad_checked_fn");
        let rep_u = diagnose_obligations(
            &mod_u,
            &sm_u,
            &fn_u,
            Some("bad_checked_fn::ensures::ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep_u.results[0].status, LocalDiagStatus::Unknown);
        assert!(
            rep_u.results[0]
                .diagnostic_hint
                .contains("not admitted in kernel prefix")
                || rep_u.results[0].diagnostic_hint.contains("error")
        );

        // 5. Direct `eval_closed` failure on synthetic `VclDef` missing from `AdmittedEnv`.
        let empty_admitted = admit_env(&VclEnv::default()).unwrap();
        let synthetic_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(999),
                name: "unadmitted_fn".to_string(),
                version: None,
                params: vec![(VarId(0), "b".to_string(), VclType::Bool)],
                ret_ty: VclType::Bool,
                requires: None,
                body: VclTerm::var(VarId(0)),
                origin: None,
            }],
            ..Default::default()
        };
        let call_unadmitted_ob = ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::UserTheorem,
                target_name: target.name.clone(),
                target_version: None,
                contract_name: "c".to_string(),
                contract_version: None,
                law_name: "unadmitted_call".to_string(),
            },
            target_def: DefId(999),
            goal: VclProp::Forall {
                var: VarId(0),
                ty: VclType::Bool,
                body: Box::new(VclProp::BoolTrue(VclTerm::Call {
                    callee: DefId(999),
                    args: vec![VclTerm::var(VarId(0))],
                    origin: None,
                })),
            },
        };
        let err_diag = diagnose_single_obligation(
            &module,
            &target,
            &synthetic_env,
            &empty_admitted,
            &call_unadmitted_ob,
            None,
            None,
            SearchBudget::default(),
        );
        assert_eq!(err_diag.status, LocalDiagStatus::Unknown);
    }

    #[test]
    fn composite_finite_domains_and_explicit_points_and_json_report() {
        // 1. Finite Tuple / Option / Struct / Checked<Enum, pred> all achieve `BoundedVerified`.
        let finite_src = r#"
pub enum Flag { Off, On(bool) }
pub struct Pair { a: bool, b: Option<Flag> }

pub total fn is_on(f: Flag) -> bool {
    match f {
        Flag::Off => false,
        Flag::On(v) => v,
    }
}

contract fin_c(p: Pair, c: Checked<Flag, is_on>) -> bool
    ensures |r| r

total fn fin_ok(p: Pair, c: Checked<Flag, is_on>) -> bool implements fin_c {
    is_on(c.value())
}
"#;
        let (sm, module, target) = compile_and_target(finite_src, "fin_ok");
        let report = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        let d = &report.results[0];
        assert_eq!(d.status, LocalDiagStatus::BoundedVerified);
        // Pair has 2 * (1 + 3) = 8 values; Checked<Flag, is_on> has 1 valid value (On(true)) => 8 pairs.
        assert_eq!(d.assignments_tested, 8);
        assert_eq!(d.known_satisfied_count, 8);
        assert!(d.binders.iter().all(|b| b.exhaustive));

        // 2. List / Map binders are heuristic and MUST return `Unknown`, never `BoundedVerified`.
        let list_src = r#"
contract list_c(xs: List<bool>) -> Int
    ensures |r| r >= 0

total fn list_ok(xs: List<bool>) -> Int implements list_c {
    xs.len()
}
"#;
        let (sm_l, mod_l, fn_l) = compile_and_target(list_src, "list_ok");
        let rep_l = diagnose_obligations(
            &mod_l,
            &sm_l,
            &fn_l,
            None,
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep_l.results[0].status, LocalDiagStatus::Unknown);
        assert!(!rep_l.results[0].binders[0].exhaustive);

        // 3. ExplicitPoints domain never claims `BoundedVerified` when no counterexample is found,
        //    and JSON serialization includes all required fields cleanly.
        let explicit_dom = InputDomainSpec::ExplicitPoints {
            param_names: vec!["xs".to_string()],
            points: vec![
                vec![SirValue::List(vec![])],
                vec![SirValue::List(vec![SirValue::Bool(true)])],
            ],
            display: "2 explicit points".to_string(),
        };
        let rep_exp = diagnose_obligations(
            &mod_l,
            &sm_l,
            &fn_l,
            Some("ensures_0"),
            Some(&explicit_dom),
            None,
            SearchBudget::default(),
        )
        .unwrap();
        assert_eq!(rep_exp.results[0].status, LocalDiagStatus::Unknown);
        assert_eq!(rep_exp.results[0].assignments_tested, 2);
        let json = serde_json::to_value(&rep_exp).unwrap();
        assert_eq!(json["target"], "list_ok");
        assert_eq!(json["checked_obligations"], 1);
        assert_eq!(json["results"][0]["status"], "Unknown");

        // 4. `max_inputs == 0` and invalid selector handling.
        let zero_budget = SearchBudget {
            max_inputs: 0,
            ..SearchBudget::default()
        };
        let rep_zero = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("ensures_0"),
            None,
            None,
            zero_budget,
        )
        .unwrap();
        assert_eq!(rep_zero.results[0].status, LocalDiagStatus::Unknown);
        assert_eq!(rep_zero.results[0].assignments_tested, 0);

        let err = diagnose_obligations(
            &module,
            &sm,
            &target,
            Some("nonexistent_obligation"),
            None,
            None,
            SearchBudget::default(),
        )
        .unwrap_err();
        assert!(err.contains("did not uniquely match"));
    }
}

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

use vouch_front::ast::{BinOp, Determinism, ValType};
use vouch_front::sema::{
    CallEventId, CallTarget, ContractId, LocalId, TypedContainerOp, TypedExprKind,
};
use vouch_sir::{DecisionExpect, SirContract, SirExpr, SirLaw, SirModule};
use vouch_smt::{
    BehaviorTableProblem, CrossConstraint, SolverBackend, SolverBudget, SolverStats,
    TableSolveResult, emit_smt2 as smt_emit_smt2, solve_behavior_table,
};

use crate::{
    InputDomainSpec, OutputDomainSpec, PreDecision, SearchBudget, SirEvalError, SirValue,
    eval_pointwise_relation, evaluate_expr_with_call_events, evaluate_expr_with_locals,
};

/// Safe deterministic cap on ground parameter assignments enumerated per cross-input law.
const MAX_GROUND_INSTANCES_PER_LAW: usize = 50_000;

/// Verdict of finite behavior-table solving over single-point rules + grounded cross-input laws.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CrossProbeFinding {
    BoundedGlobalUnique,
    BoundedGlobalFeasibleNondet,
    GlobalAmbiguous,
    GlobalInfeasible,
    Infeasible,
    NoGlobalSolutionInDomain,
    NoResultInDomain,
    VacuousInputDomain,
    UnsatisfiablePrecondition,
    BudgetExhausted,
    BackendUnavailable,
    EvalError,
}

impl CrossProbeFinding {
    pub fn exit_code(&self) -> i32 {
        match self {
            CrossProbeFinding::BoundedGlobalUnique
            | CrossProbeFinding::BoundedGlobalFeasibleNondet => 0,
            CrossProbeFinding::GlobalAmbiguous
            | CrossProbeFinding::GlobalInfeasible
            | CrossProbeFinding::Infeasible
            | CrossProbeFinding::UnsatisfiablePrecondition => 1,
            CrossProbeFinding::EvalError => 2,
            CrossProbeFinding::NoGlobalSolutionInDomain
            | CrossProbeFinding::NoResultInDomain
            | CrossProbeFinding::VacuousInputDomain
            | CrossProbeFinding::BudgetExhausted
            | CrossProbeFinding::BackendUnavailable => 3,
        }
    }
}

/// One row `(x -> y)` of a concrete finite behavior table.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BehaviorTableEntry {
    pub input: BTreeMap<String, SirValue>,
    pub output: SirValue,
}

/// Report produced by `probe_contract_cross_laws` (`vouch probe --solve-cross-laws`).
#[derive(Debug, Clone, Serialize)]
pub struct CrossProbeReport {
    pub command: &'static str,
    pub target: String,
    pub contract_digest: String,
    pub finding: CrossProbeFinding,
    pub input_domain: String,
    pub output_domain: String,
    pub input_exhausts_type: bool,
    pub output_exhausts_type: bool,
    pub valid_inputs: u64,
    pub outputs_per_input: u64,
    pub grounded_laws: Vec<String>,
    pub partially_grounded_laws: Vec<String>,
    pub grounded_instances: u64,
    pub diff_input: Option<BTreeMap<String, SirValue>>,
    pub witnesses: Vec<SirValue>,
    pub table_a: Vec<BehaviorTableEntry>,
    pub table_b: Vec<BehaviorTableEntry>,
    pub solver_backend: String,
    pub solver_stats: Option<SolverStats>,
    pub smt2: Option<String>,
    pub backend_message: Option<String>,
}

fn backend_label(backend: &SolverBackend) -> String {
    match backend {
        SolverBackend::Cdcl => "cdcl".to_string(),
        SolverBackend::SmtLib { cmd: Some(c) } => format!("smtlib:{c}"),
        SolverBackend::SmtLib { cmd: None } => "smtlib".to_string(),
    }
}

fn contract_input_map(contract: &SirContract, x: &[SirValue]) -> BTreeMap<String, SirValue> {
    contract
        .params
        .iter()
        .zip(x)
        .map(|(p, v)| (p.name.clone(), v.clone()))
        .collect()
}

fn decode_behavior_table(
    contract: &SirContract,
    valid_xs: &[Vec<SirValue>],
    ys: &[SirValue],
    indices: &[usize],
) -> Vec<BehaviorTableEntry> {
    valid_xs
        .iter()
        .zip(indices)
        .map(|(x, &y_idx)| BehaviorTableEntry {
            input: contract_input_map(contract, x),
            output: ys[y_idx].clone(),
        })
        .collect()
}

/// Probes a contract on finite domains `input_domain × output_domain`, jointly solving all
/// single-point rules (`requires`, `ensures`, `decision`, pointwise laws) AND grounded
/// cross-input laws via `vouch-smt`.
#[allow(clippy::too_many_arguments)]
pub fn probe_contract_cross_laws(
    module: &SirModule,
    contract: &SirContract,
    input_domain: &InputDomainSpec,
    output_domain: &OutputDomainSpec,
    backend: &SolverBackend,
    emit_smt2: bool,
    budget: SearchBudget,
    solver_budget: SolverBudget,
) -> CrossProbeReport {
    let solver_backend = backend_label(backend);

    let make_report = |finding: CrossProbeFinding,
                       valid_inputs: u64,
                       outputs_per_input: u64,
                       grounded_laws: Vec<String>,
                       partially_grounded_laws: Vec<String>,
                       grounded_instances: u64,
                       diff_input: Option<BTreeMap<String, SirValue>>,
                       witnesses: Vec<SirValue>,
                       table_a: Vec<BehaviorTableEntry>,
                       table_b: Vec<BehaviorTableEntry>,
                       solver_stats: Option<SolverStats>,
                       smt2: Option<String>,
                       backend_message: Option<String>| CrossProbeReport {
        command: "probe",
        target: contract.name.clone(),
        contract_digest: contract.semantic_digest.clone(),
        finding,
        input_domain: input_domain.display_summary(),
        output_domain: output_domain.display_str().to_string(),
        input_exhausts_type: input_domain.exhausts_type(),
        output_exhausts_type: output_domain.exhausts_type(),
        valid_inputs,
        outputs_per_input,
        grounded_laws,
        partially_grounded_laws,
        grounded_instances,
        diff_input,
        witnesses,
        table_a,
        table_b,
        solver_backend: solver_backend.clone(),
        solver_stats,
        smt2,
        backend_message,
    };

    // 1. Pre-evaluate closed DecisionCases attached to `contract`.
    let mut pre_decisions: Vec<PreDecision<'_>> = Vec::new();
    let empty_locals = BTreeMap::new();
    for &did in &contract.decisions {
        if let Some(dec) = module.decision(did) {
            let mut dinps = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                match evaluate_expr_with_locals(
                    module,
                    ie,
                    &empty_locals,
                    budget.fuel_per_eval,
                    None,
                ) {
                    Ok(v) => dinps.push(v),
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return make_report(
                            CrossProbeFinding::BudgetExhausted,
                            0,
                            0,
                            vec![],
                            vec![],
                            0,
                            None,
                            vec![],
                            vec![],
                            vec![],
                            None,
                            None,
                            None,
                        );
                    }
                    Err(e) => {
                        return make_report(
                            CrossProbeFinding::EvalError,
                            0,
                            0,
                            vec![],
                            vec![],
                            0,
                            None,
                            vec![],
                            vec![],
                            vec![],
                            None,
                            None,
                            Some(e.to_string()),
                        );
                    }
                }
            }
            match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    match evaluate_expr_with_locals(
                        module,
                        exp_expr,
                        &empty_locals,
                        budget.fuel_per_eval,
                        None,
                    ) {
                        Ok(exp_v) => pre_decisions.push(PreDecision::Exact(dinps, exp_v)),
                        Err(SirEvalError::BudgetExhausted { .. }) => {
                            return make_report(
                                CrossProbeFinding::BudgetExhausted,
                                0,
                                0,
                                vec![],
                                vec![],
                                0,
                                None,
                                vec![],
                                vec![],
                                vec![],
                                None,
                                None,
                                None,
                            );
                        }
                        Err(e) => {
                            return make_report(
                                CrossProbeFinding::EvalError,
                                0,
                                0,
                                vec![],
                                vec![],
                                0,
                                None,
                                vec![],
                                vec![],
                                vec![],
                                None,
                                None,
                                Some(e.to_string()),
                            );
                        }
                    }
                }
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => pre_decisions.push(PreDecision::Where {
                    inputs: dinps,
                    binder_id: *binder_id,
                    predicate,
                }),
            }
        }
    }

    // 2. Enumerate candidate outputs `Y` (deduplicated preserving order, bounded by `budget.max_outputs_per_input`).
    let mut ys: Vec<SirValue> = Vec::new();
    let mut seen_ys: BTreeSet<SirValue> = BTreeSet::new();
    for y in output_domain.iter_values() {
        if (ys.len() as u64) >= budget.max_outputs_per_input {
            return make_report(
                CrossProbeFinding::BudgetExhausted,
                0,
                ys.len() as u64,
                vec![],
                vec![],
                0,
                None,
                vec![],
                vec![],
                vec![],
                None,
                None,
                None,
            );
        }
        if seen_ys.insert(y.clone()) {
            ys.push(y);
        }
    }
    let outputs_per_input = ys.len() as u64;

    // 3. Enumerate finite inputs and filter by `contract.requires` to build `X`.
    let (raw_inputs, input_truncated) = input_domain.enumerate_bounded(budget.max_inputs);
    if input_truncated {
        return make_report(
            CrossProbeFinding::BudgetExhausted,
            0,
            outputs_per_input,
            vec![],
            vec![],
            0,
            None,
            vec![],
            vec![],
            vec![],
            None,
            None,
            None,
        );
    }

    let mut valid_xs: Vec<Vec<SirValue>> = Vec::new();
    let mut valid_locals: Vec<BTreeMap<LocalId, SirValue>> = Vec::new();
    let mut seen_xs: BTreeSet<Vec<SirValue>> = BTreeSet::new();
    for x in raw_inputs {
        if !seen_xs.insert(x.clone()) {
            continue;
        }
        let mut base_locals = BTreeMap::new();
        for (p, v) in contract.params.iter().zip(&x) {
            base_locals.insert(p.id, v.clone());
        }
        let mut req_ok = true;
        for req in &contract.requires {
            match evaluate_expr_with_locals(
                module,
                &req.expr,
                &base_locals,
                budget.fuel_per_eval,
                None,
            ) {
                Ok(SirValue::Bool(true)) => {}
                Ok(SirValue::Bool(false)) => {
                    req_ok = false;
                    break;
                }
                Ok(_) => unreachable!(),
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        CrossProbeFinding::BudgetExhausted,
                        valid_xs.len() as u64,
                        outputs_per_input,
                        vec![],
                        vec![],
                        0,
                        Some(contract_input_map(contract, &x)),
                        vec![],
                        vec![],
                        vec![],
                        None,
                        None,
                        None,
                    );
                }
                Err(e) => {
                    return make_report(
                        CrossProbeFinding::EvalError,
                        valid_xs.len() as u64,
                        outputs_per_input,
                        vec![],
                        vec![],
                        0,
                        Some(contract_input_map(contract, &x)),
                        vec![],
                        vec![],
                        vec![],
                        None,
                        None,
                        Some(e.to_string()),
                    );
                }
            }
        }
        if req_ok {
            valid_xs.push(x);
            valid_locals.push(base_locals);
        }
    }

    let valid_inputs = valid_xs.len() as u64;
    if valid_xs.is_empty() {
        let finding = if input_domain.exhausts_type() {
            CrossProbeFinding::UnsatisfiablePrecondition
        } else {
            CrossProbeFinding::VacuousInputDomain
        };
        return make_report(
            finding,
            0,
            outputs_per_input,
            vec![],
            vec![],
            0,
            None,
            vec![],
            vec![],
            vec![],
            None,
            None,
            None,
        );
    }

    // 4. Compute pointwise `allowed_outputs[i]` for every `x_i in X`.
    let mut allowed_outputs: Vec<Vec<usize>> = Vec::with_capacity(valid_xs.len());
    let mut total_pairs = 0u64;
    for (i, x) in valid_xs.iter().enumerate() {
        let mut allowed_i = Vec::new();
        for (j, y) in ys.iter().enumerate() {
            if total_pairs >= budget.max_total_pairs {
                return make_report(
                    CrossProbeFinding::BudgetExhausted,
                    valid_inputs,
                    outputs_per_input,
                    vec![],
                    vec![],
                    0,
                    Some(contract_input_map(contract, x)),
                    vec![],
                    vec![],
                    vec![],
                    None,
                    None,
                    None,
                );
            }
            total_pairs += 1;

            match eval_pointwise_relation(
                module,
                contract,
                &valid_locals[i],
                x,
                y,
                &pre_decisions,
                budget.fuel_per_eval,
            ) {
                Ok(true) => allowed_i.push(j),
                Ok(false) => {}
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        CrossProbeFinding::BudgetExhausted,
                        valid_inputs,
                        outputs_per_input,
                        vec![],
                        vec![],
                        0,
                        Some(contract_input_map(contract, x)),
                        vec![],
                        vec![],
                        vec![],
                        None,
                        None,
                        None,
                    );
                }
                Err(e) => {
                    return make_report(
                        CrossProbeFinding::EvalError,
                        valid_inputs,
                        outputs_per_input,
                        vec![],
                        vec![],
                        0,
                        Some(contract_input_map(contract, x)),
                        vec![],
                        vec![],
                        vec![],
                        None,
                        None,
                        Some(e.to_string()),
                    );
                }
            }
        }

        if allowed_i.is_empty() {
            let finding = if output_domain.exhausts_type() {
                CrossProbeFinding::Infeasible
            } else {
                CrossProbeFinding::NoResultInDomain
            };
            let smt2 = if emit_smt2 {
                let mut partial_allowed = allowed_outputs;
                partial_allowed.push(vec![]);
                while partial_allowed.len() < valid_xs.len() {
                    partial_allowed.push((0..ys.len()).collect());
                }
                let partial_problem = BehaviorTableProblem {
                    num_inputs: valid_xs.len(),
                    num_outputs: ys.len(),
                    allowed_outputs: partial_allowed,
                    cross_constraints: vec![],
                    output_exhausts_type: output_domain.exhausts_type(),
                };
                Some(smt_emit_smt2(&partial_problem))
            } else {
                None
            };
            return make_report(
                finding,
                valid_inputs,
                outputs_per_input,
                vec![],
                vec![],
                0,
                Some(contract_input_map(contract, x)),
                vec![],
                vec![],
                vec![],
                None,
                smt2,
                None,
            );
        }
        allowed_outputs.push(allowed_i);
    }

    // 5. Index `X` and extract type-directed candidate value pools from `X`.
    let mut x_index: BTreeMap<Vec<SirValue>, usize> = BTreeMap::new();
    for (idx, x) in valid_xs.iter().enumerate() {
        x_index.entry(x.clone()).or_insert(idx);
    }
    let pools = ValuePools::from_valid_inputs(module, contract, &valid_xs);

    // 6. Ground every cross-input law in `contract.cross_input_laws`.
    let mut grounded_laws_set: BTreeSet<String> = BTreeSet::new();
    let mut partially_grounded_set: BTreeSet<String> = BTreeSet::new();
    let mut grounded_instances = 0u64;
    let mut cross_constraints: Vec<CrossConstraint> = Vec::new();
    let mut seen_eq: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut seen_ne: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut seen_disallowed: BTreeSet<Vec<(usize, usize)>> = BTreeSet::new();

    for &lid in &contract.cross_input_laws {
        let Some(law) = module.law(lid) else {
            continue;
        };

        let (assignments, truncated_pool) = build_law_ground_assignments(law, &pools);
        if truncated_pool {
            partially_grounded_set.insert(law.name.clone());
        }
        if assignments.is_empty() {
            partially_grounded_set.insert(law.name.clone());
            continue;
        }

        for u_vals in &assignments {
            let mut law_locals = BTreeMap::new();
            for (p, v) in law.params.iter().zip(u_vals) {
                law_locals.insert(p.id, v.clone());
            }

            // Evaluate `law.requires` (deferring any guard containing contract calls).
            let mut req_guard_ok = true;
            let mut requires_has_calls = false;
            for req in &law.requires {
                match evaluate_expr_with_locals(
                    module,
                    &req.expr,
                    &law_locals,
                    budget.fuel_per_eval,
                    None,
                ) {
                    Ok(SirValue::Bool(true)) => {}
                    Ok(SirValue::Bool(false)) => {
                        req_guard_ok = false;
                        break;
                    }
                    Ok(_) => unreachable!(),
                    Err(SirEvalError::AbstractContractExecuted { .. }) => {
                        requires_has_calls = true;
                    }
                    Err(SirEvalError::DomainError { .. }) => {
                        req_guard_ok = false;
                        break;
                    }
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return make_report(
                            CrossProbeFinding::BudgetExhausted,
                            valid_inputs,
                            outputs_per_input,
                            grounded_laws_set.into_iter().collect(),
                            partially_grounded_set.into_iter().collect(),
                            grounded_instances,
                            None,
                            vec![],
                            vec![],
                            vec![],
                            None,
                            None,
                            None,
                        );
                    }
                    Err(e) => {
                        return make_report(
                            CrossProbeFinding::EvalError,
                            valid_inputs,
                            outputs_per_input,
                            grounded_laws_set.into_iter().collect(),
                            partially_grounded_set.into_iter().collect(),
                            grounded_instances,
                            None,
                            vec![],
                            vec![],
                            vec![],
                            None,
                            None,
                            Some(e.to_string()),
                        );
                    }
                }
            }
            if !req_guard_ok {
                continue;
            }

            // Evaluate every `ContractCallEvent`'s argument list and check membership in `x_index`.
            let mut event_to_x_idx: BTreeMap<CallEventId, usize> = BTreeMap::new();
            let mut all_in_domain = true;
            let mut domain_err_in_args = false;

            for ev in &law.call_events {
                if ev.in_repeated_context {
                    all_in_domain = false;
                    break;
                }
                let mut arg_vals = Vec::with_capacity(ev.args.len());
                for ae in &ev.args {
                    match evaluate_expr_with_locals(
                        module,
                        ae,
                        &law_locals,
                        budget.fuel_per_eval,
                        None,
                    ) {
                        Ok(v) => arg_vals.push(v),
                        Err(SirEvalError::AbstractContractExecuted { .. }) => {
                            // Nested contract call inside argument: cannot resolve statically.
                            all_in_domain = false;
                            break;
                        }
                        Err(SirEvalError::DomainError { .. }) => {
                            domain_err_in_args = true;
                            break;
                        }
                        Err(SirEvalError::BudgetExhausted { .. }) => {
                            return make_report(
                                CrossProbeFinding::BudgetExhausted,
                                valid_inputs,
                                outputs_per_input,
                                grounded_laws_set.into_iter().collect(),
                                partially_grounded_set.into_iter().collect(),
                                grounded_instances,
                                None,
                                vec![],
                                vec![],
                                vec![],
                                None,
                                None,
                                None,
                            );
                        }
                        Err(e) => {
                            return make_report(
                                CrossProbeFinding::EvalError,
                                valid_inputs,
                                outputs_per_input,
                                grounded_laws_set.into_iter().collect(),
                                partially_grounded_set.into_iter().collect(),
                                grounded_instances,
                                None,
                                vec![],
                                vec![],
                                vec![],
                                None,
                                None,
                                Some(e.to_string()),
                            );
                        }
                    }
                }
                if domain_err_in_args || !all_in_domain {
                    break;
                }
                if let Some(&x_idx) = x_index.get(&arg_vals) {
                    event_to_x_idx.insert(ev.event_id, x_idx);
                } else {
                    all_in_domain = false;
                    break;
                }
            }

            if domain_err_in_args {
                continue;
            }
            if !all_in_domain {
                partially_grounded_set.insert(law.name.clone());
                continue;
            }

            // Grounded instance!
            grounded_instances += 1;
            grounded_laws_set.insert(law.name.clone());

            let ground_res = if !requires_has_calls {
                ground_law_body_conjuncts(
                    module,
                    contract.id,
                    &law.raw_body,
                    &law_locals,
                    &event_to_x_idx,
                    &allowed_outputs,
                    &ys,
                    budget.fuel_per_eval,
                    budget.max_total_pairs,
                    &mut total_pairs,
                    &mut cross_constraints,
                    &mut seen_eq,
                    &mut seen_ne,
                    &mut seen_disallowed,
                )
            } else {
                ground_general_law_with_requires(
                    module,
                    contract.id,
                    law,
                    &law_locals,
                    &event_to_x_idx,
                    &allowed_outputs,
                    &ys,
                    budget.fuel_per_eval,
                    budget.max_total_pairs,
                    &mut total_pairs,
                    &mut cross_constraints,
                    &mut seen_disallowed,
                )
            };

            if let Err(err) = ground_res {
                let finding = match err {
                    SirEvalError::BudgetExhausted { .. } => CrossProbeFinding::BudgetExhausted,
                    _ => CrossProbeFinding::EvalError,
                };
                return make_report(
                    finding,
                    valid_inputs,
                    outputs_per_input,
                    grounded_laws_set.into_iter().collect(),
                    partially_grounded_set.into_iter().collect(),
                    grounded_instances,
                    None,
                    vec![],
                    vec![],
                    vec![],
                    None,
                    None,
                    Some(err.to_string()),
                );
            }
        }
    }

    let grounded_laws: Vec<String> = grounded_laws_set.into_iter().collect();
    let partially_grounded_laws: Vec<String> = partially_grounded_set.into_iter().collect();

    // 7. Solve the finite behavior-table SAT/SMT problem via `vouch-smt`.
    let problem = BehaviorTableProblem {
        num_inputs: valid_xs.len(),
        num_outputs: ys.len(),
        allowed_outputs,
        cross_constraints,
        output_exhausts_type: output_domain.exhausts_type(),
    };

    match solve_behavior_table(&problem, backend, emit_smt2, solver_budget) {
        TableSolveResult::GlobalInfeasible { stats, smt2 } => make_report(
            CrossProbeFinding::GlobalInfeasible,
            valid_inputs,
            outputs_per_input,
            grounded_laws,
            partially_grounded_laws,
            grounded_instances,
            None,
            vec![],
            vec![],
            vec![],
            Some(stats),
            smt2,
            None,
        ),
        TableSolveResult::NoGlobalSolutionInDomain { stats, smt2 } => make_report(
            CrossProbeFinding::NoGlobalSolutionInDomain,
            valid_inputs,
            outputs_per_input,
            grounded_laws,
            partially_grounded_laws,
            grounded_instances,
            None,
            vec![],
            vec![],
            vec![],
            Some(stats),
            smt2,
            None,
        ),
        TableSolveResult::BoundedGlobalUnique { table, stats, smt2 } => {
            let table_a = decode_behavior_table(contract, &valid_xs, &ys, &table);
            let finding = if contract.determinism == Determinism::Nondet {
                CrossProbeFinding::BoundedGlobalFeasibleNondet
            } else {
                CrossProbeFinding::BoundedGlobalUnique
            };
            make_report(
                finding,
                valid_inputs,
                outputs_per_input,
                grounded_laws,
                partially_grounded_laws,
                grounded_instances,
                None,
                vec![],
                table_a,
                vec![],
                Some(stats),
                smt2,
                None,
            )
        }
        TableSolveResult::GlobalAmbiguous {
            table_a,
            table_b,
            diff_input_idx,
            stats,
            smt2,
        } => {
            let diff_in = contract_input_map(contract, &valid_xs[diff_input_idx]);
            let witnesses = vec![
                ys[table_a[diff_input_idx]].clone(),
                ys[table_b[diff_input_idx]].clone(),
            ];
            let dec_a = decode_behavior_table(contract, &valid_xs, &ys, &table_a);
            let dec_b = decode_behavior_table(contract, &valid_xs, &ys, &table_b);
            let finding = if contract.determinism == Determinism::Nondet {
                CrossProbeFinding::BoundedGlobalFeasibleNondet
            } else {
                CrossProbeFinding::GlobalAmbiguous
            };
            make_report(
                finding,
                valid_inputs,
                outputs_per_input,
                grounded_laws,
                partially_grounded_laws,
                grounded_instances,
                Some(diff_in),
                witnesses,
                dec_a,
                dec_b,
                Some(stats),
                smt2,
                None,
            )
        }
        TableSolveResult::BudgetExhausted { stats, smt2 } => make_report(
            CrossProbeFinding::BudgetExhausted,
            valid_inputs,
            outputs_per_input,
            grounded_laws,
            partially_grounded_laws,
            grounded_instances,
            None,
            vec![],
            vec![],
            vec![],
            Some(stats),
            smt2,
            None,
        ),
        TableSolveResult::BackendUnavailable { reason, smt2 } => make_report(
            CrossProbeFinding::BackendUnavailable,
            valid_inputs,
            outputs_per_input,
            grounded_laws,
            partially_grounded_laws,
            grounded_instances,
            None,
            vec![],
            vec![],
            vec![],
            None,
            smt2,
            Some(reason),
        ),
    }
}

/// Type-directed candidate value pools extracted from the valid input set `X`.
struct ValuePools<'a> {
    module: &'a SirModule,
    by_type: BTreeMap<ValType, BTreeSet<SirValue>>,
}

impl<'a> ValuePools<'a> {
    fn from_valid_inputs(
        module: &'a SirModule,
        contract: &SirContract,
        valid_xs: &[Vec<SirValue>],
    ) -> Self {
        let mut pools = Self {
            module,
            by_type: BTreeMap::new(),
        };
        pools
            .by_type
            .entry(ValType::Bool)
            .or_default()
            .extend([SirValue::Bool(false), SirValue::Bool(true)]);

        for x in valid_xs {
            for (param, val) in contract.params.iter().zip(x) {
                pools.collect_value(module, &param.ty, val);
            }
        }
        pools
    }

    fn collect_value(&mut self, module: &SirModule, ty: &ValType, val: &SirValue) {
        self.by_type
            .entry(ty.clone())
            .or_default()
            .insert(val.clone());

        match (ty, val) {
            (ValType::Int, SirValue::Int(n)) => {
                let entry = self.by_type.entry(ValType::Int).or_default();
                entry.insert(SirValue::Int(BigInt::zero()));
                entry.insert(SirValue::Int(-n));
            }
            (ValType::I64, SirValue::I64(i)) => {
                let entry = self.by_type.entry(ValType::I64).or_default();
                entry.insert(SirValue::I64(0));
                if let Some(neg) = i.checked_neg() {
                    entry.insert(SirValue::I64(neg));
                }
            }
            (ValType::U32, SirValue::U32(_)) => {
                self.by_type
                    .entry(ValType::U32)
                    .or_default()
                    .insert(SirValue::U32(0));
            }
            (ValType::U8, SirValue::U8(_)) => {
                self.by_type
                    .entry(ValType::U8)
                    .or_default()
                    .insert(SirValue::U8(0));
            }
            (ValType::Bytes, SirValue::Bytes(items)) => {
                let bytes_entry = self.by_type.entry(ty.clone()).or_default();
                bytes_entry.insert(SirValue::Bytes(vec![]));
                for start in 0..=items.len() {
                    for end in start..=items.len() {
                        bytes_entry.insert(SirValue::Bytes(items[start..end].to_vec()));
                    }
                }
                let u8_entry = self.by_type.entry(ValType::U8).or_default();
                for &b in items {
                    u8_entry.insert(SirValue::U8(b));
                }
            }
            (ValType::List(elem_ty), SirValue::List(items)) => {
                // Collect every contiguous sub-slice (including `[]`, prefixes, suffixes)
                // so laws like `prefix ++ [a, b] ++ suffix` hit every adjacent pair in `X`.
                let list_entry = self.by_type.entry(ty.clone()).or_default();
                list_entry.insert(SirValue::List(vec![]));
                for start in 0..=items.len() {
                    for end in start..=items.len() {
                        list_entry.insert(SirValue::List(items[start..end].to_vec()));
                    }
                }
                for item in items {
                    self.collect_value(module, elem_ty, item);
                }
            }
            (ValType::Map(k_ty, v_ty), SirValue::Map(entries)) => {
                for (k, v) in entries {
                    self.collect_value(module, k_ty, k);
                    self.collect_value(module, v_ty, v);
                }
            }
            (ValType::Tuple(elem_tys), SirValue::Tuple(items)) => {
                for (ety, item) in elem_tys.iter().zip(items) {
                    self.collect_value(module, ety, item);
                }
            }
            (ValType::Option(inner_ty), SirValue::Option(opt)) => {
                self.by_type
                    .entry(ty.clone())
                    .or_default()
                    .insert(SirValue::Option(None));
                if let Some(inner) = opt {
                    self.collect_value(module, inner_ty, inner);
                }
            }
            (ValType::Struct(sid, _), SirValue::Struct { fields, .. }) => {
                if let Some(sdecl) = module.struct_decl(*sid) {
                    for ((_, fty), (_, fval)) in sdecl.fields.iter().zip(fields) {
                        self.collect_value(module, fty, fval);
                    }
                }
            }
            (
                ValType::Enum(eid, _),
                SirValue::Enum {
                    variant_idx,
                    payload: Some(p),
                    ..
                },
            ) => {
                if let Some(edecl) = module.enum_decl(*eid)
                    && let Some((_, Some(pty))) = edecl.variants.get(*variant_idx)
                {
                    self.collect_value(module, pty, p);
                }
            }
            (ValType::Checked { inner, .. }, SirValue::Checked { value, .. }) => {
                self.collect_value(module, inner, value);
            }
            _ => {}
        }
    }

    fn values_for_type(&self, ty: &ValType) -> Vec<SirValue> {
        let mut set: BTreeSet<SirValue> = self.by_type.get(ty).cloned().unwrap_or_default();

        if let ValType::Checked {
            inner,
            pred_id,
            pred_name,
        } = ty
        {
            let fuel = SearchBudget::default().fuel_per_eval;
            let resolved_pred_id = self
                .module
                .function(*pred_id)
                .or_else(|| self.module.find_function(pred_name))
                .map_or(*pred_id, |f| f.id);
            for inner_cand in self.values_for_type(inner) {
                if crate::eval_checked_predicate(
                    self.module,
                    resolved_pred_id,
                    pred_name,
                    &inner_cand,
                    fuel,
                ) {
                    set.insert(SirValue::Checked {
                        pred_id: resolved_pred_id,
                        pred_name: pred_name.clone(),
                        value: Box::new(inner_cand),
                    });
                }
            }
        }

        let mut vals: Vec<SirValue> = set.into_iter().collect();

        if vals.is_empty() && *ty == ValType::Int {
            vals.push(SirValue::Int(BigInt::zero()));
        }

        // Order lists shortest-first so empty prefixes/suffixes are always explored first.
        if matches!(ty, ValType::List(_)) {
            vals.sort_by(|a, b| match (a, b) {
                (SirValue::List(la), SirValue::List(lb)) => {
                    la.len().cmp(&lb.len()).then(la.cmp(lb))
                }
                _ => a.cmp(b),
            });
        }

        vals
    }
}

fn build_law_ground_assignments(law: &SirLaw, pools: &ValuePools) -> (Vec<Vec<SirValue>>, bool) {
    if law.params.is_empty() {
        return (vec![vec![]], false);
    }

    let mut acc: Vec<Vec<SirValue>> = vec![Vec::new()];
    let mut truncated = false;
    for p in &law.params {
        let candidates = pools.values_for_type(&p.ty);
        if candidates.is_empty() {
            return (vec![], true);
        }
        let mut next = Vec::new();
        'outer: for prefix in &acc {
            for cand in &candidates {
                if next.len() >= MAX_GROUND_INSTANCES_PER_LAW {
                    truncated = true;
                    break 'outer;
                }
                let mut row = prefix.clone();
                row.push(cand.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    (acc, truncated)
}

fn unwrap_trivial_block(mut expr: &SirExpr) -> &SirExpr {
    while let TypedExprKind::Block {
        stmts,
        tail: Some(inner),
    } = &expr.kind
        && stmts.is_empty()
    {
        expr = inner;
    }
    expr
}

fn split_and_conjuncts<'a>(expr: &'a SirExpr, out: &mut Vec<&'a SirExpr>) {
    let expr = unwrap_trivial_block(expr);
    if let TypedExprKind::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &expr.kind
    {
        split_and_conjuncts(lhs, out);
        split_and_conjuncts(rhs, out);
    } else {
        out.push(expr);
    }
}

fn collect_expr_call_events(expr: &SirExpr, target: ContractId, out: &mut Vec<CallEventId>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::IntCast { expr: inner, .. } => {
            collect_expr_call_events(inner, target, out);
        }
        TypedExprKind::TupleLit(items)
        | TypedExprKind::ListLit { items, .. }
        | TypedExprKind::StructLit { fields: items, .. } => {
            for it in items {
                collect_expr_call_events(it, target, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_expr_call_events(k, target, out);
                collect_expr_call_events(v, target, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. } => {
            collect_expr_call_events(inner, target, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_expr_call_events(p, target, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_call_events(lhs, target, out);
            collect_expr_call_events(rhs, target, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_call_events(cond, target, out);
            collect_expr_call_events(then_branch, target, out);
            if let Some(eb) = else_branch {
                collect_expr_call_events(eb, target, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_expr_call_events(scrutinee, target, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_expr_call_events(g, target, out);
                }
                collect_expr_call_events(&arm.body, target, out);
            }
        }
        TypedExprKind::Call {
            event_id,
            target: call_t,
            args,
            ..
        } => {
            for a in args {
                collect_expr_call_events(&a.expr, target, out);
            }
            if *call_t == CallTarget::Contract(target) {
                out.push(*event_id);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a) => collect_expr_call_events(a, target, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b } => {
                collect_expr_call_events(a, target, out);
                collect_expr_call_events(b, target, out);
            }
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_expr_call_events(map, target, out);
                collect_expr_call_events(key, target, out);
                collect_expr_call_events(val, target, out);
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                collect_expr_call_events(list, target, out);
                collect_expr_call_events(body, target, out);
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_expr_call_events(list, target, out);
                collect_expr_call_events(init, target, out);
                collect_expr_call_events(body, target, out);
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                collect_expr_call_events(map, target, out);
                collect_expr_call_events(body, target, out);
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            collect_expr_call_events(coll, target, out);
            collect_expr_call_events(body, target, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                match s {
                    vouch_front::sema::TypedStmt::Let { value, .. }
                    | vouch_front::sema::TypedStmt::Assign { value, .. }
                    | vouch_front::sema::TypedStmt::Expr { expr: value, .. } => {
                        collect_expr_call_events(value, target, out);
                    }
                    vouch_front::sema::TypedStmt::For { iter, .. } => {
                        collect_expr_call_events(iter, target, out);
                    }
                }
            }
            if let Some(t) = tail {
                collect_expr_call_events(t, target, out);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn ground_law_body_conjuncts(
    module: &SirModule,
    contract_id: ContractId,
    raw_body: &SirExpr,
    law_locals: &BTreeMap<LocalId, SirValue>,
    event_to_x_idx: &BTreeMap<CallEventId, usize>,
    allowed_outputs: &[Vec<usize>],
    ys: &[SirValue],
    fuel_per_eval: u64,
    max_total_pairs: u64,
    total_pairs: &mut u64,
    cross_constraints: &mut Vec<CrossConstraint>,
    seen_eq: &mut BTreeSet<(usize, usize)>,
    seen_ne: &mut BTreeSet<(usize, usize)>,
    seen_disallowed: &mut BTreeSet<Vec<(usize, usize)>>,
) -> Result<(), SirEvalError> {
    let mut conjuncts = Vec::new();
    split_and_conjuncts(raw_body, &mut conjuncts);

    // If splitting into multiple conjuncts hits a short-circuit domain error on a later conjunct,
    // fall back cleanly to evaluating `raw_body` as a whole.
    if conjuncts.len() > 1 {
        let mut staged_constraints: Vec<CrossConstraint> = Vec::new();
        let mut staged_eq = seen_eq.clone();
        let mut staged_ne = seen_ne.clone();
        let mut staged_disallowed = seen_disallowed.clone();
        let mut split_domain_error = false;

        for conj in &conjuncts {
            match ground_single_predicate(
                module,
                contract_id,
                conj,
                law_locals,
                event_to_x_idx,
                allowed_outputs,
                ys,
                fuel_per_eval,
                max_total_pairs,
                total_pairs,
                &mut staged_constraints,
                &mut staged_eq,
                &mut staged_ne,
                &mut staged_disallowed,
            ) {
                Ok(()) => {}
                Err(SirEvalError::DomainError { .. }) => {
                    split_domain_error = true;
                    break;
                }
                Err(e) => return Err(e),
            }
        }

        if !split_domain_error {
            cross_constraints.extend(staged_constraints);
            *seen_eq = staged_eq;
            *seen_ne = staged_ne;
            *seen_disallowed = staged_disallowed;
            return Ok(());
        }
    }

    ground_single_predicate(
        module,
        contract_id,
        raw_body,
        law_locals,
        event_to_x_idx,
        allowed_outputs,
        ys,
        fuel_per_eval,
        max_total_pairs,
        total_pairs,
        cross_constraints,
        seen_eq,
        seen_ne,
        seen_disallowed,
    )
}

#[allow(clippy::too_many_arguments)]
fn ground_single_predicate(
    module: &SirModule,
    contract_id: ContractId,
    expr: &SirExpr,
    law_locals: &BTreeMap<LocalId, SirValue>,
    event_to_x_idx: &BTreeMap<CallEventId, usize>,
    allowed_outputs: &[Vec<usize>],
    ys: &[SirValue],
    fuel_per_eval: u64,
    max_total_pairs: u64,
    total_pairs: &mut u64,
    cross_constraints: &mut Vec<CrossConstraint>,
    seen_eq: &mut BTreeSet<(usize, usize)>,
    seen_ne: &mut BTreeSet<(usize, usize)>,
    seen_disallowed: &mut BTreeSet<Vec<(usize, usize)>>,
) -> Result<(), SirEvalError> {
    let expr = unwrap_trivial_block(expr);
    // Fast paths for `C(e_1) == C(e_2)` and `C(e_1) != C(e_2)`.
    if let TypedExprKind::Binary {
        op: op @ (BinOp::Eq | BinOp::Ne),
        lhs,
        rhs,
    } = &expr.kind
        && let TypedExprKind::Call {
            event_id: ev_l,
            target: CallTarget::Contract(cid_l),
            ..
        } = &unwrap_trivial_block(lhs).kind
        && let TypedExprKind::Call {
            event_id: ev_r,
            target: CallTarget::Contract(cid_r),
            ..
        } = &unwrap_trivial_block(rhs).kind
        && *cid_l == contract_id
        && *cid_r == contract_id
        && let (Some(&a), Some(&b)) = (event_to_x_idx.get(ev_l), event_to_x_idx.get(ev_r))
    {
        match op {
            BinOp::Eq => {
                if a != b {
                    let key = (a.min(b), a.max(b));
                    if seen_eq.insert(key) {
                        cross_constraints
                            .push(CrossConstraint::EqualOutputs { a: key.0, b: key.1 });
                    }
                }
            }
            BinOp::Ne => {
                let key = (a.min(b), a.max(b));
                if seen_ne.insert(key) {
                    cross_constraints.push(CrossConstraint::NotEqualOutputs { a: key.0, b: key.1 });
                }
            }
            _ => unreachable!(),
        }
        return Ok(());
    }

    // General path: find all call events appearing in `expr`, group by unique input index `x_idx`,
    // and emit `DisallowedCombo` for every combination of allowed outputs where `expr` evaluates to `false`.
    let mut expr_events = Vec::new();
    collect_expr_call_events(expr, contract_id, &mut expr_events);

    let mut x_idx_to_events: BTreeMap<usize, Vec<CallEventId>> = BTreeMap::new();
    for ev_id in expr_events {
        if let Some(&x_idx) = event_to_x_idx.get(&ev_id) {
            x_idx_to_events.entry(x_idx).or_default().push(ev_id);
        }
    }

    let unique_inputs: Vec<usize> = x_idx_to_events.keys().copied().collect();
    if unique_inputs.is_empty() {
        let empty_overrides = BTreeMap::new();
        match evaluate_expr_with_call_events(
            module,
            expr,
            law_locals,
            fuel_per_eval,
            contract_id,
            &empty_overrides,
        )? {
            SirValue::Bool(true) => return Ok(()),
            SirValue::Bool(false) => {
                if seen_disallowed.insert(vec![]) {
                    cross_constraints.push(CrossConstraint::DisallowedCombo {
                        assignments: vec![],
                    });
                }
                return Ok(());
            }
            _ => unreachable!(),
        }
    }

    let mut chosen: Vec<(usize, usize)> = Vec::with_capacity(unique_inputs.len());
    let mut overrides: BTreeMap<CallEventId, SirValue> = BTreeMap::new();
    enumerate_combo_constraints(
        module,
        contract_id,
        &[],
        expr,
        law_locals,
        &unique_inputs,
        &x_idx_to_events,
        allowed_outputs,
        ys,
        0,
        &mut chosen,
        &mut overrides,
        fuel_per_eval,
        max_total_pairs,
        total_pairs,
        cross_constraints,
        seen_disallowed,
    )
}

#[allow(clippy::too_many_arguments)]
fn ground_general_law_with_requires(
    module: &SirModule,
    contract_id: ContractId,
    law: &SirLaw,
    law_locals: &BTreeMap<LocalId, SirValue>,
    event_to_x_idx: &BTreeMap<CallEventId, usize>,
    allowed_outputs: &[Vec<usize>],
    ys: &[SirValue],
    fuel_per_eval: u64,
    max_total_pairs: u64,
    total_pairs: &mut u64,
    cross_constraints: &mut Vec<CrossConstraint>,
    seen_disallowed: &mut BTreeSet<Vec<(usize, usize)>>,
) -> Result<(), SirEvalError> {
    let mut x_idx_to_events: BTreeMap<usize, Vec<CallEventId>> = BTreeMap::new();
    for (&ev_id, &x_idx) in event_to_x_idx {
        x_idx_to_events.entry(x_idx).or_default().push(ev_id);
    }
    let unique_inputs: Vec<usize> = x_idx_to_events.keys().copied().collect();
    let req_exprs: Vec<&SirExpr> = law.requires.iter().map(|r| &r.expr).collect();

    let mut chosen: Vec<(usize, usize)> = Vec::with_capacity(unique_inputs.len());
    let mut overrides: BTreeMap<CallEventId, SirValue> = BTreeMap::new();
    enumerate_combo_constraints(
        module,
        contract_id,
        &req_exprs,
        &law.raw_body,
        law_locals,
        &unique_inputs,
        &x_idx_to_events,
        allowed_outputs,
        ys,
        0,
        &mut chosen,
        &mut overrides,
        fuel_per_eval,
        max_total_pairs,
        total_pairs,
        cross_constraints,
        seen_disallowed,
    )
}

#[allow(clippy::too_many_arguments)]
fn enumerate_combo_constraints(
    module: &SirModule,
    contract_id: ContractId,
    req_exprs: &[&SirExpr],
    body: &SirExpr,
    law_locals: &BTreeMap<LocalId, SirValue>,
    unique_inputs: &[usize],
    x_idx_to_events: &BTreeMap<usize, Vec<CallEventId>>,
    allowed_outputs: &[Vec<usize>],
    ys: &[SirValue],
    depth: usize,
    chosen: &mut Vec<(usize, usize)>,
    overrides: &mut BTreeMap<CallEventId, SirValue>,
    fuel_per_eval: u64,
    max_total_pairs: u64,
    total_pairs: &mut u64,
    cross_constraints: &mut Vec<CrossConstraint>,
    seen_disallowed: &mut BTreeSet<Vec<(usize, usize)>>,
) -> Result<(), SirEvalError> {
    if depth == unique_inputs.len() {
        if *total_pairs >= max_total_pairs {
            return Err(SirEvalError::BudgetExhausted {
                limit: max_total_pairs,
                span: body.span,
            });
        }
        *total_pairs += 1;

        for req in req_exprs {
            match evaluate_expr_with_call_events(
                module,
                req,
                law_locals,
                fuel_per_eval,
                contract_id,
                overrides,
            )? {
                SirValue::Bool(true) => {}
                SirValue::Bool(false) => return Ok(()),
                _ => unreachable!(),
            }
        }

        match evaluate_expr_with_call_events(
            module,
            body,
            law_locals,
            fuel_per_eval,
            contract_id,
            overrides,
        )? {
            SirValue::Bool(true) => {}
            SirValue::Bool(false) => {
                if seen_disallowed.insert(chosen.clone()) {
                    cross_constraints.push(CrossConstraint::DisallowedCombo {
                        assignments: chosen.clone(),
                    });
                }
            }
            _ => unreachable!(),
        }
        return Ok(());
    }

    let x_idx = unique_inputs[depth];
    let events = &x_idx_to_events[&x_idx];
    for &y_idx in &allowed_outputs[x_idx] {
        chosen.push((x_idx, y_idx));
        let y_val = &ys[y_idx];
        for &ev_id in events {
            overrides.insert(ev_id, y_val.clone());
        }
        enumerate_combo_constraints(
            module,
            contract_id,
            req_exprs,
            body,
            law_locals,
            unique_inputs,
            x_idx_to_events,
            allowed_outputs,
            ys,
            depth + 1,
            chosen,
            overrides,
            fuel_per_eval,
            max_total_pairs,
            total_pairs,
            cross_constraints,
            seen_disallowed,
        )?;
        chosen.pop();
    }
    Ok(())
}

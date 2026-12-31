use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use vouch_sir::{DecisionExpect, SirContract, SirModule};

use crate::{
    InputDomainSpec, OutputDomainSpec, PreDecision, SearchBudget, SirEvalError, SirValue,
    eval_pointwise_relation, evaluate_expr_with_locals, remap_sir_value_for_module,
};

/// Maximum number of concrete witness samples stored per diff category.
const MAX_DIFF_WITNESSES: usize = 16;

/// Verdict of contract-to-contract semantic comparison over a finite domain `X × Y`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ContractDiffFinding {
    EquivalentInDomain,
    RefinementInDomain,
    IncompatibleChange,
    VacuousInputDomain,
    BudgetExhausted,
    EvalError,
}

impl ContractDiffFinding {
    pub fn exit_code(&self) -> i32 {
        match self {
            ContractDiffFinding::EquivalentInDomain => 0,
            ContractDiffFinding::RefinementInDomain | ContractDiffFinding::IncompatibleChange => 1,
            ContractDiffFinding::EvalError => 2,
            ContractDiffFinding::VacuousInputDomain | ContractDiffFinding::BudgetExhausted => 3,
        }
    }
}

/// Concrete input/output witness belonging to `S_old \ S_new` or `S_new \ S_old`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ContractBehaviorWitness {
    pub input: BTreeMap<String, SirValue>,
    pub output: SirValue,
}

/// Report emitted by `diff_contracts` (`vouch diff --semantic --contracts`).
#[derive(Debug, Clone, Serialize)]
pub struct ContractDiffReport {
    pub command: &'static str,
    pub old_target: String,
    pub new_target: String,
    pub old_digest: String,
    pub new_digest: String,
    pub finding: ContractDiffFinding,
    pub input_domain: String,
    pub output_domain: String,
    pub inputs_checked: u64,
    pub common_valid_inputs: u64,
    pub pairs_checked: u64,
    pub precondition_strengthened: Vec<BTreeMap<String, SirValue>>,
    pub precondition_weakened: Vec<BTreeMap<String, SirValue>>,
    pub removed_behaviors: Vec<ContractBehaviorWitness>,
    pub added_behaviors: Vec<ContractBehaviorWitness>,
    pub omitted_cross_laws_old: Vec<String>,
    pub omitted_cross_laws_new: Vec<String>,
}

fn eval_contract_decisions<'a>(
    module: &'a SirModule,
    contract: &SirContract,
    fuel_per_eval: u64,
) -> Result<Vec<PreDecision<'a>>, SirEvalError> {
    let mut out = Vec::new();
    let empty = BTreeMap::new();
    for &did in &contract.decisions {
        if let Some(dec) = module.decision(did) {
            let mut dinps = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                dinps.push(evaluate_expr_with_locals(
                    module,
                    ie,
                    &empty,
                    fuel_per_eval,
                    None,
                )?);
            }
            match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    let dexp =
                        evaluate_expr_with_locals(module, exp_expr, &empty, fuel_per_eval, None)?;
                    out.push(PreDecision::Exact(dinps, dexp));
                }
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => {
                    out.push(PreDecision::Where {
                        inputs: dinps,
                        binder_id: *binder_id,
                        predicate,
                    });
                }
            }
        }
    }
    Ok(out)
}

fn eval_contract_requires_all(
    module: &SirModule,
    contract: &SirContract,
    x: &[SirValue],
    fuel_per_eval: u64,
) -> Result<(bool, BTreeMap<vouch_front::sema::LocalId, SirValue>), SirEvalError> {
    let mut locals = BTreeMap::new();
    for (p, v) in contract.params.iter().zip(x) {
        locals.insert(p.id, v.clone());
    }
    for req in &contract.requires {
        match evaluate_expr_with_locals(module, &req.expr, &locals, fuel_per_eval, None)? {
            SirValue::Bool(true) => {}
            SirValue::Bool(false) => return Ok((false, locals)),
            _ => unreachable!(),
        }
    }
    Ok((true, locals))
}

fn input_map_for_contract(contract: &SirContract, x: &[SirValue]) -> BTreeMap<String, SirValue> {
    contract
        .params
        .iter()
        .zip(x)
        .map(|(p, v)| (p.name.clone(), v.clone()))
        .collect()
}

/// Compares two contracts (`old_contract` in `old_mod` vs `new_contract` in `new_mod`) over
/// `input_domain × output_domain`, classifying equivalence, behavioral refinement, or
/// incompatible change (strengthened precondition or newly permitted behavior).
pub fn diff_contracts(
    old_mod: &SirModule,
    old_contract: &SirContract,
    new_mod: &SirModule,
    new_contract: &SirContract,
    input_domain: &InputDomainSpec,
    output_domain: &OutputDomainSpec,
    budget: SearchBudget,
) -> ContractDiffReport {
    let omitted_cross_laws_old: Vec<String> = old_contract
        .cross_input_laws
        .iter()
        .filter_map(|&lid| old_mod.law(lid).map(|l| l.name.clone()))
        .collect();
    let omitted_cross_laws_new: Vec<String> = new_contract
        .cross_input_laws
        .iter()
        .filter_map(|&lid| new_mod.law(lid).map(|l| l.name.clone()))
        .collect();

    let mut inputs_checked = 0u64;
    let mut common_valid_inputs = 0u64;
    let mut pairs_checked = 0u64;
    let mut precondition_strengthened: Vec<BTreeMap<String, SirValue>> = Vec::new();
    let mut precondition_weakened: Vec<BTreeMap<String, SirValue>> = Vec::new();
    let mut removed_behaviors: Vec<ContractBehaviorWitness> = Vec::new();
    let mut added_behaviors: Vec<ContractBehaviorWitness> = Vec::new();

    let make_report =
        |finding: ContractDiffFinding,
         inputs_checked: u64,
         common_valid_inputs: u64,
         pairs_checked: u64,
         precondition_strengthened: Vec<BTreeMap<String, SirValue>>,
         precondition_weakened: Vec<BTreeMap<String, SirValue>>,
         removed_behaviors: Vec<ContractBehaviorWitness>,
         added_behaviors: Vec<ContractBehaviorWitness>| ContractDiffReport {
            command: "diff-contracts",
            old_target: old_contract.name.clone(),
            new_target: new_contract.name.clone(),
            old_digest: old_contract.semantic_digest.clone(),
            new_digest: new_contract.semantic_digest.clone(),
            finding,
            input_domain: input_domain.display_summary(),
            output_domain: output_domain.display_str().to_string(),
            inputs_checked,
            common_valid_inputs,
            pairs_checked,
            precondition_strengthened,
            precondition_weakened,
            removed_behaviors,
            added_behaviors,
            omitted_cross_laws_old: omitted_cross_laws_old.clone(),
            omitted_cross_laws_new: omitted_cross_laws_new.clone(),
        };

    if old_contract.params.len() != new_contract.params.len() {
        return make_report(
            ContractDiffFinding::EvalError,
            0,
            0,
            0,
            vec![],
            vec![],
            vec![],
            vec![],
        );
    }

    let old_decisions = match eval_contract_decisions(old_mod, old_contract, budget.fuel_per_eval) {
        Ok(d) => d,
        Err(SirEvalError::BudgetExhausted { .. }) => {
            return make_report(
                ContractDiffFinding::BudgetExhausted,
                0,
                0,
                0,
                vec![],
                vec![],
                vec![],
                vec![],
            );
        }
        Err(_) => {
            return make_report(
                ContractDiffFinding::EvalError,
                0,
                0,
                0,
                vec![],
                vec![],
                vec![],
                vec![],
            );
        }
    };
    let new_decisions = match eval_contract_decisions(new_mod, new_contract, budget.fuel_per_eval) {
        Ok(d) => d,
        Err(SirEvalError::BudgetExhausted { .. }) => {
            return make_report(
                ContractDiffFinding::BudgetExhausted,
                0,
                0,
                0,
                vec![],
                vec![],
                vec![],
                vec![],
            );
        }
        Err(_) => {
            return make_report(
                ContractDiffFinding::EvalError,
                0,
                0,
                0,
                vec![],
                vec![],
                vec![],
                vec![],
            );
        }
    };

    // Materialize candidate outputs remapped once for both modules.
    let mut outputs: Vec<(SirValue, SirValue)> = Vec::new();
    let mut outputs_truncated = false;
    for y in output_domain.iter_values() {
        if (outputs.len() as u64) >= budget.max_outputs_per_input {
            outputs_truncated = true;
            break;
        }
        let old_y = remap_sir_value_for_module(&y, old_mod);
        let new_y = remap_sir_value_for_module(&y, new_mod);
        outputs.push((old_y, new_y));
    }

    let (raw_inputs, inputs_truncated) = input_domain.enumerate_bounded(budget.max_inputs);
    let mut any_valid_in_either = false;

    for raw_x in &raw_inputs {
        if raw_x.len() != old_contract.params.len() {
            return make_report(
                ContractDiffFinding::EvalError,
                inputs_checked,
                common_valid_inputs,
                pairs_checked,
                precondition_strengthened,
                precondition_weakened,
                removed_behaviors,
                added_behaviors,
            );
        }

        inputs_checked += 1;
        let old_x: Vec<SirValue> = raw_x
            .iter()
            .map(|v| remap_sir_value_for_module(v, old_mod))
            .collect();
        let new_x: Vec<SirValue> = raw_x
            .iter()
            .map(|v| remap_sir_value_for_module(v, new_mod))
            .collect();

        let (p_old, old_locals) =
            match eval_contract_requires_all(old_mod, old_contract, &old_x, budget.fuel_per_eval) {
                Ok(res) => res,
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ContractDiffFinding::BudgetExhausted,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
                Err(_) => {
                    return make_report(
                        ContractDiffFinding::EvalError,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
            };

        let (p_new, new_locals) =
            match eval_contract_requires_all(new_mod, new_contract, &new_x, budget.fuel_per_eval) {
                Ok(res) => res,
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ContractDiffFinding::BudgetExhausted,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
                Err(_) => {
                    return make_report(
                        ContractDiffFinding::EvalError,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
            };

        if p_old || p_new {
            any_valid_in_either = true;
        }
        if p_old && !p_new {
            if precondition_strengthened.len() < MAX_DIFF_WITNESSES {
                precondition_strengthened.push(input_map_for_contract(old_contract, &old_x));
            }
            continue;
        }
        if !p_old && p_new {
            if precondition_weakened.len() < MAX_DIFF_WITNESSES {
                precondition_weakened.push(input_map_for_contract(new_contract, &new_x));
            }
            continue;
        }
        if !p_old && !p_new {
            continue;
        }

        common_valid_inputs += 1;
        let x_map = input_map_for_contract(old_contract, &old_x);

        for (old_y, new_y) in &outputs {
            if pairs_checked >= budget.max_total_pairs {
                return make_report(
                    ContractDiffFinding::BudgetExhausted,
                    inputs_checked,
                    common_valid_inputs,
                    pairs_checked,
                    precondition_strengthened,
                    precondition_weakened,
                    removed_behaviors,
                    added_behaviors,
                );
            }
            pairs_checked += 1;

            let old_ok = match eval_pointwise_relation(
                old_mod,
                old_contract,
                &old_locals,
                &old_x,
                old_y,
                &old_decisions,
                budget.fuel_per_eval,
            ) {
                Ok(b) => b,
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ContractDiffFinding::BudgetExhausted,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
                Err(_) => {
                    return make_report(
                        ContractDiffFinding::EvalError,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
            };

            let new_ok = match eval_pointwise_relation(
                new_mod,
                new_contract,
                &new_locals,
                &new_x,
                new_y,
                &new_decisions,
                budget.fuel_per_eval,
            ) {
                Ok(b) => b,
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ContractDiffFinding::BudgetExhausted,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
                Err(_) => {
                    return make_report(
                        ContractDiffFinding::EvalError,
                        inputs_checked,
                        common_valid_inputs,
                        pairs_checked,
                        precondition_strengthened,
                        precondition_weakened,
                        removed_behaviors,
                        added_behaviors,
                    );
                }
            };

            match (old_ok, new_ok) {
                (true, false) if removed_behaviors.len() < MAX_DIFF_WITNESSES => {
                    removed_behaviors.push(ContractBehaviorWitness {
                        input: x_map.clone(),
                        output: old_y.clone(),
                    });
                }
                (false, true) if added_behaviors.len() < MAX_DIFF_WITNESSES => {
                    added_behaviors.push(ContractBehaviorWitness {
                        input: x_map.clone(),
                        output: new_y.clone(),
                    });
                }
                _ => {}
            }
        }
    }

    if (inputs_truncated || outputs_truncated)
        && precondition_strengthened.is_empty()
        && added_behaviors.is_empty()
    {
        return make_report(
            ContractDiffFinding::BudgetExhausted,
            inputs_checked,
            common_valid_inputs,
            pairs_checked,
            precondition_strengthened,
            precondition_weakened,
            removed_behaviors,
            added_behaviors,
        );
    }

    let finding = if !precondition_strengthened.is_empty() || !added_behaviors.is_empty() {
        ContractDiffFinding::IncompatibleChange
    } else if !removed_behaviors.is_empty() || !precondition_weakened.is_empty() {
        ContractDiffFinding::RefinementInDomain
    } else if !any_valid_in_either {
        ContractDiffFinding::VacuousInputDomain
    } else {
        ContractDiffFinding::EquivalentInDomain
    };

    make_report(
        finding,
        inputs_checked,
        common_valid_inputs,
        pairs_checked,
        precondition_strengthened,
        precondition_weakened,
        removed_behaviors,
        added_behaviors,
    )
}

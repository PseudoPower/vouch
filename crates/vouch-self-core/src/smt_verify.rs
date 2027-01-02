#![forbid(unsafe_code)]
#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]

use alloc::vec;
use alloc::vec::Vec;
use vouch_rt::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct LitSpec {
    pub var_id: vouch_rt::Int,
    pub is_neg: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TableAssignmentSpec {
    pub input_idx: vouch_rt::Int,
    pub output_idx: vouch_rt::Int,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CrossConstraintSpec {
    EqualOutputs((vouch_rt::Int, vouch_rt::Int)),
    NotEqualOutputs((vouch_rt::Int, vouch_rt::Int)),
    DisallowedCombo(Vec<TableAssignmentSpec>),
}

pub fn eval_lit(lit: &LitSpec, model: &Vec<bool>) -> bool {
    match vouch_rt::list_get(model.as_slice(), &lit.var_id) {
        Some(val) => if lit.is_neg {
            (!(val))
        } else {
            val
        },
        None => false,
    }
}

pub fn clause_satisfied(clause: &Vec<LitSpec>, model: &Vec<bool>) -> bool {
    for lit in ((*clause).clone()).into_iter() {
        if eval_lit(&lit, model) {
            return true;
        };
    }
    false
}

pub fn verify_model(num_vars: &vouch_rt::Int, clauses: &Vec<Vec<LitSpec>>, model: &Vec<bool>) -> bool {
    if ((num_vars < &vouch_rt::int(0)) || (&vouch_rt::list_len(model.as_slice()) < num_vars)) {
        return false;
    };
    for clause in ((*clauses).clone()).into_iter() {
        if (!(clause_satisfied(&clause, model))) {
            return false;
        };
    }
    true
}

pub fn constraint_satisfied(c: &CrossConstraintSpec, table: &Vec<vouch_rt::Int>) -> bool {
    match (*c).clone() {
        CrossConstraintSpec::EqualOutputs((a, b)) => {
            match (vouch_rt::list_get(table.as_slice(), &a), vouch_rt::list_get(table.as_slice(), &b)) {
                (Some(va), Some(vb)) => (&va == &vb),
                _ => true,
            }
        },
        CrossConstraintSpec::NotEqualOutputs((a_1, b_1)) => {
            match (vouch_rt::list_get(table.as_slice(), &a_1), vouch_rt::list_get(table.as_slice(), &b_1)) {
                (Some(va_1), Some(vb_1)) => (&va_1 != &vb_1),
                _ => true,
            }
        },
        CrossConstraintSpec::DisallowedCombo(assignments) => {
            for pair in (assignments.clone()).into_iter() {
                match vouch_rt::list_get(table.as_slice(), &pair.input_idx) {
                    Some(actual_y) => {
                        if (&actual_y != &pair.output_idx) {
                            return true;
                        }
                    },
                    None => return true,
                };
            }
            false
        },
    }
}

pub fn verify_table_solution(num_inputs: &vouch_rt::Int, allowed_outputs: &Vec<Vec<vouch_rt::Int>>, cross_constraints: &Vec<CrossConstraintSpec>, table: &Vec<vouch_rt::Int>) -> bool {
    if (&vouch_rt::list_len(table.as_slice()) != num_inputs) {
        return false;
    };
    let mut idx: vouch_rt::Int = vouch_rt::int(0);
    for y in ((*table).clone()).into_iter() {
        match vouch_rt::list_get(allowed_outputs.as_slice(), &idx) {
            Some(allowed_i) => {
                if (!(vouch_rt::list_contains(allowed_i.as_slice(), &y))) {
                    return false;
                }
            },
            None => return false,
        };
        idx = (&idx + &vouch_rt::int(1));
    }
    for c in ((*cross_constraints).clone()).into_iter() {
        if (!(constraint_satisfied(&c, table))) {
            return false;
        };
    }
    true
}

#![forbid(unsafe_code)]
#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]

use alloc::vec;
use alloc::vec::Vec;
use vouch_rt::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct AffineForm {
    pub coeffs: BTreeMap<u64, vouch_rt::Int>,
    pub constant: vouch_rt::Int,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct WeightedConstraint {
    pub constraint: LinearConstraint,
    pub weight: vouch_rt::Int,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LinearConstraint {
    EqZero(AffineForm),
    GeZero(AffineForm),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum FarkasVerdict {
    Valid,
    NegativeWeightOnInequality,
    NonLinearGoal,
    InequalityUsedForEqualityGoal,
    NonZeroResidual,
}

pub fn add_scaled(acc: &AffineForm, other: &AffineForm, factor: &vouch_rt::Int) -> AffineForm {
    if (factor == &vouch_rt::int(0)) {
        return (*acc).clone();
    };
    if (&vouch_rt::map_len(&other.coeffs) == &vouch_rt::int(0)) {
        return AffineForm { coeffs: (acc.coeffs).clone(), constant: (&acc.constant + &((&other.constant * factor))) };
    };
    let mut coeffs: BTreeMap<u64, vouch_rt::Int> = (acc.coeffs).clone();
    for (k, v) in ((other.coeffs).clone()).into_iter() {
        let delta: vouch_rt::Int = (&v * factor);
        if (&delta != &vouch_rt::int(0)) {
            let prev: vouch_rt::Int = match vouch_rt::map_get(&coeffs, &k) {
                Some(p) => p.clone(),
                None => vouch_rt::int(0),
            };
            let next: vouch_rt::Int = (&prev + &delta);
            if (&next == &vouch_rt::int(0)) {
                coeffs.remove(&k);
            } else {
                coeffs.insert(k, next.clone());
            }
        };
    }
    AffineForm { coeffs: coeffs.clone(), constant: (&acc.constant + &((&other.constant * factor))) }
}

pub fn head_is_neg_ineq(hyps: &Vec<WeightedConstraint>) -> bool {
    for wh in ((*hyps).clone()).into_iter() {
        return match (wh.constraint).clone() {
            LinearConstraint::GeZero(_) => (&wh.weight < &vouch_rt::int(0)),
            LinearConstraint::EqZero(_) => false,
        };
    }
    false
}

pub fn all_zero_weight_ineqs(hyps: &Vec<WeightedConstraint>) -> bool {
    let mut any_seen: bool = false;
    for wh in ((*hyps).clone()).into_iter() {
        any_seen = true;
        match (wh.constraint).clone() {
            LinearConstraint::EqZero(_) => return false,
            LinearConstraint::GeZero(_) => {
                if (&wh.weight != &vouch_rt::int(0)) {
                    return false;
                }
            },
        };
    }
    any_seen
}

pub fn single_neg_const_ineq(hyps: &Vec<WeightedConstraint>) -> bool {
    let mut seen: bool = false;
    let mut ok: bool = false;
    for wh in ((*hyps).clone()).into_iter() {
        if seen {
            return false;
        };
        seen = true;
        ok = match (wh.constraint).clone() {
            LinearConstraint::GeZero(f) => (((&vouch_rt::map_len(&f.coeffs) == &vouch_rt::int(0)) && (&f.constant < &vouch_rt::int(0))) && (&wh.weight == &vouch_rt::int(1))),
            LinearConstraint::EqZero(_) => false,
        };
    }
    ok
}

pub fn check_farkas_cert(weighted_hyps: &Vec<WeightedConstraint>, goal: &Option<LinearConstraint>) -> FarkasVerdict {
    let mut comb: AffineForm = AffineForm { coeffs: BTreeMap::<u64, vouch_rt::Int>::new(), constant: vouch_rt::int(0) };
    let mut all_eq: bool = true;
    for wh in ((*weighted_hyps).clone()).into_iter() {
        match (wh.constraint).clone() {
            LinearConstraint::EqZero(form) => {
                comb = add_scaled(&comb, &form, &wh.weight);
            },
            LinearConstraint::GeZero(form_1) => {
                if (&wh.weight < &vouch_rt::int(0)) {
                    return FarkasVerdict::NegativeWeightOnInequality;
                };
                all_eq = false;
                comb = add_scaled(&comb, &form_1, &wh.weight);
            },
        };
    }
    if ((&vouch_rt::map_len(&comb.coeffs) == &vouch_rt::int(0)) && ((&comb.constant < &vouch_rt::int(0)) || (all_eq && (&comb.constant != &vouch_rt::int(0))))) {
        return FarkasVerdict::Valid;
    };
    match (*goal).clone() {
        None => FarkasVerdict::NonLinearGoal,
        Some(gc) => match gc.clone() {
            LinearConstraint::EqZero(g) => {
                if (!(all_eq)) {
                    return FarkasVerdict::InequalityUsedForEqualityGoal;
                };
                let diff: AffineForm = add_scaled(&g, &comb, &((-(&vouch_rt::int(1)))));
                if ((&vouch_rt::map_len(&diff.coeffs) == &vouch_rt::int(0)) && (&diff.constant == &vouch_rt::int(0))) {
                    FarkasVerdict::Valid
                } else {
                    FarkasVerdict::NonZeroResidual
                }
            },
            LinearConstraint::GeZero(g_1) => {
                let diff_1: AffineForm = add_scaled(&g_1, &comb, &((-(&vouch_rt::int(1)))));
                if ((&vouch_rt::map_len(&diff_1.coeffs) == &vouch_rt::int(0)) && (&diff_1.constant >= &vouch_rt::int(0))) {
                    FarkasVerdict::Valid
                } else {
                    FarkasVerdict::NonZeroResidual
                }
            },
        },
    }
}

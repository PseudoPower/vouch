#![forbid(unsafe_code)]

//! Differential oracle test running all `vouch export-rust` generated vectors
//! from `self-verify/specs/delta_map_model.vch` against real `vouch_rt::DeltaMap`.

#[rustfmt::skip]
mod delta_map_vectors;

use std::collections::BTreeMap;

use delta_map_vectors::{DeltaEvalResult, DeltaOp, OracleCaseKind, OracleInput};
use vouch_rt::{DeltaMap, Int, int};

fn replay_pending<'a>(
    base: &'a BTreeMap<u64, Int>,
    pending: &[&DeltaOp],
) -> DeltaMap<'a, u64, Int> {
    let mut delta = DeltaMap::new(base);
    for op in pending {
        match op {
            DeltaOp::Set((k, v)) => delta.set(*k, v.clone()),
            DeltaOp::Remove(k) => delta.remove(k),
            DeltaOp::EqualsBase | DeltaOp::Commit | DeltaOp::Rollback => {
                unreachable!("control operations are handled outside pending queue")
            }
        }
    }
    delta
}

fn verify_delta_view(delta: &DeltaMap<'_, u64, Int>, truth: &BTreeMap<u64, Int>) {
    assert_eq!(delta.to_btree_map(), *truth);
    assert_eq!(delta.len(), int(truth.len() as i64));
    assert_eq!(delta.is_empty(), truth.is_empty());
    assert_eq!(delta.keys(), truth.keys().copied().collect::<Vec<_>>());
    assert_eq!(delta.values(), truth.values().cloned().collect::<Vec<_>>());
    assert_eq!(
        delta.iter_merged(),
        truth
            .iter()
            .map(|(k, v)| (*k, v.clone()))
            .collect::<Vec<_>>()
    );
}

fn run_real_delta_map(input: &OracleInput) -> DeltaEvalResult {
    let mut committed: BTreeMap<u64, Int> = input.base.clone();
    let mut truth_staged: BTreeMap<u64, Int> = input.base.clone();
    let mut pending: Vec<&DeltaOp> = Vec::new();
    let mut equals_base_log: Vec<bool> = Vec::new();

    for op in &input.ops {
        match op {
            DeltaOp::Set((k, v)) => {
                pending.push(op);
                truth_staged.insert(*k, v.clone());
                let delta = replay_pending(&committed, &pending);
                assert!(delta.contains_key(k));
                assert_eq!(delta.get(k), Some(v.clone()));
                verify_delta_view(&delta, &truth_staged);
            }
            DeltaOp::Remove(k) => {
                pending.push(op);
                truth_staged.remove(k);
                let delta = replay_pending(&committed, &pending);
                assert!(!delta.contains_key(k));
                assert_eq!(delta.get(k), None);
                verify_delta_view(&delta, &truth_staged);
            }
            DeltaOp::EqualsBase => {
                let delta = replay_pending(&committed, &pending);
                let eq = delta.equals_base();
                assert_eq!(eq, truth_staged == committed);
                equals_base_log.push(eq);
            }
            DeltaOp::Commit => {
                let delta = replay_pending(&committed, &pending);
                let patch = delta.into_patch();
                patch.apply_to(&mut committed);
                pending.clear();
                assert_eq!(committed, truth_staged);
            }
            DeltaOp::Rollback => {
                let delta = replay_pending(&committed, &pending);
                drop(delta);
                pending.clear();
                truth_staged = committed.clone();
            }
        }
    }

    let delta = replay_pending(&committed, &pending);
    verify_delta_view(&delta, &truth_staged);
    let staged = delta.to_btree_map();

    DeltaEvalResult {
        committed,
        staged,
        equals_base_log,
    }
}

#[test]
fn delta_map_differential_oracle_matches_all_exported_vectors() {
    let cases = delta_map_vectors::cases();
    assert_eq!(cases.len(), delta_map_vectors::CASE_COUNT);
    assert!(
        cases
            .iter()
            .any(|c| c.kind == OracleCaseKind::DecisionExact),
        "expected DecisionExact cases"
    );
    assert!(
        cases
            .iter()
            .any(|c| c.kind == OracleCaseKind::DecisionWhere),
        "expected DecisionWhere cases"
    );
    assert!(
        cases
            .iter()
            .any(|c| c.kind == OracleCaseKind::SampledOracle),
        "expected SampledOracle cases"
    );

    delta_map_vectors::verify_all(run_real_delta_map);
}

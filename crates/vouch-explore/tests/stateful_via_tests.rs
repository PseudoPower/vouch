use std::collections::BTreeMap;
use std::path::PathBuf;

use num_bigint::BigInt;

use vouch_explore::{
    CheckFinding, DiffFinding, DiffOutput, InputDomainSpec, SearchBudget, SirValue,
    check_candidate, diff_candidates, evaluate_candidate_via, evaluate_function,
    evaluate_function_stateful,
};
use vouch_sir::{compile, compile_single};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn make_ledger(entries: &[(u64, i64)]) -> SirValue {
    let mut map = BTreeMap::new();
    for &(k, v) in entries {
        map.insert(SirValue::U64(k), SirValue::Int(BigInt::from(v)));
    }
    SirValue::Map(map)
}

fn load_settlement_sources(extra_fast_src: Option<(&str, String)>) -> Vec<(String, String)> {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let dec1 = root.join("examples/settlement/decisions/DEC-001.vch");
    let dec2 = root.join("examples/settlement/decisions/DEC-002.vch");
    let dec3 = root.join("examples/settlement/decisions/DEC-003.vch");

    let mut sources = vec![
        ("v1.vch".to_string(), std::fs::read_to_string(v1).unwrap()),
        (
            "DEC-001.vch".to_string(),
            std::fs::read_to_string(dec1).unwrap(),
        ),
        (
            "DEC-002.vch".to_string(),
            std::fs::read_to_string(dec2).unwrap(),
        ),
        (
            "DEC-003.vch".to_string(),
            std::fs::read_to_string(dec3).unwrap(),
        ),
    ];
    if let Some((name, src)) = extra_fast_src {
        sources.push((name.to_string(), src));
    } else {
        let fast = root.join("examples/settlement/fast.vch");
        sources.push((
            "fast.vch".to_string(),
            std::fs::read_to_string(fast).unwrap(),
        ));
    }
    sources
}

#[test]
fn test_stateful_eval_inout_containers_for_map_and_nested_calls() {
    let src = r#"
        pub type Ledger = Map<u64, Int>

        pub total fn bump_and_record(inout ledger: Ledger, inout log: List<u64>, key: u64, delta: Int) -> Int {
            match ledger.get(key) {
                Some(cur) => {
                    ledger.set(key, cur + delta);
                    log.push(key);
                    cur + delta
                }
                None => {
                    ledger.set(key, delta);
                    log.push(key);
                    delta
                }
            }
        }

        pub total fn mutate_all(inout ledger: Ledger, inout log: List<u64>, drop_key: u64) -> List<Int> {
            // Nested inout call inside a binary expression: side effect must be visible immediately to RHS!
            let first_val = bump_and_record(inout ledger, inout log, 2u64, 5);
            let after_expr = match ledger.get(2u64) {
                Some(v) => v,
                None => -1,
            };

            // Remove existing key and absent key (absent remove must be a total no-op).
            ledger.remove(drop_key);
            ledger.remove(999u64);

            // Push into a local mutable list while iterating Map in canonical ascending key order.
            let mut vals: List<Int> = [];
            for (k, v) in ledger {
                log.push(k);
                vals.push(v);
            }
            vals.push(first_val);
            vals.push(after_expr);
            vals
        }

        pub total fn early_return_with_inout(inout ledger: Ledger, key: u64) -> bool {
            ledger.set(key, 42);
            if key == 1u64 {
                return false;
            }
            ledger.set(key, 99);
            true
        }
    "#;

    let (_sm, res) = compile_single("stateful_ops.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

    // 1. Test `mutate_all`: Map::set, Map::remove (present + absent), List::push, for (k, v) in map, nested inout call
    let mutate_fn = module.find_function("mutate_all").unwrap();
    let init_ledger = make_ledger(&[(3, 30), (1, 10), (2, 20)]);
    let init_log = SirValue::List(vec![]);
    let drop_key = SirValue::U64(1);

    let state_res = evaluate_function_stateful(
        &module,
        mutate_fn.id,
        &[init_ledger.clone(), init_log.clone(), drop_key.clone()],
        10_000,
    )
    .unwrap();

    // After bump(2, +5) and remove(1), ledger has {2: 25, 3: 30} in ascending key order.
    let expected_ledger = make_ledger(&[(2, 25), (3, 30)]);
    let expected_log = SirValue::List(vec![SirValue::U64(2), SirValue::U64(2), SirValue::U64(3)]);
    let expected_ret = SirValue::List(vec![
        SirValue::Int(BigInt::from(25)),
        SirValue::Int(BigInt::from(30)),
        SirValue::Int(BigInt::from(25)),
        SirValue::Int(BigInt::from(25)),
    ]);

    assert_eq!(state_res.return_value, expected_ret);
    assert_eq!(state_res.inout_after.get("ledger"), Some(&expected_ledger));
    assert_eq!(state_res.inout_after.get("log"), Some(&expected_log));
    assert_eq!(
        state_res.inout_after_by_id.get(&mutate_fn.params[0].id),
        Some(&expected_ledger)
    );
    assert_eq!(
        state_res.inout_after_by_id.get(&mutate_fn.params[1].id),
        Some(&expected_log)
    );
    assert!(state_res.steps_used > 0);

    // Backwards-compatible `evaluate_function` returns identical value & step count.
    let (legacy_ret, legacy_steps) = evaluate_function(
        &module,
        mutate_fn.id,
        &[init_ledger, init_log, drop_key],
        10_000,
    )
    .unwrap();
    assert_eq!(legacy_ret, expected_ret);
    assert_eq!(legacy_steps, state_res.steps_used);

    // 2. Test early `return` preserves `inout` mutations performed before returning.
    let early_fn = module.find_function("early_return_with_inout").unwrap();
    let early_res = evaluate_function_stateful(
        &module,
        early_fn.id,
        &[make_ledger(&[(1, 0)]), SirValue::U64(1)],
        10_000,
    )
    .unwrap();
    assert_eq!(early_res.return_value, SirValue::Bool(false));
    assert_eq!(
        early_res.inout_after.get("ledger"),
        Some(&make_ledger(&[(1, 42)]))
    );
}

#[test]
fn test_settle_batch_passes_decs_and_cross_input_laws() {
    let sources = load_settlement_sources(None);
    let (_sm, res) = compile(&sources);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

    let batch_fn = module.find_function("settle_batch").unwrap();
    let report = check_candidate(&module, batch_fn, None, None, &[], SearchBudget::default());

    assert_eq!(
        report.finding,
        CheckFinding::BoundedPassed,
        "settle_batch should pass all DECs and cross-input laws, got: {report:?}"
    );
    assert_eq!(report.decisions_checked, 3);
    assert!(
        report
            .cross_laws_checked
            .contains(&"swap_neighbors".to_string())
    );
    assert!(report.cross_laws_checked.contains(&"split_two".to_string()));
    assert!(report.failure.is_none());

    // Direct `evaluate_candidate_via` spot check on DEC-003 input (rollback must restore ledger).
    let tx_decl = module.find_struct("Transfer").unwrap();
    let make_tx = |from: u64, to: u64, amt: i64| SirValue::Struct {
        id: tx_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amt))),
        ],
    };
    let dec3_ledger = make_ledger(&[(1, 1), (2, 0)]);
    let dec3_txs = SirValue::List(vec![make_tx(1, 2, 1), make_tx(1, 1, 1)]);
    let via_out =
        evaluate_candidate_via(&module, batch_fn, &[dec3_ledger.clone(), dec3_txs], 20_000)
            .unwrap();
    assert!(via_out.adapter_ok);
    assert_eq!(via_out.failed_condition, None);
    assert_eq!(via_out.inout_after.get("ledger"), Some(&dec3_ledger));
    assert_eq!(via_out.raw_return.to_string(), "Rejected");
    assert_eq!(via_out.projected.unwrap().to_string(), "Reject");
}

#[test]
fn test_t12_no_rollback_fails_dec_003_under_all_three_r5_guard_styles() {
    let root = repo_root();
    let base_fast = std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();

    let guard_styles: [(&str, &str); 3] = [
        (
            "full_guard",
            "Status::Rejected if ledger == old(ledger) => Reject,",
        ),
        (
            "weak_guard_nonnegative",
            "Status::Rejected if nonnegative(ledger) => Reject,",
        ),
        ("no_guard", "Status::Rejected => Reject,"),
    ];

    let expected_dirty_ledger = make_ledger(&[(1, 0), (2, 1)]);

    for (label, rejected_arm) in guard_styles {
        // Replace the `Status::Rejected => Reject,` arm inside `settle_batch_no_rollback`.
        let split_idx = base_fast
            .find("fn settle_batch_no_rollback")
            .expect("find settle_batch_no_rollback");
        let (head, tail) = base_fast.split_at(split_idx);
        let variant_fast = format!(
            "{head}{}",
            tail.replacen("Status::Rejected => Reject,", rejected_arm, 1)
        );

        let sources = load_settlement_sources(Some(("fast_variant.vch", variant_fast)));
        let (_sm, res) = compile(&sources);
        let module = res.unwrap_or_else(|d| panic!("compile failed for {label}: {d:?}"));

        let bad_fn = module.find_function("settle_batch_no_rollback").unwrap();
        let report = check_candidate(&module, bad_fn, None, None, &[], SearchBudget::default());

        assert_eq!(
            report.finding,
            CheckFinding::Falsified,
            "[{label}] must falsify settle_batch_no_rollback on DEC_003"
        );
        assert_eq!(
            report.decisions_checked, 3,
            "[{label}] DEC_001 and DEC_002 pass, DEC_003 fails"
        );
        let fail = report.failure.expect("expected FailureDetail");
        assert_eq!(fail.kind, "AdapterOkViolated", "[{label}]");
        assert_eq!(fail.adapter_ok, Some(false), "[{label}]");
        assert_eq!(fail.actual_output, None, "[{label}]");
        assert_eq!(fail.projected_output, None, "[{label}]");
        assert_eq!(
            fail.raw_return.as_ref().map(ToString::to_string).as_deref(),
            Some("Rejected"),
            "[{label}]"
        );
        assert_eq!(
            fail.inout_after.as_ref().and_then(|m| m.get("ledger")),
            Some(&expected_dirty_ledger),
            "[{label}] dirty ledger must be {{1: 0, 2: 1}}"
        );
        assert!(
            fail.condition.contains("auto frame preserve")
                && fail.condition.contains("ledger == old(ledger)"),
            "[{label}] unexpected failure condition: {}",
            fail.condition
        );
    }
}

#[test]
fn test_cross_input_law_propagates_adapter_ok_violated_without_decisions() {
    // Load only `v1.vch` + `fast.vch` (NO DEC files!) so `check_candidate` exercises cross-input laws.
    let root = repo_root();
    let sources = vec![
        (
            "v1.vch".to_string(),
            std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap(),
        ),
        (
            "fast.vch".to_string(),
            std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap(),
        ),
    ];
    let (_sm, res) = compile(&sources);
    let module = res.unwrap();
    let bad_fn = module.find_function("settle_batch_no_rollback").unwrap();

    let report = check_candidate(&module, bad_fn, None, None, &[], SearchBudget::default());
    assert_eq!(report.finding, CheckFinding::Falsified);
    assert_eq!(report.decisions_checked, 0);
    let fail = report.failure.expect("expected failure");
    assert_eq!(fail.kind, "AdapterOkViolated");
    assert_eq!(fail.adapter_ok, Some(false));
    assert_eq!(fail.projected_output, None);
    assert!(fail.inout_after.is_some());
    assert!(fail.raw_return.is_some());
}

#[test]
fn test_via_explicit_guard_failure_reordered_params_and_adapter_ok_true_mismatch() {
    let src = r#"
        pub type Ledger = Map<u64, Int>
        pub enum Status { Ok, Err }
        pub enum Res { Val(Ledger), Fail }

        contract update(before: Ledger, delta: Int) -> Res
            ensures |r| match r {
                Val(after) => after.len() == before.len(),
                Fail => true,
            }

        decision DEC_OK for update@v1 {
            input: (Ledger { 1: 5 }, 3),
            expect: Val(Ledger { 1: 8 }),
            rationale: "add 3 to account 1",
        }

        // Reordered parameters `(delta, inout ledger)` with valid rollback.
        pub total fn update_swapped(delta: Int, inout ledger: Ledger) -> Status
            implements update(old(ledger), delta) via |st| {
                Status::Ok => Val(ledger),
                Status::Err => Fail,
            }
        {
            if delta < 0 {
                return Status::Err;
            }
            match ledger.get(1u64) {
                Some(cur) => {
                    ledger.set(1u64, cur + delta);
                    Status::Ok
                }
                None => Status::Err,
            }
        }

        // Fails explicit `via` guard (`delta < 10`) even though `ledger` is carried.
        pub total fn update_guard_fail(inout ledger: Ledger, delta: Int) -> Status
            implements update(old(ledger), delta) via |st| {
                Status::Ok if delta < 10 => Val(ledger),
                Status::Err => Fail,
            }
        {
            match ledger.get(1u64) {
                Some(cur) => {
                    ledger.set(1u64, cur + delta);
                    Status::Ok
                }
                None => Status::Err,
            }
        }

        // Passes AdapterOk (`adapter_ok == true`) but computes wrong balance (triggers DecisionMismatch).
        pub total fn update_wrong_math(inout ledger: Ledger, delta: Int) -> Status
            implements update(old(ledger), delta) via |st| {
                Status::Ok => Val(ledger),
                Status::Err => Fail,
            }
        {
            match ledger.get(1u64) {
                Some(cur) => {
                    ledger.set(1u64, cur + delta + 1);
                    Status::Ok
                }
                None => Status::Err,
            }
        }
    "#;

    let (_sm, res) = compile_single("via_edges.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

    // 1. Reordered parameters pass both DEC and candidate-order `input_domain`.
    let swapped_fn = module.find_function("update_swapped").unwrap();
    let cand_order_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["delta".to_string(), "ledger".to_string()],
        points: vec![
            vec![SirValue::Int(BigInt::from(2)), make_ledger(&[(1, 10)])],
            vec![SirValue::Int(BigInt::from(-1)), make_ledger(&[(1, 10)])],
        ],
        display: "swapped candidate order".to_string(),
    };
    let rep_swapped = check_candidate(
        &module,
        swapped_fn,
        Some(&cand_order_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(rep_swapped.finding, CheckFinding::BoundedPassed);
    assert_eq!(rep_swapped.decisions_checked, 1);
    assert_eq!(rep_swapped.valid_calls, 2);

    // 1b. Reordered parameters also accept `input_domain` already keyed in contract param order (`before`, `delta`).
    let contract_order_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["before".to_string(), "delta".to_string()],
        points: vec![vec![
            make_ledger(&[(1, 10)]),
            SirValue::Int(BigInt::from(4)),
        ]],
        display: "contract order".to_string(),
    };
    let rep_swapped_contract_dom = check_candidate(
        &module,
        swapped_fn,
        Some(&contract_order_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(
        rep_swapped_contract_dom.finding,
        CheckFinding::BoundedPassed
    );
    assert_eq!(rep_swapped_contract_dom.valid_calls, 1);

    // 2. Explicit `via` guard violation on `delta = 20`.
    let guard_fn = module.find_function("update_guard_fail").unwrap();
    let guard_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["ledger".to_string(), "delta".to_string()],
        points: vec![vec![
            make_ledger(&[(1, 5)]),
            SirValue::Int(BigInt::from(20)),
        ]],
        display: "delta=20".to_string(),
    };
    let rep_guard = check_candidate(
        &module,
        guard_fn,
        Some(&guard_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(rep_guard.finding, CheckFinding::Falsified);
    let gfail = rep_guard.failure.unwrap();
    assert_eq!(gfail.kind, "AdapterOkViolated");
    assert_eq!(gfail.condition, "via guard violated");
    assert_eq!(gfail.adapter_ok, Some(false));
    assert_eq!(gfail.projected_output, None);
    assert_eq!(
        gfail.inout_after.as_ref().and_then(|m| m.get("ledger")),
        Some(&make_ledger(&[(1, 25)]))
    );

    // 3. `adapter_ok == true` but `DecisionMismatch` populates all stateful fields.
    let math_fn = module.find_function("update_wrong_math").unwrap();
    let rep_math = check_candidate(&module, math_fn, None, None, &[], SearchBudget::default());
    assert_eq!(rep_math.finding, CheckFinding::Falsified);
    let mfail = rep_math.failure.unwrap();
    assert_eq!(mfail.kind, "DecisionMismatch");
    assert_eq!(mfail.adapter_ok, Some(true));
    assert_eq!(
        mfail
            .raw_return
            .as_ref()
            .map(ToString::to_string)
            .as_deref(),
        Some("Ok")
    );
    assert_eq!(
        mfail.inout_after.as_ref().and_then(|m| m.get("ledger")),
        Some(&make_ledger(&[(1, 9)]))
    );
    assert_eq!(mfail.projected_output, mfail.actual_output);
}

#[test]
fn test_t14_cross_signature_diff_candidates() {
    let root = repo_root();
    let v1_src = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let fast_src = std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();
    let dec1 =
        std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-001.vch")).unwrap();
    let dec2 =
        std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-002.vch")).unwrap();
    let dec3 =
        std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-003.vch")).unwrap();

    // Compile `old_mod` with `v1.vch` + DECs (pure `settle_model`), and `new_mod` with `fast.vch` + `v1.vch`
    // in REVERSED declaration order so `Outcome` has a different `EnumId` across modules!
    let (_sm_old, old_res) = compile(&[
        ("v1.vch".to_string(), v1_src.clone()),
        ("DEC-001.vch".to_string(), dec1),
        ("DEC-002.vch".to_string(), dec2),
        ("DEC-003.vch".to_string(), dec3),
    ]);
    let old_mod = old_res.unwrap();

    let (_sm_new, new_res) = compile(&[
        ("fast.vch".to_string(), fast_src),
        ("v1.vch".to_string(), v1_src),
    ]);
    let new_mod = new_res.unwrap();

    let model_fn = old_mod.find_function("settle_model").unwrap();
    let batch_fn = new_mod.find_function("settle_batch").unwrap();
    let bad_fn = new_mod.find_function("settle_batch_no_rollback").unwrap();

    // 1. `settle_model` vs `settle_batch` -> `NoDifferenceInDomain` across all 3 DECs!
    let diff_ok = diff_candidates(
        &old_mod,
        model_fn,
        &new_mod,
        batch_fn,
        None,
        &old_mod.decisions,
        SearchBudget::default(),
    );
    assert_eq!(diff_ok.finding, DiffFinding::NoDifferenceInDomain);
    assert_eq!(diff_ok.inputs_compared, 3);
    assert!(diff_ok.first_diff.is_none());
    assert!(diff_ok.flipped_decisions.is_empty());

    // 2. `settle_model` vs `settle_batch_no_rollback` -> `DifferenceFound` on `DEC_003` with `AdapterOkViolated`!
    let diff_bad = diff_candidates(
        &old_mod,
        model_fn,
        &new_mod,
        bad_fn,
        None,
        &old_mod.decisions,
        SearchBudget::default(),
    );
    assert_eq!(diff_bad.finding, DiffFinding::DifferenceFound);
    assert_eq!(diff_bad.inputs_compared, 3);
    assert_eq!(diff_bad.flipped_decisions, vec!["DEC_003".to_string()]);
    let witness = diff_bad.first_diff.expect("expected DiffWitness");
    assert_eq!(witness.old_output.to_string(), "Reject");
    let new_rendered = witness.new_output.to_string();
    assert!(
        new_rendered.contains("AdapterOkViolated"),
        "expected AdapterOkViolated in diff output, got: {new_rendered}"
    );
    match witness.new_output {
        DiffOutput::AdapterOkViolated {
            ref condition,
            ref raw_return,
            ref inout_after,
        } => {
            assert!(condition.contains("ledger == old(ledger)"));
            assert_eq!(raw_return.to_string(), "Rejected");
            assert_eq!(
                inout_after.get("ledger"),
                Some(&make_ledger(&[(1, 0), (2, 1)]))
            );
        }
        other => panic!("expected DiffOutput::AdapterOkViolated, got: {other:?}"),
    }

    // 3. Cross-signature `diff_candidates` over an explicit `input_domain` (no decisions).
    let tx_decl = old_mod.find_struct("Transfer").unwrap();
    let make_tx = |from: u64, to: u64, amount: i64| SirValue::Struct {
        id: tx_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amount))),
        ],
    };
    let dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["before".to_string(), "txs".to_string()],
        points: vec![vec![
            make_ledger(&[(1, 1), (2, 0)]),
            SirValue::List(vec![make_tx(1, 2, 1), make_tx(1, 1, 1)]),
        ]],
        display: "dec3 input".to_string(),
    };
    let diff_dom_ok = diff_candidates(
        &old_mod,
        model_fn,
        &new_mod,
        batch_fn,
        Some(&dom),
        &[],
        SearchBudget::default(),
    );
    assert_eq!(diff_dom_ok.finding, DiffFinding::NoDifferenceInDomain);
    assert_eq!(diff_dom_ok.inputs_compared, 1);

    let diff_dom_bad = diff_candidates(
        &old_mod,
        model_fn,
        &new_mod,
        bad_fn,
        Some(&dom),
        &[],
        SearchBudget::default(),
    );
    assert_eq!(diff_dom_bad.finding, DiffFinding::DifferenceFound);
    assert_eq!(diff_dom_bad.inputs_compared, 1);
    assert!(
        diff_dom_bad
            .first_diff
            .unwrap()
            .new_output
            .to_string()
            .contains("AdapterOkViolated")
    );
}

#[test]
fn test_t17_extended_97632_stateful_settlement_regression() {
    let root = repo_root();
    let v1_src = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let fast_src = std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();

    // Also add a weak-guard variant `settle_batch_no_rollback_weak` (`if nonnegative(ledger)`).
    let split_idx = fast_src
        .find("pub total fn settle_batch_no_rollback")
        .unwrap();
    let weak_fn_src = fast_src[split_idx..]
        .replacen(
            "fn settle_batch_no_rollback",
            "fn settle_batch_no_rollback_weak",
            1,
        )
        .replacen(
            "Status::Rejected => Reject,",
            "Status::Rejected if nonnegative(ledger) => Reject,",
            1,
        );
    let combined_fast = format!("{fast_src}\n\n{weak_fn_src}");

    let (_sm, res) = compile(&[
        ("v1.vch".to_string(), v1_src),
        ("fast.vch".to_string(), combined_fast),
    ]);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

    let model_fn = module.find_function("settle_model").unwrap();
    let batch_fn = module.find_function("settle_batch").unwrap();
    let no_rb_fn = module.find_function("settle_batch_no_rollback").unwrap();
    let no_rb_weak_fn = module
        .find_function("settle_batch_no_rollback_weak")
        .unwrap();
    let tx_decl = module.find_struct("Transfer").unwrap();

    let make_tx = |from: u64, to: u64, amount: i64| SirValue::Struct {
        id: tx_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amount))),
        ],
    };

    // Build the exact 15 transfers and 3,616 batches from R4/R5/T17.
    let mut txs_pool = Vec::with_capacity(15);
    for a in 0..3u64 {
        for b in 0..3u64 {
            if a != b {
                for amt in [1i64, 2i64] {
                    txs_pool.push(make_tx(a, b, amt));
                }
            }
        }
    }
    txs_pool.push(make_tx(0, 1, 0));
    txs_pool.push(make_tx(0, 0, 1));
    txs_pool.push(make_tx(0, 3, 1));

    let mut all_batches: Vec<SirValue> = vec![SirValue::List(vec![])];
    let mut cur_lvl: Vec<Vec<SirValue>> = vec![vec![]];
    for _k in 1..=3 {
        let mut next_lvl = Vec::with_capacity(cur_lvl.len() * 15);
        for prefix in &cur_lvl {
            for t in &txs_pool {
                let mut b = prefix.clone();
                b.push(t.clone());
                next_lvl.push(b);
            }
        }
        for b in &next_lvl {
            all_batches.push(SirValue::List(b.clone()));
        }
        cur_lvl = next_lvl;
    }
    assert_eq!(all_batches.len(), 3_616);

    let zero = BigInt::from(0);
    let mut total_inputs = 0usize;
    let mut commits = 0usize;
    let mut batch_violations = 0usize;
    let mut no_rb_dirty = 0usize;
    let mut no_rb_nonneg_dirty = 0usize;
    let mut weak_guard_dirty = 0usize;

    for b0 in 0..=2i64 {
        for b1 in 0..=2i64 {
            for b2 in 0..=2i64 {
                let before = make_ledger(&[(0, b0), (1, b1), (2, b2)]);
                for batch in &all_batches {
                    total_inputs += 1;
                    let args = [before.clone(), batch.clone()];

                    let (model_out, _) =
                        evaluate_function(&module, model_fn.id, &args, 10_000).unwrap();
                    let batch_out =
                        evaluate_candidate_via(&module, batch_fn, &args, 10_000).unwrap();

                    if !batch_out.adapter_ok || batch_out.projected.as_ref() != Some(&model_out) {
                        batch_violations += 1;
                    }
                    if let SirValue::Enum { variant_name, .. } = &model_out
                        && variant_name == "Commit"
                    {
                        commits += 1;
                    }

                    let no_rb_out =
                        evaluate_candidate_via(&module, no_rb_fn, &args, 10_000).unwrap();
                    if !no_rb_out.adapter_ok {
                        no_rb_dirty += 1;
                        if let Some(SirValue::Map(entries)) = no_rb_out.inout_after.get("ledger")
                            && entries
                                .values()
                                .all(|v| matches!(v, SirValue::Int(n) if n >= &zero))
                        {
                            no_rb_nonneg_dirty += 1;
                        }
                    }

                    let weak_out =
                        evaluate_candidate_via(&module, no_rb_weak_fn, &args, 10_000).unwrap();
                    if !weak_out.adapter_ok {
                        weak_guard_dirty += 1;
                    }
                }
            }
        }
    }

    assert_eq!(total_inputs, 97_632);
    assert_eq!(commits, 14_265);
    assert_eq!(batch_violations, 0);
    assert_eq!(no_rb_dirty, 62_874);
    assert_eq!(no_rb_nonneg_dirty, 10_962);
    assert_eq!(weak_guard_dirty, 62_874);
}

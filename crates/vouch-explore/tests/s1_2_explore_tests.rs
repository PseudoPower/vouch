use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use num_bigint::BigInt;

use vouch_explore::{
    CheckFinding, ContractDiffFinding, CorpusCase, CrossProbeFinding, InputDomainSpec,
    MinimalityStatus, OutputDomainSpec, ScalarDomain, SearchBudget, ShrinkBudget, SirValue,
    TypedCorpusValue, check_candidate_with_corpus, diff_contracts, falsify_candidate, load_corpus,
    probe_contract_cross_laws, save_corpus, shrink_counterexample,
};
use vouch_sir::{SirModule, compile, compile_single};
use vouch_smt::{SolverBackend, SolverBudget, check_balanced_parens};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_test_path(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir()
        .join(format!(
            "vouch_explore_test_{}_{}",
            std::process::id(),
            nanos
        ))
        .join(tag)
}

fn make_ledger(entries: &[(u64, i64)]) -> SirValue {
    let mut map = BTreeMap::new();
    for &(k, v) in entries {
        map.insert(SirValue::U64(k), SirValue::Int(BigInt::from(v)));
    }
    SirValue::Map(map)
}

fn make_transfer(module: &SirModule, from: u64, to: u64, amount: i64) -> SirValue {
    let tx_decl = module.find_struct("Transfer").unwrap();
    SirValue::Struct {
        id: tx_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amount))),
        ],
    }
}

fn make_outcome_reject(module: &SirModule) -> SirValue {
    let edecl = module.find_enum("Outcome").unwrap();
    let idx = edecl
        .variants
        .iter()
        .position(|(n, _)| n == "Reject")
        .unwrap();
    SirValue::Enum {
        id: edecl.id,
        enum_name: "Outcome".to_string(),
        variant_idx: idx,
        variant_name: "Reject".to_string(),
        payload: None,
    }
}

fn make_outcome_commit(module: &SirModule, ledger: SirValue) -> SirValue {
    let edecl = module.find_enum("Outcome").unwrap();
    let idx = edecl
        .variants
        .iter()
        .position(|(n, _)| n == "Commit")
        .unwrap();
    SirValue::Enum {
        id: edecl.id,
        enum_name: "Outcome".to_string(),
        variant_idx: idx,
        variant_name: "Commit".to_string(),
        payload: Some(Box::new(ledger)),
    }
}

fn load_settlement_v1_fast() -> SirModule {
    let root = repo_root();
    let v1 = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let fast = std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();
    let (_sm, res) = compile(&[("v1.vch".to_string(), v1), ("fast.vch".to_string(), fast)]);
    res.unwrap_or_else(|d| panic!("compile failed: {d:?}"))
}

// ============================================================================
// T18: Deterministic Ordered Counterexample Shrinking & Lossless Corpus Replay
// ============================================================================

#[test]
fn test_t18_settlement_no_rollback_shrink_and_corpus_roundtrip_replay() {
    let module = load_settlement_v1_fast();
    let bad_fn = module.find_function("settle_batch_no_rollback").unwrap();
    let good_fn = module.find_function("settle_batch").unwrap();

    // Large dirty-ledger input: 4 accounts with huge balances + 3-tx batch.
    let large_before = make_ledger(&[(1, 100), (2, 50), (3, 20), (4, 10)]);
    let large_txs = SirValue::List(vec![
        make_transfer(&module, 1, 2, 30),
        make_transfer(&module, 2, 3, 15),
        make_transfer(&module, 1, 1, 5),
    ]);

    let domain = InputDomainSpec::ExplicitPoints {
        param_names: vec!["ledger".to_string(), "txs".to_string()],
        points: vec![vec![large_before.clone(), large_txs.clone()]],
        display: "large dirty-ledger input".to_string(),
    };

    let falsify = falsify_candidate(
        &module,
        bad_fn,
        Some(&domain),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );

    assert_eq!(falsify.command, "falsify");
    assert_eq!(falsify.finding, CheckFinding::Falsified);
    assert_eq!(falsify.exit_code(), 1);

    let orig_fail = falsify.check.failure.as_ref().expect("expected failure");
    assert_eq!(orig_fail.kind, "AdapterOkViolated");

    let shrink = falsify.shrink.as_ref().expect("expected shrink report");
    assert!(shrink.shrink_steps > 0, "must perform shrink steps");
    assert!(shrink.candidates_tested >= shrink.shrink_steps);
    assert_eq!(shrink.minimality, MinimalityStatus::LocalMinimum);
    assert_eq!(shrink.final_failure.kind, orig_fail.kind);
    assert_eq!(shrink.final_failure.condition, orig_fail.condition);
    assert_eq!(shrink.final_failure.adapter_ok, Some(false));

    // Verify the shrunk ledger is minimal (2 accounts, non-negative balances = 0) and txs shrunk to 1 small tx.
    let SirValue::Map(shrunk_ledger) = shrink.shrunk_input.get("before").unwrap() else {
        panic!("expected shrunk ledger map");
    };
    assert_eq!(
        shrunk_ledger.len(),
        2,
        "4 accounts should shrink to 2 accounts, got: {shrunk_ledger:?}"
    );
    for bal in shrunk_ledger.values() {
        let SirValue::Int(n) = bal else {
            panic!("expected Int balance");
        };
        assert!(
            n >= &BigInt::from(0),
            "requires nonnegative(before) violated: {n}"
        );
        assert!(
            n <= &BigInt::from(1),
            "expected minimal balance <= 1, got {n}"
        );
    }

    let SirValue::List(shrunk_txs) = shrink.shrunk_input.get("txs").unwrap() else {
        panic!("expected shrunk txs list");
    };
    assert_eq!(
        shrunk_txs.len(),
        1,
        "3-tx batch should shrink to 1-tx overdraft dirty-ledger batch, got: {shrunk_txs:?}"
    );
    if let SirValue::Struct { fields, .. } = &shrunk_txs[0] {
        let amount = &fields.iter().find(|(n, _)| n == "amount").unwrap().1;
        assert_eq!(amount, &SirValue::Int(BigInt::from(1)));
    } else {
        panic!("expected Transfer struct");
    }

    // Determinism check: second run must serialize byte-identically.
    let falsify_2 = falsify_candidate(
        &module,
        bad_fn,
        Some(&domain),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(
        serde_json::to_string(&falsify).unwrap(),
        serde_json::to_string(&falsify_2).unwrap(),
        "falsify_candidate must be 100% deterministic"
    );

    // Save to temp `.vcases.json`, reload via `load_corpus`, and replay via `check_candidate_with_corpus`.
    let corpus_path = temp_test_path("nested/dir/settlement.vcases.json");
    let case = CorpusCase::from_shrink_report(
        &falsify.target,
        falsify.contract.clone(),
        falsify.contract_digest.clone(),
        shrink,
    );
    save_corpus(&corpus_path, std::slice::from_ref(&case)).expect("save_corpus failed");
    let reloaded = load_corpus(&corpus_path, &module).expect("load_corpus failed");
    assert_eq!(reloaded, vec![case]);

    // Clean up temp file & parent dir.
    let _ = std::fs::remove_dir_all(
        corpus_path
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .parent()
            .unwrap(),
    );

    // Immediate hit on first corpus case BEFORE any domain/decision/cross-law checks!
    let replay_bad = check_candidate_with_corpus(
        &module,
        bad_fn,
        None,
        None,
        &[],
        &reloaded,
        SearchBudget::default(),
    );
    assert_eq!(replay_bad.finding, CheckFinding::Falsified);
    assert_eq!(replay_bad.corpus_replayed, 1);
    assert_eq!(replay_bad.inputs_tried, 0);
    assert_eq!(replay_bad.decisions_checked, 0);
    let replay_fail = replay_bad.failure.expect("expected replay failure");
    assert_eq!(replay_fail.kind, "AdapterOkViolated");
    assert_eq!(replay_fail.condition, orig_fail.condition);
    assert_eq!(replay_fail.input, shrink.shrunk_input);

    // Replaying the same regression corpus against the fixed `settle_batch` passes!
    let replay_good = check_candidate_with_corpus(
        &module,
        good_fn,
        None,
        None,
        &[],
        &reloaded,
        SearchBudget::default(),
    );
    assert_eq!(replay_good.finding, CheckFinding::BoundedPassed);
    assert_eq!(replay_good.corpus_replayed, 1);
}

#[test]
fn test_t18_scalar_exhaustive_minimality_budget_exhausted_and_cross_law_shrink() {
    // 1. Single-parameter scalar `Int` achieves `ExhaustiveMinimalInOrder`.
    let scalar_src = r#"
        contract abs(x: Int) -> Int
            ensures |y| y >= 0
            ensures |y| y == x || y == -x

        pub total fn abs_bad(x: Int) -> Int implements abs { x }
    "#;
    let (_sm, res) = compile_single("abs_shrink.vch", scalar_src);
    let scalar_mod = res.unwrap();
    let abs_bad = scalar_mod.find_function("abs_bad").unwrap();
    let dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["x".to_string()],
        points: vec![vec![SirValue::Int(BigInt::from(-100))]],
        display: "x=-100".to_string(),
    };
    let rep = falsify_candidate(
        &scalar_mod,
        abs_bad,
        Some(&dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(rep.finding, CheckFinding::Falsified);
    let sh = rep.shrink.unwrap();
    assert_eq!(
        sh.shrunk_input.get("x"),
        Some(&SirValue::Int(BigInt::from(-1)))
    );
    assert_eq!(sh.minimality, MinimalityStatus::ExhaustiveMinimalInOrder);
    assert_eq!(sh.final_failure.kind, "EnsuresViolated");

    // 2. Tiny shrink budget triggers `ShrinkBudgetExhausted` and exit code `3`.
    let tight_rep = falsify_candidate(
        &scalar_mod,
        abs_bad,
        Some(&dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget {
            max_steps: 2,
            fuel_per_eval: 20_000,
        },
    );
    assert_eq!(tight_rep.finding, CheckFinding::Falsified);
    assert_eq!(tight_rep.exit_code(), 3);
    assert_eq!(
        tight_rep.shrink.unwrap().minimality,
        MinimalityStatus::ShrinkBudgetExhausted
    );

    // 3. `CrossLawViolated` shrinking on `split_two` preserves `law.requires` & `contract.requires`.
    let root = repo_root();
    let v1_src = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let buggy_split_src = r#"
        // Violates `split_two`: commits 1-tx batches of amount 2, but rejects 2-tx batches!
        pub total fn split_bug(before: Ledger, txs: List<Transfer>) -> Outcome
            implements settle
        {
            if txs.len() >= 2 {
                return Reject;
            }
            settle_model(before, txs)
        }
    "#;
    let (_sm2, res2) = compile(&[
        ("v1.vch".to_string(), v1_src),
        ("buggy_split.vch".to_string(), buggy_split_src.to_string()),
    ]);
    let split_mod = res2.unwrap();
    let split_bug = split_mod.find_function("split_bug").unwrap();

    // Synthesize a large `CrossLawViolated` failure on `split_two(l, a, b)` and shrink it directly!
    let mut big_input = BTreeMap::new();
    big_input.insert(
        "l".to_string(),
        make_ledger(&[(1, 100), (2, 50), (3, 25), (4, 10)]),
    );
    big_input.insert("a".to_string(), SirValue::U64(1));
    big_input.insert("b".to_string(), SirValue::U64(2));

    let split_law = split_mod
        .laws
        .iter()
        .find(|l| l.name == "split_two")
        .unwrap();
    let initial_cross_fail = vouch_explore::FailureDetail {
        kind: "CrossLawViolated",
        condition: "law split_two".to_string(),
        input: big_input,
        actual_output: None,
        expected_output: None,
        raw_return: None,
        inout_after: None,
        adapter_ok: None,
        projected_output: None,
        span: split_law.span,
    };
    let cross_shrink = shrink_counterexample(
        &split_mod,
        split_bug,
        &initial_cross_fail,
        ShrinkBudget::default(),
    );
    assert!(cross_shrink.shrink_steps > 0);
    assert_eq!(cross_shrink.final_failure.kind, "CrossLawViolated");
    assert_eq!(cross_shrink.final_failure.condition, "law split_two");
    let SirValue::Map(shrunk_l) = cross_shrink.shrunk_input.get("l").unwrap() else {
        panic!("expected ledger map");
    };
    assert_eq!(
        shrunk_l,
        &BTreeMap::from([
            (SirValue::U64(1), SirValue::Int(BigInt::from(2))),
            (SirValue::U64(2), SirValue::Int(BigInt::from(0))),
        ]),
        "split_two counterexample should drop unrelated accounts 3 & 4 and shrink balances to {{1: 2, 2: 0}}"
    );
}

#[test]
fn test_t18_typed_corpus_value_lossless_roundtrip_all_variants() {
    let module = load_settlement_v1_fast();
    let huge_int = "1234567890123456789012345678901234567890"
        .parse::<BigInt>()
        .unwrap();
    let tx = make_transfer(&module, u64::MAX, 2, -999);
    let commit = make_outcome_commit(&module, make_ledger(&[(1, 42), (u64::MAX, 0)]));
    let reject = make_outcome_reject(&module);

    let composite = SirValue::Tuple(vec![
        SirValue::Bool(true),
        SirValue::Int(huge_int),
        SirValue::U64(u64::MAX),
        SirValue::Option(Some(Box::new(tx.clone()))),
        SirValue::Option(None),
        SirValue::List(vec![tx, commit, reject]),
    ]);

    let typed = TypedCorpusValue::from_sir_value(&composite);
    let json = serde_json::to_string_pretty(&typed).unwrap();
    let parsed: TypedCorpusValue = serde_json::from_str(&json).unwrap();
    let recovered = parsed.to_sir_value(&module).unwrap();
    assert_eq!(recovered, composite);
}

// ============================================================================
// T19 & T20: Cross-Input Finite Behavior-Table SAT Solver & SMT-LIB2
// ============================================================================

#[test]
fn test_t19_cyclic_three_point_contradiction_exhaustive_vs_truncated() {
    let src = r#"
        contract f(x: Int) -> Int

        law cycle() for f {
            f(0) < f(1) && f(1) < f(2) && f(2) < f(0)
        }
    "#;
    let (_sm, res) = compile_single("cyclic.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let contract = module.find_contract("f").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
        )],
    };

    // 1. Exhaustive output domain (`exhausts_type = true`) -> `GlobalInfeasible` (exit code `1`).
    let out_exhaustive = OutputDomainSpec::Explicit {
        values: vec![
            SirValue::Int(BigInt::from(0)),
            SirValue::Int(BigInt::from(1)),
            SirValue::Int(BigInt::from(2)),
        ],
        exhausts_type: true,
        display: "0..=2 (exhaustive)".to_string(),
    };
    let rep_exh = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_exhaustive,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep_exh.finding, CrossProbeFinding::GlobalInfeasible);
    assert_eq!(rep_exh.finding.exit_code(), 1);
    assert_eq!(rep_exh.valid_inputs, 3);
    assert_eq!(rep_exh.outputs_per_input, 3);
    assert_eq!(rep_exh.grounded_laws, vec!["cycle".to_string()]);
    assert!(rep_exh.partially_grounded_laws.is_empty());
    assert_eq!(rep_exh.grounded_instances, 1);

    // 2. Truncated output domain (`exhausts_type = false`) -> `NoGlobalSolutionInDomain` (exit code `3`).
    let out_truncated = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );
    let rep_trunc = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_truncated,
        &SolverBackend::Cdcl,
        true,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(
        rep_trunc.finding,
        CrossProbeFinding::NoGlobalSolutionInDomain
    );
    assert_eq!(rep_trunc.finding.exit_code(), 3);
    let smt2 = rep_trunc.smt2.as_deref().expect("expected smt2 script");
    assert!(check_balanced_parens(smt2));
    assert!(smt2.contains("(check-sat)"));
}

#[test]
fn test_t19_underconstrained_even_sym_global_ambiguous() {
    let src = r#"
        contract abs_loose(x: Int) -> Int
            ensures |y| y >= 0

        law even_sym(x: Int) for abs_loose {
            abs_loose(-x) == abs_loose(x)
        }
    "#;
    let (_sm, res) = compile_single("even_sym.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let contract = module.find_contract("abs_loose").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-2), BigInt::from(2), "-2..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );

    let rep = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );

    assert_eq!(rep.finding, CrossProbeFinding::GlobalAmbiguous);
    assert_eq!(rep.finding.exit_code(), 1);
    assert_eq!(rep.valid_inputs, 5);
    assert_eq!(rep.grounded_laws, vec!["even_sym".to_string()]);
    assert!(rep.partially_grounded_laws.is_empty());
    assert_eq!(rep.table_a.len(), 5);
    assert_eq!(rep.table_b.len(), 5);
    assert_ne!(rep.table_a, rep.table_b);
    assert!(rep.diff_input.is_some());
    assert_eq!(rep.witnesses.len(), 2);
    assert_ne!(rep.witnesses[0], rep.witnesses[1]);

    // Both tables must obey `even_sym` (`f(-x) == f(x)`).
    for table in [&rep.table_a, &rep.table_b] {
        let lookup = |x: i64| -> &SirValue {
            &table
                .iter()
                .find(|row| row.input.get("x") == Some(&SirValue::Int(BigInt::from(x))))
                .unwrap()
                .output
        };
        assert_eq!(lookup(-2), lookup(2));
        assert_eq!(lookup(-1), lookup(1));
    }
}

#[test]
fn test_t19_settlement_v1_on_small_cross_domain() {
    let root = repo_root();
    let v1_src = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let (_sm, res) = compile_single("v1.vch", v1_src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let contract = module.find_contract("settle").unwrap();

    // Exact 5 inputs from `examples/settlement/small_cross.toml`.
    let before = make_ledger(&[(1, 2), (2, 0)]);
    let tx_1_2_2 = make_transfer(&module, 1, 2, 2);
    let tx_1_2_1 = make_transfer(&module, 1, 2, 1);
    let tx_2_1_1 = make_transfer(&module, 2, 1, 1);

    let in_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["before".to_string(), "txs".to_string()],
        points: vec![
            vec![before.clone(), SirValue::List(vec![])],
            vec![before.clone(), SirValue::List(vec![tx_1_2_2])],
            vec![
                before.clone(),
                SirValue::List(vec![tx_1_2_1.clone(), tx_1_2_1.clone()]),
            ],
            vec![
                before.clone(),
                SirValue::List(vec![tx_1_2_1.clone(), tx_2_1_1.clone()]),
            ],
            vec![before.clone(), SirValue::List(vec![tx_2_1_1, tx_1_2_1])],
        ],
        display: "examples/settlement/small_cross.toml".to_string(),
    };

    // Exact 10 outputs from `small_cross.toml`: Reject + Commit({1: b1, 2: b2}) for b1, b2 in 0..=2.
    let mut out_vals = vec![make_outcome_reject(&module)];
    for b1 in 0..=2i64 {
        for b2 in 0..=2i64 {
            out_vals.push(make_outcome_commit(
                &module,
                make_ledger(&[(1, b1), (2, b2)]),
            ));
        }
    }
    let out_dom = OutputDomainSpec::Explicit {
        values: out_vals,
        exhausts_type: false,
        display: "Reject | Commit(keys=[1,2], 0..=2)".to_string(),
    };

    let rep = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::Cdcl,
        true,
        SearchBudget::default(),
        SolverBudget::default(),
    );

    assert_eq!(rep.finding, CrossProbeFinding::GlobalAmbiguous);
    assert_eq!(rep.finding.exit_code(), 1);
    assert_eq!(rep.valid_inputs, 5);
    assert_eq!(rep.outputs_per_input, 10);
    assert!(
        rep.grounded_laws.contains(&"swap_neighbors".to_string()),
        "swap_neighbors must be grounded, got: {:?}",
        rep.grounded_laws
    );
    assert!(
        rep.grounded_laws.contains(&"split_two".to_string()),
        "split_two must be grounded, got: {:?}",
        rep.grounded_laws
    );
    assert!(rep.grounded_instances >= 2);
    assert_eq!(rep.table_a.len(), 5);
    assert_eq!(rep.table_b.len(), 5);
    assert_ne!(rep.table_a, rep.table_b);

    let expected_empty = make_outcome_commit(&module, before);
    for table in [&rep.table_a, &rep.table_b] {
        // 1. `empty_batch`: idx 0 must be Commit({1: 2, 2: 0}).
        assert_eq!(table[0].output, expected_empty);
        // 2. `split_two`: idx 1 == idx 2.
        assert_eq!(table[1].output, table[2].output);
        // 3. `swap_neighbors`: idx 3 == idx 4.
        assert_eq!(table[3].output, table[4].output);
        // 4. `conservation`: every Commit(after) sums to 2.
        for row in table {
            if let SirValue::Enum {
                variant_name,
                payload: Some(p),
                ..
            } = &row.output
                && variant_name == "Commit"
                && let SirValue::Map(m) = p.as_ref()
            {
                let sum: BigInt = m
                    .values()
                    .map(|v| match v {
                        SirValue::Int(n) => n.clone(),
                        _ => panic!("expected Int"),
                    })
                    .sum();
                assert_eq!(sum, BigInt::from(2));
            }
        }
    }

    // Check SMT-LIB2 emission is balanced and valid.
    let smt2 = rep.smt2.as_deref().expect("expected smt2 script");
    assert!(check_balanced_parens(smt2));
    assert!(smt2.contains("(declare-const t_0 Int)"));
    assert!(smt2.contains("(assert (= t_1 t_2))"));
    assert!(smt2.contains("(assert (= t_3 t_4))"));
}

#[test]
fn test_t19_uniquely_pinned_cross_input_bounded_global_unique_with_partial_disclosure() {
    let src = r#"
        contract f(x: Int) -> Int

        law base() for f {
            f(0) == 1
        }

        law step(x: Int) for f {
            f(x + 1) == f(x)
        }
    "#;
    let (_sm, res) = compile_single("pinned.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let contract = module.find_contract("f").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );

    let rep = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );

    assert_eq!(rep.finding, CrossProbeFinding::BoundedGlobalUnique);
    assert_eq!(rep.finding.exit_code(), 0);
    assert_eq!(rep.grounded_laws, vec!["step".to_string()]);
    assert_eq!(
        rep.partially_grounded_laws,
        vec!["step".to_string()],
        "must honestly report out-of-domain step(x) instances (e.g., x=2 -> f(3))"
    );
    assert_eq!(rep.table_a.len(), 3);
    assert!(rep.table_b.is_empty());
    for row in &rep.table_a {
        assert_eq!(row.output, SirValue::Int(BigInt::from(1)));
    }
}

#[test]
fn test_t20_smt2_budget_exhausted_and_backend_unavailable() {
    let src = r#"
        contract f(x: Int) -> Int

        law cycle() for f {
            f(0) < f(1) && f(1) < f(2) && f(2) < f(0)
        }
    "#;
    let (_sm, res) = compile_single("budget.vch", src);
    let module = res.unwrap();
    let contract = module.find_contract("f").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );

    // 1. Tiny SolverBudget triggers `BudgetExhausted` (exit code 3), never misreporting UNSAT!
    let rep_budget = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::Cdcl,
        true,
        SearchBudget::default(),
        SolverBudget {
            max_conflicts: 0,
            max_decisions: 1,
        },
    );
    assert_eq!(rep_budget.finding, CrossProbeFinding::BudgetExhausted);
    assert_eq!(rep_budget.finding.exit_code(), 3);
    assert!(
        rep_budget
            .smt2
            .as_deref()
            .is_some_and(check_balanced_parens)
    );

    // 2. Missing external SMT-LIB2 binary cleanly yields `BackendUnavailable` (exit code 3).
    let rep_unavail = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::SmtLib {
            cmd: Some("definitely-missing-smt-solver-bin-99999".to_string()),
        },
        true,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep_unavail.finding, CrossProbeFinding::BackendUnavailable);
    assert_eq!(rep_unavail.finding.exit_code(), 3);
    assert!(rep_unavail.backend_message.is_some());
    assert!(
        rep_unavail
            .smt2
            .as_deref()
            .is_some_and(check_balanced_parens)
    );
}

// ============================================================================
// T21: Contract-to-Contract Semantic Diff & Refinement Checking
// ============================================================================

#[test]
fn test_t21_abs_loose_vs_strict_refinement_in_domain() {
    let root = repo_root();
    let loose_src = std::fs::read_to_string(root.join("examples/abs/loose.vch")).unwrap();
    let strict_src = std::fs::read_to_string(root.join("examples/abs/strict.vch")).unwrap();

    let (_sm1, r1) = compile_single("loose.vch", loose_src);
    let old_mod = r1.unwrap();
    let old_c = old_mod.find_contract("abs").unwrap();

    let (_sm2, r2) = compile_single("strict.vch", strict_src);
    let new_mod = r2.unwrap();
    let new_c = new_mod.find_contract("abs").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-2), BigInt::from(2), "-2..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(-2), BigInt::from(2), "-2..=2").unwrap(),
    );

    let rep = diff_contracts(
        &old_mod,
        old_c,
        &new_mod,
        new_c,
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );

    assert_eq!(rep.command, "diff-contracts");
    assert_eq!(rep.finding, ContractDiffFinding::RefinementInDomain);
    assert_eq!(rep.finding.exit_code(), 1);
    assert!(rep.precondition_strengthened.is_empty());
    assert!(rep.precondition_weakened.is_empty());
    assert!(rep.added_behaviors.is_empty());
    assert!(
        rep.removed_behaviors.iter().any(|w| {
            w.input.get("x") == Some(&SirValue::Int(BigInt::from(-1)))
                && w.output == SirValue::Int(BigInt::from(0))
        }),
        "expected (x=-1, y=0) in removed_behaviors, got: {:?}",
        rep.removed_behaviors
    );

    // Self-diff is `EquivalentInDomain` (exit code 0).
    let eq_rep = diff_contracts(
        &new_mod,
        new_c,
        &new_mod,
        new_c,
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );
    assert_eq!(eq_rep.finding, ContractDiffFinding::EquivalentInDomain);
    assert_eq!(eq_rep.finding.exit_code(), 0);
}

#[test]
fn test_t21_precondition_strengthened_incompatible_change() {
    let old_src = r#"
        contract pos(x: Int) -> Int
            requires x >= 0
            ensures |y| y == x
    "#;
    let new_src = r#"
        contract pos(x: Int) -> Int
            requires x > 0
            ensures |y| y == x
    "#;

    let (_sm1, r1) = compile_single("old.vch", old_src);
    let old_mod = r1.unwrap();
    let old_c = old_mod.find_contract("pos").unwrap();

    let (_sm2, r2) = compile_single("new.vch", new_src);
    let new_mod = r2.unwrap();
    let new_c = new_mod.find_contract("pos").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-1), BigInt::from(2), "-1..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );

    let rep = diff_contracts(
        &old_mod,
        old_c,
        &new_mod,
        new_c,
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );

    assert_eq!(rep.finding, ContractDiffFinding::IncompatibleChange);
    assert_eq!(rep.finding.exit_code(), 1);
    assert!(
        rep.precondition_strengthened
            .iter()
            .any(|m| m.get("x") == Some(&SirValue::Int(BigInt::from(0)))),
        "expected x=0 in precondition_strengthened, got: {:?}",
        rep.precondition_strengthened
    );
    assert!(rep.precondition_weakened.is_empty());
    assert!(rep.added_behaviors.is_empty());
    assert!(rep.removed_behaviors.is_empty());
}

#[test]
fn test_t21_settle_v1_must_commit_vs_v2_gross_reject_incompatible_change() {
    let root = repo_root();
    let v1_must_commit_src =
        std::fs::read_to_string(root.join("examples/settlement/must_commit_incomplete.vch"))
            .unwrap();
    let dec1_src =
        std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-001.vch")).unwrap();

    // `settle@v1`: must_commit + DEC-001 (requires Commit on valid net-solvent batch).
    let (_sm1, r1) = compile(&[
        ("must_commit.vch".to_string(), v1_must_commit_src),
        ("DEC-001.vch".to_string(), dec1_src),
    ]);
    let old_mod = r1.unwrap_or_else(|d| panic!("compile old failed: {d:?}"));
    let old_c = old_mod.find_contract("settle").unwrap();

    // `settle@v2` (gross proposal): rejects batches whose outgoing transfers exceed initial balance
    // (such as DEC-001 where account 2 starts at 0 and sends 1 before receiving 1).
    let v2_gross_contract_src = r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }

        pub total fn nonnegative(l: Ledger) -> bool {
            forall (_, b) in l: b >= 0
        }

        pub total fn gross_solvent(before: Ledger, txs: List<Transfer>) -> bool {
            forall (id, balance) in before:
                txs.filter(|t| t.from == id).map(|t| t.amount).sum() <= balance
        }

        contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
            requires nonnegative(before)

        law gross_must_reject(before: Ledger, txs: List<Transfer>) for settle
            requires !gross_solvent(before, txs)
        {
            settle(before, txs) == Reject
        }
    "#;
    let (_sm2, r2) = compile_single("settle_v2_gross.vch", v2_gross_contract_src);
    let new_mod = r2.unwrap_or_else(|d| panic!("compile new failed: {d:?}"));
    let new_c = new_mod.find_contract("settle").unwrap();

    // DEC-001 input: before = {1: 1, 2: 0, 3: 0}, txs = [2->3: 1, 1->2: 1].
    let dec1_before = make_ledger(&[(1, 1), (2, 0), (3, 0)]);
    let dec1_txs = SirValue::List(vec![
        make_transfer(&old_mod, 2, 3, 1),
        make_transfer(&old_mod, 1, 2, 1),
    ]);
    let in_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["before".to_string(), "txs".to_string()],
        points: vec![vec![dec1_before, dec1_txs]],
        display: "DEC-001 input".to_string(),
    };

    let dec1_commit = make_outcome_commit(&old_mod, make_ledger(&[(1, 0), (2, 0), (3, 1)]));
    let reject = make_outcome_reject(&old_mod);
    let out_dom = OutputDomainSpec::Explicit {
        values: vec![reject, dec1_commit],
        exhausts_type: false,
        display: "Reject | Commit({1:0, 2:0, 3:1})".to_string(),
    };

    let rep = diff_contracts(
        &old_mod,
        old_c,
        &new_mod,
        new_c,
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );

    assert_eq!(rep.finding, ContractDiffFinding::IncompatibleChange);
    assert_eq!(rep.finding.exit_code(), 1);
    assert_eq!(rep.common_valid_inputs, 1);
    assert!(
        rep.added_behaviors
            .iter()
            .any(|w| w.output.to_string() == "Reject"),
        "expected Reject in added_behaviors for settle@v2 gross change, got: {:?}",
        rep.added_behaviors
    );
    assert!(
        rep.removed_behaviors
            .iter()
            .any(|w| w.output.to_string().starts_with("Commit(")),
        "expected Commit(...) in removed_behaviors, got: {:?}",
        rep.removed_behaviors
    );
}

#[test]
fn test_t18_pointwise_law_decision_mismatch_and_cross_law_adapter_shrink() {
    // 1. Pointwise law (`LawViolated`) shrinking preserves `requires` and achieves `ExhaustiveMinimalInOrder`.
    // 2. `DecisionMismatch` preserves fidelity (never drifts to `EnsuresViolated` or `LawViolated`).
    let src = r#"
        contract f(x: Int) -> Int
            requires x <= -5

        law nonneg(x: Int) for f {
            f(x) >= 0
        }

        decision DEC_NEG for f@v1 {
            input: (-8),
            expect: 8,
            rationale: "fixed decision at -8",
        }

        pub total fn f_bad(x: Int) -> Int implements f { x }
    "#;
    let (_sm, res) = compile_single("pw_dec.vch", src);
    let module = res.unwrap();
    let f_bad = module.find_function("f_bad").unwrap();

    // 1a. `DecisionMismatch` comes first when checking with no domain -> stays pinned at `-8`.
    let dec_rep = falsify_candidate(
        &module,
        f_bad,
        None,
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(dec_rep.finding, CheckFinding::Falsified);
    let dec_shrink = dec_rep.shrink.unwrap();
    assert_eq!(dec_shrink.final_failure.kind, "DecisionMismatch");
    assert_eq!(dec_shrink.final_failure.condition, "decision DEC_NEG");
    assert_eq!(dec_shrink.shrink_steps, 0);
    assert_eq!(
        dec_shrink.shrunk_input.get("x"),
        Some(&SirValue::Int(BigInt::from(-8)))
    );

    // 1b. Direct `LawViolated` failure at `x = -100` shrinks to `-5` (boundary of `requires x <= -5`)!
    let law = module.laws.iter().find(|l| l.name == "nonneg").unwrap();
    let mut big_x = BTreeMap::new();
    big_x.insert("x".to_string(), SirValue::Int(BigInt::from(-100)));
    let pw_fail = vouch_explore::FailureDetail {
        kind: "LawViolated",
        condition: format!("law {}: {}", law.name, law.source_text),
        input: big_x,
        actual_output: Some(SirValue::Int(BigInt::from(-100))),
        expected_output: None,
        raw_return: None,
        inout_after: None,
        adapter_ok: None,
        projected_output: None,
        span: law.span,
    };
    let pw_shrink = shrink_counterexample(&module, f_bad, &pw_fail, ShrinkBudget::default());
    assert!(pw_shrink.shrink_steps > 0);
    assert_eq!(pw_shrink.final_failure.kind, "LawViolated");
    assert_eq!(
        pw_shrink.shrunk_input.get("x"),
        Some(&SirValue::Int(BigInt::from(-5)))
    );
    assert_eq!(
        pw_shrink.minimality,
        MinimalityStatus::ExhaustiveMinimalInOrder
    );

    // 3. `AdapterOkViolated` triggered inside cross-input law sampling (no DECs, no domain)
    // shrinks cleanly and replays immediately via `check_candidate_with_corpus`.
    let settle_mod = load_settlement_v1_fast();
    let bad_fn = settle_mod
        .find_function("settle_batch_no_rollback")
        .unwrap();
    let cross_adapter_rep = falsify_candidate(
        &settle_mod,
        bad_fn,
        None,
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(cross_adapter_rep.finding, CheckFinding::Falsified);
    let cross_sh = cross_adapter_rep.shrink.as_ref().unwrap();
    assert_eq!(cross_sh.final_failure.kind, "AdapterOkViolated");

    let case = CorpusCase::from_shrink_report(
        &cross_adapter_rep.target,
        cross_adapter_rep.contract.clone(),
        cross_adapter_rep.contract_digest.clone(),
        cross_sh,
    );
    let replay = check_candidate_with_corpus(
        &settle_mod,
        bad_fn,
        None,
        None,
        &[],
        &[case],
        SearchBudget::default(),
    );
    assert_eq!(replay.finding, CheckFinding::Falsified);
    assert_eq!(replay.corpus_replayed, 1);
    assert_eq!(replay.failure.unwrap().kind, "AdapterOkViolated");
}

#[test]
fn test_t19_t20_single_point_infeasible_vacuous_and_not_equal_fast_path() {
    // 1. Single-point `Infeasible` on exhaustive `Bool` output domain.
    let src_infeas = r#"
        contract impossible(x: Bool) -> Bool
            ensures |y| y && !y
    "#;
    let (_sm, r) = compile_single("infeas.vch", src_infeas);
    let m = r.unwrap();
    let c = m.find_contract("impossible").unwrap();
    let bool_in = InputDomainSpec::Product {
        param_domains: vec![("x".to_string(), ScalarDomain::bool_full())],
    };
    let bool_out = OutputDomainSpec::Scalar(ScalarDomain::bool_full());
    let rep = probe_contract_cross_laws(
        &m,
        c,
        &bool_in,
        &bool_out,
        &SolverBackend::Cdcl,
        true,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep.finding, CrossProbeFinding::Infeasible);
    assert_eq!(rep.finding.exit_code(), 1);
    assert!(rep.diff_input.is_some());
    assert!(rep.smt2.as_deref().is_some_and(check_balanced_parens));

    // 2. Single-point `NoResultInDomain` on truncated `Int` output domain.
    let src_trunc = r#"
        contract big(x: Int) -> Int
            ensures |y| y > 100
    "#;
    let (_sm2, r2) = compile_single("trunc.vch", src_trunc);
    let m2 = r2.unwrap();
    let c2 = m2.find_contract("big").unwrap();
    let int_in = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(1), "0..=1").unwrap(),
        )],
    };
    let int_out = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );
    let rep2 = probe_contract_cross_laws(
        &m2,
        c2,
        &int_in,
        &int_out,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep2.finding, CrossProbeFinding::NoResultInDomain);
    assert_eq!(rep2.finding.exit_code(), 3);

    // 3. `UnsatisfiablePrecondition` vs `VacuousInputDomain`.
    let src_unsat_pre = r#"
        contract dead(x: Bool) -> Bool
            requires x && !x
    "#;
    let (_sm3, r3) = compile_single("dead.vch", src_unsat_pre);
    let m3 = r3.unwrap();
    let c3 = m3.find_contract("dead").unwrap();
    let rep3 = probe_contract_cross_laws(
        &m3,
        c3,
        &bool_in,
        &bool_out,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep3.finding, CrossProbeFinding::UnsatisfiablePrecondition);
    assert_eq!(rep3.finding.exit_code(), 1);

    let src_vac = r#"
        contract vac(x: Int) -> Int
            requires x > 10
    "#;
    let (_sm4, r4) = compile_single("vac.vch", src_vac);
    let m4 = r4.unwrap();
    let c4 = m4.find_contract("vac").unwrap();
    let rep4 = probe_contract_cross_laws(
        &m4,
        c4,
        &int_in,
        &int_out,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep4.finding, CrossProbeFinding::VacuousInputDomain);
    assert_eq!(rep4.finding.exit_code(), 3);

    // 4. `NotEqualOutputs` fast path (`f(0) != f(1)`) emits `(assert (not (= t_0 t_1)))`.
    let src_ne = r#"
        contract distinct(x: Int) -> Int

        law diff() for distinct {
            distinct(0) != distinct(1)
        }
    "#;
    let (_sm5, r5) = compile_single("ne.vch", src_ne);
    let m5 = r5.unwrap();
    let c5 = m5.find_contract("distinct").unwrap();
    let rep5 = probe_contract_cross_laws(
        &m5,
        c5,
        &int_in,
        &int_out,
        &SolverBackend::Cdcl,
        true,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(rep5.finding, CrossProbeFinding::GlobalAmbiguous);
    let smt2_5 = rep5.smt2.as_deref().unwrap();
    assert!(check_balanced_parens(smt2_5));
    assert!(smt2_5.contains("(assert (not (= t_0 t_1)))"));
}

#[test]
fn test_t21_weakened_precondition_vacuous_and_remapped_enum_ids() {
    // 1. Weakening precondition (`requires x > 0` -> `requires x >= 0`) is `RefinementInDomain`.
    let old_src = r#"
        contract pos(x: Int) -> Int
            requires x > 0
            ensures |y| y == x
    "#;
    let new_src = r#"
        contract pos(x: Int) -> Int
            requires x >= 0
            ensures |y| y == x
    "#;
    let (_s1, m1) = compile_single("w_old.vch", old_src);
    let old_mod = m1.unwrap();
    let (_s2, m2) = compile_single("w_new.vch", new_src);
    let new_mod = m2.unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-1), BigInt::from(2), "-1..=2").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(2), "0..=2").unwrap(),
    );
    let rep = diff_contracts(
        &old_mod,
        old_mod.find_contract("pos").unwrap(),
        &new_mod,
        new_mod.find_contract("pos").unwrap(),
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );
    assert_eq!(rep.finding, ContractDiffFinding::RefinementInDomain);
    assert_eq!(rep.finding.exit_code(), 1);
    assert!(rep.precondition_strengthened.is_empty());
    assert!(
        rep.precondition_weakened
            .iter()
            .any(|m| m.get("x") == Some(&SirValue::Int(BigInt::from(0))))
    );

    // 2. Vacuous input domain (neither precondition holds on `-1..=-1`) -> `VacuousInputDomain` (exit 3).
    let vac_in = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-2), BigInt::from(-1), "-2..=-1").unwrap(),
        )],
    };
    let rep_vac = diff_contracts(
        &old_mod,
        old_mod.find_contract("pos").unwrap(),
        &new_mod,
        new_mod.find_contract("pos").unwrap(),
        &vac_in,
        &out_dom,
        SearchBudget::default(),
    );
    assert_eq!(rep_vac.finding, ContractDiffFinding::VacuousInputDomain);
    assert_eq!(rep_vac.finding.exit_code(), 3);

    // 3. Different `EnumId`s between `old_mod` and `new_mod` (extra dummy enum in `new_mod`) remap cleanly!
    let enum_old = r#"
        pub enum Res { Ok(Int), Err }
        contract f(x: Int) -> Res
            ensures |r| match r { Ok(v) => v == x, Err => false }
    "#;
    let enum_new = r#"
        pub enum Dummy { A, B }
        pub enum Res { Err, Ok(Int) }
        contract f(x: Int) -> Res
            ensures |r| match r { Ok(v) => v == x, Err => false }
    "#;
    let (_s3, m3) = compile_single("e_old.vch", enum_old);
    let e_old_mod = m3.unwrap();
    let (_s4, m4) = compile_single("e_new.vch", enum_new);
    let e_new_mod = m4.unwrap();

    let ed_old = e_old_mod.find_enum("Res").unwrap();
    let ed_new = e_new_mod.find_enum("Res").unwrap();
    assert_ne!(ed_old.id, ed_new.id, "sanity check: EnumIds must differ");

    let e_in = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(1), "0..=1").unwrap(),
        )],
    };
    let e_out = OutputDomainSpec::Explicit {
        values: vec![
            SirValue::Enum {
                id: ed_old.id,
                enum_name: "Res".to_string(),
                variant_idx: 0,
                variant_name: "Ok".to_string(),
                payload: Some(Box::new(SirValue::Int(BigInt::from(0)))),
            },
            SirValue::Enum {
                id: ed_old.id,
                enum_name: "Res".to_string(),
                variant_idx: 0,
                variant_name: "Ok".to_string(),
                payload: Some(Box::new(SirValue::Int(BigInt::from(1)))),
            },
            SirValue::Enum {
                id: ed_old.id,
                enum_name: "Res".to_string(),
                variant_idx: 1,
                variant_name: "Err".to_string(),
                payload: None,
            },
        ],
        exhausts_type: false,
        display: "Res(0..=1)".to_string(),
    };
    let rep_enum = diff_contracts(
        &e_old_mod,
        e_old_mod.find_contract("f").unwrap(),
        &e_new_mod,
        e_new_mod.find_contract("f").unwrap(),
        &e_in,
        &e_out,
        SearchBudget::default(),
    );
    assert_eq!(rep_enum.finding, ContractDiffFinding::EquivalentInDomain);
    assert_eq!(rep_enum.finding.exit_code(), 0);
}

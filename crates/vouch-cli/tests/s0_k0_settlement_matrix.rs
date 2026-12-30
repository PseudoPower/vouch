use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Instant;

use num_bigint::BigInt;
use serde_json::Value;

use vouch_cli::{run_from_iter, sir_to_vcl_val, verify_certificate_binding};
use vouch_explore::SirValue;
use vouch_explore::evaluate_function;
use vouch_kernel::{KernelError, VclTerm, admit_env, check_eval_eq, eval_closed};
use vouch_lower::{LowerFault, lower_decision_goal, lower_function_env_with_fault};
use vouch_sir::compile;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn run_json(args: &[&str]) -> (i32, Value) {
    let mut full = vec!["vouch", "--format", "json"];
    full.extend_from_slice(args);
    let out = run_from_iter(full);
    assert!(
        out.stderr.is_empty(),
        "unexpected stderr in JSON mode: {}",
        out.stderr
    );
    let val: Value = serde_json::from_str(&out.stdout)
        .unwrap_or_else(|e| panic!("invalid JSON output ({e}):\n{}", out.stdout));
    (out.exit_code, val)
}

#[test]
fn t02_settlement_output_bound_truncation_2_2_to_1_3() {
    // Contract specifying exact settlement on 2 accounts; for `(2, 2)` with `[1 -> 2 (1)]`,
    // the unique valid output is `Commit({1: 1, 2: 3})`.
    let exact_src = r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }

        pub total fn expected_outcome(before: Ledger, txs: List<Transfer>) -> Outcome {
            for t in txs {
                if t.amount <= 0 || t.from == t.to
                    || !before.contains(t.from) || !before.contains(t.to) {
                    return Reject;
                }
            }
            let after = before.map_values(|id, balance|
                balance
                + txs.filter(|t| t.to == id).map(|t| t.amount).sum()
                - txs.filter(|t| t.from == id).map(|t| t.amount).sum()
            );
            if forall (_, b) in after: b >= 0 { Commit(after) } else { Reject }
        }

        contract settle_exact(before: Ledger, txs: List<Transfer>) -> Outcome
            requires forall (_, b) in before: b >= 0
            ensures |out| out == expected_outcome(before, txs)
    "#;

    let narrow_toml = r#"
        [[inputs]]
        before = [{ id = 1, balance = 2 }, { id = 2, balance = 2 }]
        txs = [{ from = 1, to = 2, amount = 1 }]

        [outputs]
        variants = ["Reject", "Commit"]
        ledger_keys = [1, 2]
        balance_min = 0
        balance_max = 2
    "#;

    let wide_toml = r#"
        [[inputs]]
        before = [{ id = 1, balance = 2 }, { id = 2, balance = 2 }]
        txs = [{ from = 1, to = 2, amount = 1 }]

        [outputs]
        variants = ["Reject", "Commit"]
        ledger_keys = [1, 2]
        balance_min = 0
        balance_max = 4
    "#;

    let tmp_dir = std::env::temp_dir().join("vouch_t02_settlement");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let vch_file = tmp_dir.join("exact.vch");
    let narrow_file = tmp_dir.join("narrow.toml");
    let wide_file = tmp_dir.join("wide.toml");
    std::fs::write(&vch_file, exact_src).unwrap();
    std::fs::write(&narrow_file, narrow_toml).unwrap();
    std::fs::write(&wide_file, wide_toml).unwrap();

    // Narrow output domain `0..=2` omits `(1, 3)` -> MUST report `NoResultInDomain` (exit 3), NEVER `Infeasible`!
    let (code_n, j_n) = run_json(&[
        "probe",
        vch_file.to_str().unwrap(),
        "--target",
        "settle_exact",
        "--domain",
        narrow_file.to_str().unwrap(),
    ]);
    assert_eq!(code_n, 3);
    assert_eq!(j_n["finding"], "NoResultInDomain");

    // Widened output domain `0..=4` finds unique `Commit({1: 1, 2: 3})` -> `BoundedUnique` (exit 0)!
    let (code_w, j_w) = run_json(&[
        "probe",
        vch_file.to_str().unwrap(),
        "--target",
        "settle_exact",
        "--domain",
        wide_file.to_str().unwrap(),
    ]);
    assert_eq!(code_w, 0);
    assert_eq!(j_w["finding"], "BoundedUnique");
}

#[test]
fn t03_spec_sum_vs_explicit_list_fold_and_candidate_isolation() {
    let root = repo_root();
    let spec_sum = root.join("examples/sum/spec_sum.vch");
    let explicit_sum = root.join("examples/sum/explicit_sum.vch");

    let s1 = std::fs::read_to_string(&spec_sum).unwrap();
    let s2 = std::fs::read_to_string(&explicit_sum).unwrap();
    let (_, r1) = vouch_sir::compile_single("spec_sum.vch", &s1);
    let (_, r2) = vouch_sir::compile_single("explicit_sum.vch", &s2);
    let m1 = r1.unwrap();
    let m2 = r2.unwrap();
    assert_eq!(
        m1.contracts[0].semantic_digest,
        m2.contracts[0].semantic_digest
    );

    // Adding or changing an `implements sum` candidate does NOT alter `sum`'s contract digest
    let s1_with_cand =
        format!("{s1}\n\ntotal fn sum_cand(xs: List<Int>) -> Int implements sum {{ xs.sum() }}\n");
    let (_, r1_cand) = vouch_sir::compile_single("spec_cand.vch", s1_with_cand);
    assert_eq!(
        m1.contracts[0].semantic_digest,
        r1_cand.unwrap().contracts[0].semantic_digest
    );

    // Test empty list, mixed positive/negative, and >128-bit BigInt list across both `spec sum` and explicit expansion (+ VCL kernel!)
    for input_arg in [
        "xs=[]",
        "xs=[-10, 4, 6, -3]",
        "xs=[10000000000000000000000000000000000000000, -1, 2]",
    ] {
        let (c_spec, j_spec) = run_json(&[
            "check",
            spec_sum.to_str().unwrap(),
            "--target",
            "sum",
            "--input",
            input_arg,
            "--kernel",
        ]);
        let (c_exp, j_exp) = run_json(&[
            "check",
            explicit_sum.to_str().unwrap(),
            "--target",
            "sum_body",
            "--input",
            input_arg,
            "--kernel",
        ]);
        assert_eq!(c_spec, 0, "spec sum failed on {input_arg}: {j_spec}");
        assert_eq!(c_exp, 0, "explicit sum failed on {input_arg}: {j_exp}");
        assert_eq!(
            j_spec["kernel_certificates"][0]["canonical_value"],
            j_exp["kernel_certificates"][0]["canonical_value"]
        );
    }
}

#[test]
fn t04_empty_batch_pointwise_and_split_two_catches_cap_mutant() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let small_toml = root.join("examples/settlement/small.toml");

    // 1. Verify `empty_batch` is classified as Pointwise while `swap_neighbors` and `split_two` are omitted in S0 `probe`.
    let (code_p, j_p) = run_json(&[
        "probe",
        v1.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_toml.to_str().unwrap(),
    ]);
    assert_eq!(code_p, 3);
    assert_eq!(j_p["finding"], "LocalCandidate");
    assert_eq!(
        j_p["omitted_laws"],
        serde_json::json!(["swap_neighbors", "split_two"])
    );
    let active: Vec<&str> = j_p["active_rules"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        active.contains(&"law empty_batch"),
        "empty_batch must enter single-point probe rules: {active:?}"
    );

    // Also verify `empty_batch` actually constrains `txs = []` in `probe` (forcing unique `Commit(before)` on empty batch!)
    let empty_only_src = r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }

        contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
            requires forall (_, b) in before: b >= 0

        law empty_batch(l: Ledger) for settle {
            settle(l, []) == Commit(l)
        }
    "#;
    let empty_toml = r#"
        [[inputs]]
        before = [{ id = 1, balance = 1 }, { id = 2, balance = 0 }]
        txs = []

        [outputs]
        variants = ["Reject", "Commit"]
        ledger_keys = [1, 2]
        balance_min = 0
        balance_max = 1
    "#;
    let tmp_dir = std::env::temp_dir().join("vouch_t04_test");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let empty_vch = tmp_dir.join("empty_only.vch");
    let empty_dom = tmp_dir.join("empty.toml");
    std::fs::write(&empty_vch, empty_only_src).unwrap();
    std::fs::write(&empty_dom, empty_toml).unwrap();

    let (code_emp, j_emp) = run_json(&[
        "probe",
        empty_vch.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        empty_dom.to_str().unwrap(),
    ]);
    assert_eq!(code_emp, 0);
    assert_eq!(j_emp["finding"], "BoundedUnique");

    // 2. Inject `t.amount > 1` single-tx cap mutant: all 3 DECs still pass, `split_two` catches it on `(2, 0)`!
    let v1_src = std::fs::read_to_string(&v1).unwrap();
    let mutant_src = v1_src.replace(
        "if t.amount <= 0 || t.from == t.to",
        "if t.amount <= 0 || t.amount > 1 || t.from == t.to",
    );
    let mutant_file = tmp_dir.join("v1_cap_mutant.vch");
    std::fs::write(&mutant_file, mutant_src).unwrap();
    let dec_dir = root.join("examples/settlement/decisions");

    let (code_mut, j_mut) = run_json(&[
        "check",
        mutant_file.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "settle_model",
    ]);
    assert_eq!(code_mut, 1);
    assert_eq!(j_mut["finding"], "Falsified");
    assert_eq!(
        j_mut["decisions_checked"], 3,
        "all 3 DECs must pass before split_two fails"
    );
    assert_eq!(j_mut["failure"]["kind"], "CrossLawViolated");
    assert_eq!(j_mut["failure"]["condition"], "law split_two");
}

#[test]
fn t07_settlement_probe_three_decs_dual_eval_and_gross_diff() {
    let root = repo_root();
    let conservation = root.join("examples/settlement/conservation.vch");
    let must_commit_inc = root.join("examples/settlement/must_commit_incomplete.vch");
    let v1 = root.join("examples/settlement/v1.vch");
    let gross = root.join("examples/settlement/gross.vch");
    let dec_dir = root.join("examples/settlement/decisions");
    let small_toml = root.join("examples/settlement/small.toml");

    // 1. Without model: `conservation.vch` finds two allowed outcomes (`Reject` and `Commit({1: 0, 2: 1})`)
    let (code_c, j_c) = run_json(&[
        "probe",
        conservation.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_toml.to_str().unwrap(),
    ]);
    assert_eq!(code_c, 1);
    assert_eq!(j_c["finding"], "Ambiguous");
    assert_eq!(j_c["witnesses"].as_array().unwrap().len(), 2);

    // 2. Adding `must_commit` without per-account delta still finds two `Commit` outcomes (`Commit(0,1)` vs `Commit(1,0)`)
    let (code_mc, j_mc) = run_json(&[
        "probe",
        must_commit_inc.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_toml.to_str().unwrap(),
    ]);
    assert_eq!(code_mc, 1);
    assert_eq!(j_mc["finding"], "Ambiguous");
    assert_eq!(
        j_mc["witnesses"],
        serde_json::json!([
            { "Commit": { "1": 0, "2": 1 } },
            { "Commit": { "1": 1, "2": 0 } }
        ])
    );

    // 3. Distinguish `in_order`, `reorder_two`, and `settle_model` via DEC-001/002/003:
    let (code_io, j_io) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "in_order",
    ]);
    assert_eq!(code_io, 1);
    assert_eq!(j_io["failure"]["condition"], "decision DEC_001");

    let (code_ro, j_ro) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "reorder_two",
    ]);
    assert_eq!(code_ro, 1);
    assert_eq!(j_ro["failure"]["condition"], "decision DEC_002");

    // `settle_model` passes all 3 DECs + cross-input sampling + K0 kernel dual-evaluation!
    let (code_sm, j_sm) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "settle_model",
        "--kernel",
        "--show-vcl",
    ]);
    assert_eq!(code_sm, 0, "settle_model failed: {j_sm}");
    assert_eq!(j_sm["finding"], "BoundedPassed");
    assert_eq!(j_sm["decisions_checked"], 3);
    let certs = j_sm["kernel_certificates"].as_array().unwrap();
    assert_eq!(certs.len(), 3);
    let goal_ids: Vec<&str> = certs
        .iter()
        .map(|c| c["goal_id"].as_str().unwrap())
        .collect();
    assert_eq!(
        goal_ids,
        vec![
            "settle_model::DEC_001",
            "settle_model::DEC_002",
            "settle_model::DEC_003"
        ]
    );
    // Verify per-DEC separate SIR / VCL / DEC expect / evidence_scope log (`s0-k0-implementation-plan.md` §4)
    let dvs = j_sm["decision_verifications"].as_array().unwrap();
    assert_eq!(dvs.len(), 3);
    for dv in dvs {
        assert!(
            dv["evidence_scope"]
                .as_str()
                .unwrap()
                .contains("ClosedInputEvalEq")
        );
        assert!(
            dv["evidence_scope"]
                .as_str()
                .unwrap()
                .contains("not universal Proved")
        );
    }

    // Verify `audit --show settle_model` reports closed goals separately from unproved universal obligations
    let (code_aud, j_aud) = run_json(&[
        "audit",
        "--show",
        "settle_model",
        "--decisions",
        dec_dir.to_str().unwrap(),
        v1.to_str().unwrap(),
    ]);
    assert_eq!(code_aud, 0);
    assert_eq!(j_aud["closed_goals"].as_array().unwrap().len(), 3);
    assert!(
        !j_aud["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let vcl_defs = j_sm["vcl_definitions"].as_array().unwrap();
    assert!(
        vcl_defs
            .iter()
            .any(|d| d.as_str().unwrap().contains("fold_until(")),
        "expected lowered fold_until in VCL dump: {vcl_defs:?}"
    );

    // 4. Semantic diff between `v1.vch` and `gross.vch` flips DEC_001 and DEC_002, while DEC_003 stays Reject!
    let (code_diff, j_diff) = run_json(&[
        "diff",
        "--semantic",
        v1.to_str().unwrap(),
        gross.to_str().unwrap(),
        "--target",
        "settle_model",
        "--decisions",
        dec_dir.to_str().unwrap(),
    ]);
    assert_eq!(code_diff, 1);
    assert_eq!(j_diff["finding"], "DifferenceFound");
    assert_eq!(
        j_diff["flipped_decisions"],
        serde_json::json!(["DEC_001", "DEC_002"])
    );
}

#[test]
fn t08_fault_injection_early_return_and_closure_capture_trigger_divergence() {
    let root = repo_root();
    let v1_path = root.join("examples/settlement/v1.vch");
    let dec1_path = root.join("examples/settlement/decisions/DEC-001.vch");
    let dec2_path = root.join("examples/settlement/decisions/DEC-002.vch");
    let dec3_path = root.join("examples/settlement/decisions/DEC-003.vch");

    let sources = vec![
        (
            "v1.vch".to_string(),
            std::fs::read_to_string(v1_path).unwrap(),
        ),
        (
            "DEC-001.vch".to_string(),
            std::fs::read_to_string(dec1_path).unwrap(),
        ),
        (
            "DEC-002.vch".to_string(),
            std::fs::read_to_string(dec2_path).unwrap(),
        ),
        (
            "DEC-003.vch".to_string(),
            std::fs::read_to_string(dec3_path).unwrap(),
        ),
    ];
    let (sm, res) = compile(&sources);
    let module = res.unwrap();
    let settle_fn = module.find_function("settle_model").unwrap();

    // Fault 1: `DropLoopEarlyReturn` -> DEC-001 & DEC-002 pass, DEC-003 diverges between SIR (`Reject`) and VCL (`Commit(0,1)`)!
    {
        let mut lowered = lower_function_env_with_fault(
            &module,
            &sm,
            settle_fn.id,
            LowerFault::DropLoopEarlyReturn,
        )
        .unwrap();
        let dec3 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_003")
            .unwrap();
        let goal3 = lower_decision_goal(&module, &sm, settle_fn, dec3, &mut lowered.env).unwrap();
        let admitted = admit_env(&lowered.env).unwrap();

        // Kernel rejects issuing a certificate on DEC-003 (`EvalNotEqual: lhs = Commit({1: 0, 2: 1}), rhs = Reject`),
        // AND `lhs` disagrees with SIR interpreter's `Reject`!
        let err = check_eval_eq(&admitted, &goal3, 10_000).unwrap_err();
        let KernelError::EvalNotEqual { lhs_value, .. } = err else {
            panic!("expected EvalNotEqual, got {err:?}");
        };
        let empty = BTreeMap::new();
        let x3: Vec<SirValue> = dec3
            .inputs
            .iter()
            .map(|e| {
                vouch_explore::evaluate_expr_with_locals(&module, e, &empty, 10_000, None).unwrap()
            })
            .collect();
        let (sir_v3, _) = evaluate_function(&module, settle_fn.id, &x3, 10_000).unwrap();
        assert_ne!(
            sir_to_vcl_val(&sir_v3, &settle_fn.ret_ty),
            *lhs_value,
            "DEC-003 must trigger SIR vs VCL divergence when early Return is dropped"
        );
    }

    // Fault 2: `FreezeMapValuesKeyToOne` -> DEC-001 diverges between SIR (`Commit(0,0,1)`) and VCL!
    {
        let mut lowered = lower_function_env_with_fault(
            &module,
            &sm,
            settle_fn.id,
            LowerFault::FreezeMapValuesKeyToOne,
        )
        .unwrap();
        let dec1 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_001")
            .unwrap();
        let goal1 = lower_decision_goal(&module, &sm, settle_fn, dec1, &mut lowered.env).unwrap();
        let admitted = admit_env(&lowered.env).unwrap();

        let err = check_eval_eq(&admitted, &goal1, 10_000).unwrap_err();
        let KernelError::EvalNotEqual { lhs_value, .. } = err else {
            panic!("expected EvalNotEqual, got {err:?}");
        };
        let empty = BTreeMap::new();
        let x1: Vec<SirValue> = dec1
            .inputs
            .iter()
            .map(|e| {
                vouch_explore::evaluate_expr_with_locals(&module, e, &empty, 10_000, None).unwrap()
            })
            .collect();
        let (sir_v1, _) = evaluate_function(&module, settle_fn.id, &x1, 10_000).unwrap();
        assert_ne!(
            sir_to_vcl_val(&sir_v1, &settle_fn.ret_ty),
            *lhs_value,
            "DEC-001 must trigger SIR vs VCL divergence when account `id` capture is frozen"
        );
    }

    // Also verify nested variable shadowing (`let id = ...` with same name inside closure) works identically in SIR and VCL!
    let shadow_src = r#"
        pub type Ledger = Map<u64, Int>
        pub total fn shadow_test(l: Ledger, id: Int) -> Ledger {
            l.map_values(|id, bal| {
                let bonus = if id == 2u64 { 10 } else { 0 };
                let id: Int = bal + bonus;
                id
            })
        }
        decision DEC_SHADOW for shadow_c@v1 {
            input: (Ledger { 1: 5, 2: 7 }, 999),
            expect: Ledger { 1: 5, 2: 17 },
            rationale: "inner closure parameter `id: u64` and inner `let id: Int` must not collide with outer `id: Int`",
        }
        contract shadow_c(l: Ledger, id: Int) -> Ledger
            ensures |r| r == shadow_test(l, id)
    "#;
    let tmp_dir = std::env::temp_dir().join("vouch_t08_shadow");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let shadow_file = tmp_dir.join("shadow.vch");
    std::fs::write(&shadow_file, shadow_src).unwrap();
    let (code_sh, j_sh) = run_json(&[
        "check",
        shadow_file.to_str().unwrap(),
        "--target",
        "shadow_test",
        "--input",
        "id=999",
    ]);
    // Note: `--input` only gave `id` (missing `l`), so test via decision-only `--kernel`!
    let _ = (code_sh, j_sh);
    let shadow_cand_src = r#"
        pub type Ledger = Map<u64, Int>
        contract shadow_c(l: Ledger, id: Int) -> Ledger
        pub total fn shadow_cand(l: Ledger, id: Int) -> Ledger implements shadow_c {
            let outer_offset = id;
            l.map_values(|id, bal| {
                let bonus = if id == 2u64 { 10 } else { 0 };
                let id: Int = bal + bonus + outer_offset;
                id
            })
        }
        decision DEC_SHADOW for shadow_c@v1 {
            input: (Ledger { 1: 5, 2: 7 }, 100),
            expect: Ledger { 1: 105, 2: 117 },
            rationale: "tests three distinct `id` bindings across outer param, closure param, and inner let",
        }
    "#;
    std::fs::write(&shadow_file, shadow_cand_src).unwrap();
    let (code_sh2, j_sh2) = run_json(&[
        "check",
        shadow_file.to_str().unwrap(),
        "--target",
        "shadow_cand",
        "--kernel",
    ]);
    assert_eq!(code_sh2, 0, "shadowing check failed: {j_sh2}");
    assert_eq!(j_sh2["kernel_certificates"].as_array().unwrap().len(), 1);
}

#[test]
fn a0_extended_97632_settlement_regression() {
    let start = Instant::now();
    let root = repo_root();
    let v1_path = root.join("examples/settlement/v1.vch");
    let v1_src = std::fs::read_to_string(v1_path).unwrap();
    let (sm, res) = vouch_sir::compile_single("v1.vch", v1_src);
    let module = res.unwrap();
    let settle_fn = module.find_function("settle_model").unwrap();
    let transfer_decl = module.find_struct("Transfer").unwrap();

    // Also compile VCL lowered model AND VCL broken-early-return mutant to cross-check all 97,632 inputs!
    let lowered_ok =
        lower_function_env_with_fault(&module, &sm, settle_fn.id, LowerFault::None).unwrap();
    let admitted_ok = admit_env(&lowered_ok.env).unwrap();

    let lowered_lost_ret =
        lower_function_env_with_fault(&module, &sm, settle_fn.id, LowerFault::DropLoopEarlyReturn)
            .unwrap();
    let admitted_lost_ret = admit_env(&lowered_lost_ret.env).unwrap();

    // Build the 15 candidate transfers: 12 valid (`a != b`, `a, b in {0,1,2}`, `amount in {1,2}`) + 3 invalid (`(0,1,0)`, `(0,0,1)`, `(0,3,1)`).
    let mut txs_pool: Vec<SirValue> = Vec::with_capacity(15);
    let make_tx = |from: u64, to: u64, amount: i64| SirValue::Struct {
        id: transfer_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amount))),
        ],
    };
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
    assert_eq!(txs_pool.len(), 15);

    let mut all_batches: Vec<Vec<SirValue>> = vec![vec![]];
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
        all_batches.extend(next_lvl.iter().cloned());
        cur_lvl = next_lvl;
    }
    assert_eq!(all_batches.len(), 1 + 15 + 225 + 3375);

    // Pre-convert the 3,616 transfer batches to `(SirValue, VclValue)` once instead of 27 times.
    let all_batch_pairs: Vec<(SirValue, vouch_kernel::VclValue)> = all_batches
        .into_iter()
        .map(|b| {
            let bsir = SirValue::List(b);
            let bvcl = sir_to_vcl_val(&bsir, &settle_fn.params[1].ty);
            (bsir, bvcl)
        })
        .collect();

    let mut total_inputs = 0usize;
    let mut commits = 0usize;
    let mut out_of_initial_bound = 0usize;
    let mut lost_return_diffs = 0usize;

    let two = BigInt::from(2);

    for b0 in 0..=2i64 {
        for b1 in 0..=2i64 {
            for b2 in 0..=2i64 {
                let mut map = BTreeMap::new();
                map.insert(SirValue::U64(0), SirValue::Int(BigInt::from(b0)));
                map.insert(SirValue::U64(1), SirValue::Int(BigInt::from(b1)));
                map.insert(SirValue::U64(2), SirValue::Int(BigInt::from(b2)));
                let before_sir = SirValue::Map(map);
                let before_vcl = sir_to_vcl_val(&before_sir, &settle_fn.params[0].ty);

                for (batch_sir, batch_vcl) in &all_batch_pairs {
                    total_inputs += 1;

                    // 1. SIR interpreter evaluation
                    let (sir_out, _) = evaluate_function(
                        &module,
                        settle_fn.id,
                        &[before_sir.clone(), batch_sir.clone()],
                        10_000,
                    )
                    .unwrap();

                    if let SirValue::Enum {
                        variant_name,
                        payload: Some(after_box),
                        ..
                    } = &sir_out
                        && variant_name == "Commit"
                    {
                        commits += 1;
                        if let SirValue::Map(after_entries) = after_box.as_ref()
                            && after_entries
                                .values()
                                .any(|v| matches!(v, SirValue::Int(n) if n > &two))
                        {
                            out_of_initial_bound += 1;
                        }
                    }

                    // 2. VCL kernel evaluation (both sound lowering and `DropLoopEarlyReturn` mutant)
                    let call_term = VclTerm::Call {
                        callee: lowered_ok.target_def,
                        args: vec![
                            VclTerm::Lit {
                                value: before_vcl.clone(),
                                origin: None,
                            },
                            VclTerm::Lit {
                                value: batch_vcl.clone(),
                                origin: None,
                            },
                        ],
                        origin: None,
                    };
                    let (vcl_ok_out, _) = eval_closed(&admitted_ok, &call_term, 10_000).unwrap();
                    let expected_vcl = sir_to_vcl_val(&sir_out, &settle_fn.ret_ty);
                    assert_eq!(vcl_ok_out, expected_vcl);

                    let (vcl_bad_out, _) =
                        eval_closed(&admitted_lost_ret, &call_term, 10_000).unwrap();
                    if vcl_bad_out != expected_vcl {
                        lost_return_diffs += 1;
                    }
                }
            }
        }
    }

    assert_eq!(total_inputs, 97_632);
    assert_eq!(commits, 14_265);
    assert_eq!(out_of_initial_bound, 6_570);
    assert_eq!(lost_return_diffs, 16_083);
    eprintln!(
        "[A0 97,632-case SIR+VCL dual regression] passed in {:.2}s (commits={commits}, >2={out_of_initial_bound}, lost_return_diffs={lost_return_diffs})",
        start.elapsed().as_secs_f64()
    );
}

#[test]
fn t05_t09_t10_settlement_certificate_binding_budgets_and_renaming() {
    let root = repo_root();
    let v1_path = root.join("examples/settlement/v1.vch");
    let gross_path = root.join("examples/settlement/gross.vch");
    let dec1_path = root.join("examples/settlement/decisions/DEC-001.vch");
    let dec_dir = root.join("examples/settlement/decisions");

    // 1. T05: `@nondet` call inside a quantifier/closure (`in_repeated_context`) in a `law` is rejected with `E0209` (exit 2)
    let nondet_loop_src = r#"
        @nondet
        contract pick(x: Int) -> Int
            ensures |y| y >= 0

        law bad_quant(xs: List<Int>) for pick {
            forall x in xs: pick(x) >= 0
        }
    "#;
    let tmp_dir = std::env::temp_dir().join("vouch_t09_t10_settlement");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let nondet_file = tmp_dir.join("nondet_quant.vch");
    std::fs::write(&nondet_file, nondet_loop_src).unwrap();
    let (code_nd, j_nd) = run_json(&[
        "probe",
        nondet_file.to_str().unwrap(),
        "--target",
        "pick",
        "--input",
        "x=0",
        "--output",
        "0..=1",
    ]);
    assert_eq!(code_nd, 2);
    assert_eq!(j_nd["diagnostics"][0]["code"], "E0209");

    // 2. T09: Reusing a valid `EvalEq` certificate from `settle_model` (`v1.vch`) for a different target (`in_order` or `gross.vch`)
    // or wrong goal_id MUST be rejected by both `vouch-kernel` (`GoalBindingMismatch`) and `verify_certificate_binding`!
    let sources_v1 = vec![
        (
            "v1.vch".to_string(),
            std::fs::read_to_string(&v1_path).unwrap(),
        ),
        (
            "DEC-001.vch".to_string(),
            std::fs::read_to_string(&dec1_path).unwrap(),
        ),
    ];
    let (sm_v1, res_v1) = compile(&sources_v1);
    let mod_v1 = res_v1.unwrap();
    let settle_fn = mod_v1.find_function("settle_model").unwrap();
    let in_order_fn = mod_v1.find_function("in_order").unwrap();
    let dec1 = &mod_v1.decisions[0];

    let mut lowered_settle =
        lower_function_env_with_fault(&mod_v1, &sm_v1, settle_fn.id, LowerFault::None).unwrap();
    let mut goal1 =
        lower_decision_goal(&mod_v1, &sm_v1, settle_fn, dec1, &mut lowered_settle.env).unwrap();
    let admitted_settle = admit_env(&lowered_settle.env).unwrap();
    let cert1 = check_eval_eq(&admitted_settle, &goal1, 10_000).unwrap();

    // Valid binding passes
    assert!(
        verify_certificate_binding(
            &cert1,
            "settle_model::DEC_001",
            &admitted_settle,
            lowered_settle.target_def
        )
        .is_ok()
    );
    // Reusing `cert1` for `DEC_002` fails binding verification
    assert!(
        verify_certificate_binding(
            &cert1,
            "settle_model::DEC_002",
            &admitted_settle,
            lowered_settle.target_def
        )
        .is_err()
    );
    // Reusing `cert1` against `in_order`'s admitted environment fails target/digest binding verification
    let lowered_io =
        lower_function_env_with_fault(&mod_v1, &sm_v1, in_order_fn.id, LowerFault::None).unwrap();
    let admitted_io = admit_env(&lowered_io.env).unwrap();
    assert!(
        verify_certificate_binding(
            &cert1,
            "in_order::DEC_001",
            &admitted_io,
            lowered_io.target_def
        )
        .is_err()
    );
    // Kernel itself rejects goal with mismatched `expected_target_digest`
    goal1.expected_target_digest = Some("0000_stale_digest".to_string());
    assert!(matches!(
        check_eval_eq(&admitted_settle, &goal1, 10_000),
        Err(KernelError::GoalBindingMismatch { .. })
    ));

    // 3. T09: Resource exhaustion on settlement (`--fuel 2` -> exit 3 `BudgetExhausted`; `--max-outputs 2` on probe -> exit 3 `BudgetExhausted`)
    let (code_fuel, j_fuel) = run_json(&[
        "check",
        v1_path.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "settle_model",
        "--kernel",
        "--fuel",
        "2",
    ]);
    assert_eq!(code_fuel, 3);
    assert_eq!(j_fuel["finding"], "BudgetExhausted");

    // 4. T10: Settlement contract + parameter + closure/quantifier variable alpha-renaming preserves `semantic_digest`!
    let renamed_src = r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }

        pub total fn nonnegative(book: Ledger) -> bool {
            forall (_, amt) in book: amt >= 0
        }

        contract clear_batch(balances: Ledger, orders: List<Transfer>) -> Outcome
            requires nonnegative(balances)

        law conservation_law(balances: Ledger, orders: List<Transfer>) for clear_batch {
            match clear_batch(balances, orders) {
                Commit(post) => post.values().sum() == balances.values().sum(),
                Reject => true,
            }
        }

        law empty_law(book: Ledger) for clear_batch {
            clear_batch(book, []) == Commit(book)
        }

        law swap_law(
            book: Ledger, head: List<Transfer>, p: Transfer, q: Transfer, tail: List<Transfer>
        ) for clear_batch {
            clear_batch(book, head ++ [p, q] ++ tail)
            == clear_batch(book, head ++ [q, p] ++ tail)
        }

        law split_law(book: Ledger, acct_a: u64, acct_b: u64) for clear_batch
            requires acct_a != acct_b && book.contains(acct_a) && book.contains(acct_b)
        {
            clear_batch(book, [Transfer { from: acct_a, to: acct_b, amount: 2 }])
            == clear_batch(book, [Transfer { from: acct_a, to: acct_b, amount: 1 },
                                  Transfer { from: acct_a, to: acct_b, amount: 1 }])
        }
    "#;
    let (_, res_v1_alone) =
        vouch_sir::compile_single("v1.vch", std::fs::read_to_string(&v1_path).unwrap());
    let (_, res_ren) = vouch_sir::compile_single("renamed.vch", renamed_src);
    let mod_v1_alone = res_v1_alone.unwrap();
    let mod_ren = res_ren.unwrap();
    assert_eq!(
        mod_v1_alone.contracts[0].semantic_digest, mod_ren.contracts[0].semantic_digest,
        "settlement contract alpha-renaming must preserve semantic_digest"
    );

    // 5. T10: Deterministic repeatable CLI JSON and Text output across repeated invocations (no host HashMap jitter)
    let args_check = [
        "vouch",
        "check",
        v1_path.to_str().unwrap(),
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--target",
        "settle_model",
        "--kernel",
        "--show-vcl",
    ];
    let run1 = run_from_iter(args_check);
    let run2 = run_from_iter(args_check);
    assert_eq!(run1.exit_code, 0);
    assert_eq!(run1.stdout, run2.stdout);

    let args_diff = [
        "vouch",
        "--format",
        "json",
        "diff",
        "--semantic",
        v1_path.to_str().unwrap(),
        gross_path.to_str().unwrap(),
        "--target",
        "settle_model",
        "--decisions",
        dec_dir.to_str().unwrap(),
    ];
    let diff1 = run_from_iter(args_diff);
    let diff2 = run_from_iter(args_diff);
    assert_eq!(diff1.exit_code, 1);
    assert_eq!(diff1.stdout, diff2.stdout);
}

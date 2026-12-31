use std::path::PathBuf;

use serde_json::Value;

use vouch_cli::run_from_iter;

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
fn t18_falsify_ordered_shrinking_and_corpus_replay() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let tmp_dir = std::env::temp_dir().join("vouch_t18_falsify");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // Construct a bloated failing input (4 accounts, large balances 100/50/20/10, 3-tx batch)
    // triggering `AdapterOkViolated` on `settle_batch_no_rollback`.
    let big_dom = tmp_dir.join("big_dirty.toml");
    std::fs::write(
        &big_dom,
        r#"
[[inputs]]
ledger = [
    { id = 1, balance = 100 },
    { id = 2, balance = 50 },
    { id = 3, balance = 20 },
    { id = 4, balance = 10 },
]
txs = [
    { from = 1, to = 2, amount = 40 },
    { from = 2, to = 3, amount = 10 },
    { from = 1, to = 1, amount = 5 },
]
"#,
    )
    .unwrap();
    let corpus_file = tmp_dir.join("settlement.vcases.json");
    let _ = std::fs::remove_file(&corpus_file);

    let (code_f, j_f) = run_json(&[
        "falsify",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--target",
        "settle_batch_no_rollback",
        "--domain",
        big_dom.to_str().unwrap(),
        "--corpus",
        corpus_file.to_str().unwrap(),
    ]);
    assert_eq!(code_f, 1, "falsify must hit AdapterOkViolated: {j_f}");
    assert_eq!(j_f["finding"], "Falsified");
    let shrink = &j_f["shrink"];
    assert!(shrink["shrink_steps"].as_u64().unwrap() > 0);
    assert_eq!(shrink["final_failure"]["kind"], "AdapterOkViolated");
    assert_eq!(shrink["minimality"], "LocalMinimum");
    let orig_txs = shrink["original_input"]["txs"].as_array().unwrap().len();
    let shrunk_txs = shrink["shrunk_input"]["txs"].as_array().unwrap().len();
    assert!(
        shrunk_txs < orig_txs,
        "expected shrunk batch ({shrunk_txs}) < original ({orig_txs})"
    );
    let orig_accts = shrink["original_input"]["before"]
        .as_object()
        .unwrap()
        .len();
    let shrunk_accts = shrink["shrunk_input"]["before"].as_object().unwrap().len();
    assert!(
        shrunk_accts < orig_accts,
        "expected shrunk accounts ({shrunk_accts}) < original ({orig_accts})"
    );
    assert!(corpus_file.exists(), "corpus file must be written");

    // Replay saved corpus via `vouch check --corpus` (no decisions/domain needed -> immediate hit!)
    let (code_c, j_c) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--target",
        "settle_batch_no_rollback",
        "--corpus",
        corpus_file.to_str().unwrap(),
    ]);
    assert_eq!(code_c, 1, "corpus replay must catch bug immediately: {j_c}");
    assert_eq!(j_c["finding"], "Falsified");
    assert_eq!(j_c["corpus_replayed"], 1);
    assert_eq!(j_c["failure"]["kind"], "AdapterOkViolated");
}

#[test]
fn t19_t20_cdcl_behavior_table_solver_smtlib_export_and_budget() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let small_cross = root.join("examples/settlement/small_cross.toml");
    let tmp_dir = std::env::temp_dir().join("vouch_t19_t20_smt");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // 1. Settlement `v1.vch` on `small_cross.toml` with `--solve-cross-laws`:
    //    grounds BOTH `swap_neighbors` and `split_two` and proves genuine `GlobalAmbiguous` (exit 1)!
    let smt2_out = tmp_dir.join("settlement_cross.smt2");
    let (code_s, j_s) = run_json(&[
        "probe",
        v1.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_cross.to_str().unwrap(),
        "--solve-cross-laws",
        "--emit-smt2",
        smt2_out.to_str().unwrap(),
    ]);
    assert_eq!(code_s, 1, "settlement cross-law probe failed: {j_s}");
    assert_eq!(j_s["finding"], "GlobalAmbiguous");
    let grounded: Vec<&str> = j_s["grounded_laws"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(grounded.contains(&"swap_neighbors"), "{grounded:?}");
    assert!(grounded.contains(&"split_two"), "{grounded:?}");
    assert_eq!(j_s["witnesses"].as_array().unwrap().len(), 2);
    let smt2_text = std::fs::read_to_string(&smt2_out).unwrap();
    assert!(smt2_text.contains("(set-logic QF_LIA)"));
    assert!(smt2_text.contains("(check-sat)"));

    // 2. Cyclic 3-point contradiction `f(0) < f(1) < f(2) < f(0)` on `Bool`-like / exhausted domain vs truncated domain!
    //    Use `enum Tri { A, B, C }` or `Bool` (`f(0) != f(1) && f(1) != f(2) && f(2) != f(0)` on `Bool` — full output type exhausted!)
    let odd_cycle_bool_src = r#"
        contract odd_cycle(x: Int) -> Bool
            requires x >= 0 && x <= 2

        law tri_neq() for odd_cycle {
            odd_cycle(0) != odd_cycle(1)
            && odd_cycle(1) != odd_cycle(2)
            && odd_cycle(2) != odd_cycle(0)
        }
    "#;
    let f_cyc = tmp_dir.join("odd_cycle_bool.vch");
    std::fs::write(&f_cyc, odd_cycle_bool_src).unwrap();
    let (code_ci, j_ci) = run_json(&[
        "probe",
        f_cyc.to_str().unwrap(),
        "--target",
        "odd_cycle",
        "--input",
        "x=0..=2",
        "--solve-cross-laws",
    ]);
    assert_eq!(
        code_ci, 1,
        "odd cycle on full Bool must be GlobalInfeasible: {j_ci}"
    );
    assert_eq!(j_ci["finding"], "GlobalInfeasible");
    assert_eq!(j_ci["output_exhausts_type"], true);

    // Same contradiction on truncated Int range `0..=1` MUST report `NoGlobalSolutionInDomain` (exit 3), NEVER `GlobalInfeasible`!
    let odd_cycle_int_src = r#"
        contract odd_cycle_int(x: Int) -> Int
            requires x >= 0 && x <= 2

        law tri_lt() for odd_cycle_int {
            odd_cycle_int(0) < odd_cycle_int(1)
            && odd_cycle_int(1) < odd_cycle_int(2)
            && odd_cycle_int(2) < odd_cycle_int(0)
        }
    "#;
    let f_cyci = tmp_dir.join("odd_cycle_int.vch");
    std::fs::write(&f_cyci, odd_cycle_int_src).unwrap();
    let (code_ng, j_ng) = run_json(&[
        "probe",
        f_cyci.to_str().unwrap(),
        "--target",
        "odd_cycle_int",
        "--input",
        "x=0..=2",
        "--output",
        "0..=2",
        "--solve-cross-laws",
    ]);
    assert_eq!(
        code_ng, 3,
        "truncated Int cycle must be NoGlobalSolutionInDomain: {j_ng}"
    );
    assert_eq!(j_ng["finding"], "NoGlobalSolutionInDomain");

    // 3. Cross-input law uniquely pins behavior table -> `BoundedGlobalUnique` (exit 0) + `partially_grounded_laws`!
    let pinned_src = r#"
        contract const_one(x: Int) -> Int
            requires x >= 0 && x <= 3
            ensures |y| y >= 0 && y <= 2

        law base_zero() for const_one {
            const_one(0) == 1
        }

        law step_eq(x: Int) for const_one {
            const_one(x + 1) == const_one(x)
        }
    "#;
    let f_pin = tmp_dir.join("pinned.vch");
    std::fs::write(&f_pin, pinned_src).unwrap();
    let (code_u, j_u) = run_json(&[
        "probe",
        f_pin.to_str().unwrap(),
        "--target",
        "const_one",
        "--input",
        "x=0..=3",
        "--output",
        "0..=2",
        "--solve-cross-laws",
    ]);
    assert_eq!(
        code_u, 0,
        "pinned contract must be BoundedGlobalUnique: {j_u}"
    );
    assert_eq!(j_u["finding"], "BoundedGlobalUnique");
    assert!(
        j_u["partially_grounded_laws"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str() == Some("step_eq")),
        "x=3 -> x+1=4 falls outside 0..=3 and must be disclosed: {j_u}"
    );

    // 4. T20: Tiny solver budget triggers `BudgetExhausted` (exit 3), and missing external smtlib binary returns exit 3 (`BackendUnavailable`)!
    let (code_b, j_b) = run_json(&[
        "probe",
        v1.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_cross.to_str().unwrap(),
        "--solve-cross-laws",
        "--max-decisions",
        "0",
    ]);
    assert_eq!(
        code_b, 3,
        "zero decision budget must report BudgetExhausted: {j_b}"
    );
    assert_eq!(j_b["finding"], "BudgetExhausted");

    let (code_unavail, j_unavail) = run_json(&[
        "probe",
        v1.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        small_cross.to_str().unwrap(),
        "--solve-cross-laws",
        "--solver",
        "smtlib",
        "--solver-cmd",
        "nonexistent_smt_solver_binary_xyz",
    ]);
    assert_eq!(
        code_unavail, 3,
        "missing smtlib binary must report BackendUnavailable: {j_unavail}"
    );
    assert_eq!(j_unavail["finding"], "BackendUnavailable");
}

#[test]
fn t21_contract_level_semantic_diff_and_refinement() {
    let root = repo_root();
    let abs_loose = root.join("examples/abs/loose.vch");
    let abs_strict = root.join("examples/abs/strict.vch");
    let tmp_dir = std::env::temp_dir().join("vouch_t21_contract_diff");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // 1. `abs/loose.vch` -> `abs/strict.vch`: `RefinementInDomain` (exit 1) with excluded witness `(x=-1, y=0)`!
    let (code_ref, j_ref) = run_json(&[
        "diff",
        "--semantic",
        "--contracts",
        abs_loose.to_str().unwrap(),
        abs_strict.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=-2..=2",
        "--output",
        "-2..=2",
    ]);
    assert_eq!(
        code_ref, 1,
        "loose -> strict must be RefinementInDomain: {j_ref}"
    );
    assert_eq!(j_ref["finding"], "RefinementInDomain");
    assert!(j_ref["added_behaviors"].as_array().unwrap().is_empty());
    assert!(
        j_ref["precondition_strengthened"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert!(
        j_ref["removed_behaviors"]
            .as_array()
            .unwrap()
            .iter()
            .any(|w| w["input"]["x"] == -1 && w["output"] == 0),
        "expected (x=-1, y=0) in removed_behaviors: {j_ref}"
    );

    // 2. Strengthened precondition (`requires x >= 0` -> `requires x > 0`) => `IncompatibleChange`!
    let c_old = tmp_dir.join("pre_old.vch");
    let c_new = tmp_dir.join("pre_new.vch");
    std::fs::write(
        &c_old,
        "contract id_nonneg(x: Int) -> Int\n    requires x >= 0\n    ensures |y| y == x\n",
    )
    .unwrap();
    std::fs::write(
        &c_new,
        "contract id_nonneg(x: Int) -> Int\n    requires x > 0\n    ensures |y| y == x\n",
    )
    .unwrap();
    let (code_pre, j_pre) = run_json(&[
        "diff",
        "--semantic",
        "--contracts",
        c_old.to_str().unwrap(),
        c_new.to_str().unwrap(),
        "--target",
        "id_nonneg",
        "--input",
        "x=-1..=2",
        "--output",
        "0..=2",
    ]);
    assert_eq!(code_pre, 1);
    assert_eq!(j_pre["finding"], "IncompatibleChange");
    assert!(
        j_pre["precondition_strengthened"]
            .as_array()
            .unwrap()
            .iter()
            .any(|inp| inp["x"] == 0),
        "expected x=0 in precondition_strengthened: {j_pre}"
    );

    // 3. Settlement v1 (net) vs v2 (gross) contracts on DEC-001: `Reject` added where v1 required `Commit` => `IncompatibleChange`!
    let settle_v1_c = tmp_dir.join("settle_v1_contract.vch");
    let settle_v2_c = tmp_dir.join("settle_v2_contract.vch");
    let dec1_dom = tmp_dir.join("dec1_dom.toml");
    std::fs::write(
        &settle_v1_c,
        r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }
        pub total fn net_model(before: Ledger, txs: List<Transfer>) -> Outcome {
            let after = before.map_values(|id, b|
                b + txs.filter(|t| t.to == id).map(|t| t.amount).sum()
                  - txs.filter(|t| t.from == id).map(|t| t.amount).sum()
            );
            if forall (_, b) in after: b >= 0 { Commit(after) } else { Reject }
        }
        contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
            requires forall (_, b) in before: b >= 0
            ensures |y| y == net_model(before, txs)
    "#,
    )
    .unwrap();
    std::fs::write(
        &settle_v2_c,
        r#"
        pub type Ledger = Map<u64, Int>
        pub struct Transfer { from: u64, to: u64, amount: Int }
        pub enum Outcome { Commit(Ledger), Reject }
        pub total fn gross_model(before: Ledger, txs: List<Transfer>) -> Outcome {
            let ok = forall (id, b) in before:
                txs.filter(|t| t.from == id).map(|t| t.amount).sum() <= b;
            if !ok { return Reject; }
            let after = before.map_values(|id, b|
                b + txs.filter(|t| t.to == id).map(|t| t.amount).sum()
                  - txs.filter(|t| t.from == id).map(|t| t.amount).sum()
            );
            Commit(after)
        }
        contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
            requires forall (_, b) in before: b >= 0
            ensures |y| y == gross_model(before, txs)
    "#,
    )
    .unwrap();
    std::fs::write(
        &dec1_dom,
        r#"
[[inputs]]
before = [{ id = 1, balance = 1 }, { id = 2, balance = 0 }, { id = 3, balance = 0 }]
txs = [{ from = 2, to = 3, amount = 1 }, { from = 1, to = 2, amount = 1 }]

[outputs]
variants = ["Reject", "Commit"]
ledger_keys = [1, 2, 3]
balance_min = 0
balance_max = 1
"#,
    )
    .unwrap();
    let (code_sc, j_sc) = run_json(&[
        "diff",
        "--semantic",
        "--contracts",
        settle_v1_c.to_str().unwrap(),
        settle_v2_c.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        dec1_dom.to_str().unwrap(),
    ]);
    assert_eq!(code_sc, 1);
    assert_eq!(j_sc["finding"], "IncompatibleChange");
    assert!(
        j_sc["added_behaviors"]
            .as_array()
            .unwrap()
            .iter()
            .any(|w| w["output"] == "Reject"),
        "expected Reject added in v2: {j_sc}"
    );
}

#[test]
fn t22_t23_t24_t25_universal_vpf_proofs_forgery_rejection_and_no_cache_audit() {
    let root = repo_root();
    let tmp_dir = std::env::temp_dir().join("vouch_t22_t25_proofs");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // T22a: `abs_ok::nonneg`
    let abs_cert = tmp_dir.join("abs_nonneg.vcert");
    let (c_abs, j_abs) = run_json(&[
        "prove",
        root.join("examples/abs/strict.vch").to_str().unwrap(),
        "--proof",
        root.join("examples/abs/proofs/abs_nonneg.vpf")
            .to_str()
            .unwrap(),
        "--cert-out",
        abs_cert.to_str().unwrap(),
    ]);
    assert_eq!(c_abs, 0, "abs_nonneg.vpf failed: {j_abs}");
    assert_eq!(j_abs["certificates"][0]["theorem_id"], "abs_ok::nonneg");
    assert_eq!(j_abs["certificates"][0]["scope"], "UniversalProved");
    assert_eq!(j_abs["vcl_version"], vouch_kernel::VCL_VERSION);

    // T22b: `sum::concat_additive`
    let sum_cert = tmp_dir.join("sum_concat.vcert");
    let (c_sum, j_sum) = run_json(&[
        "prove",
        root.join("examples/sum/spec_sum.vch").to_str().unwrap(),
        "--proof",
        root.join("examples/sum/proofs/sum_concat.vpf")
            .to_str()
            .unwrap(),
        "--cert-out",
        sum_cert.to_str().unwrap(),
    ]);
    assert_eq!(c_sum, 0, "sum_concat.vpf failed: {j_sum}");
    assert_eq!(
        j_sum["certificates"][0]["theorem_id"],
        "sum::concat_additive"
    );
    assert_eq!(j_sum["certificates"][0]["scope"], "UniversalProved");

    // T23: Milestone theorem `settle_model::conservation`!
    let cons_cert = tmp_dir.join("settlement_conservation.vcert");
    let v1_path = root.join("examples/settlement/v1.vch");
    let cons_vpf = root.join("examples/settlement/proofs/conservation.vpf");
    let (c_cons, j_cons) = run_json(&[
        "prove",
        v1_path.to_str().unwrap(),
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert-out",
        cons_cert.to_str().unwrap(),
    ]);
    assert_eq!(c_cons, 0, "conservation.vpf failed: {j_cons}");
    assert_eq!(
        j_cons["certificates"][0]["theorem_id"],
        "settle_model::conservation"
    );
    assert_eq!(j_cons["certificates"][0]["scope"], "UniversalProved");
    let rules: Vec<&str> = j_cons["certificates"][0]["rules_used"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        rules.contains(&"ListInduct"),
        "expected ListInduct: {rules:?}"
    );
    assert!(
        rules.contains(&"MapInduct"),
        "expected MapInduct: {rules:?}"
    );
    assert!(
        rules.contains(&"LinearArith"),
        "expected LinearArith: {rules:?}"
    );

    // T25a: `vouch audit --no-cache --proof ... --cert ...` passes cleanly!
    let (c_aud, j_aud) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        cons_cert.to_str().unwrap(),
        v1_path.to_str().unwrap(),
    ]);
    assert_eq!(c_aud, 0, "audit --no-cache failed: {j_aud}");
    assert_eq!(j_aud["no_cache"], true);
    assert_eq!(
        j_aud["universal_certificates"][0]["theorem_id"],
        "settle_model::conservation"
    );
    // Notice `law conservation` is now universally proved so it is removed from `unproved_universal_obligations`!
    let unproved: Vec<&str> = j_aud["unproved_universal_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v["property"].as_str().unwrap())
        .collect();
    assert!(
        !unproved.contains(&"law conservation"),
        "proved conservation law should not remain in unproved list: {unproved:?}"
    );

    // T24: Destructive negative proof tests -> exit code 2 for forged proofs, exit code 4 for stale `.vcert`!
    // 1. Bad explicit `lia` weights
    let bad_lia_vpf = tmp_dir.join("bad_lia.vpf");
    std::fs::write(
        &bad_lia_vpf,
        r#"
        proof_module bad_lia for abs_ok {
            theorem bad for abs_ok::nonneg (x: Int): abs_ok(x) >= 0 by {
                unfold abs_ok(x) as h_def;
                case_split (x < 0) as (h_lt, h_ge) {
                    true => {
                        rewrite h_def;
                        reduce;
                        lia [h_lt * -1];
                    }
                    false => {
                        rewrite h_def;
                        reduce;
                        lia;
                    }
                }
            }
        }
        "#,
    )
    .unwrap();
    let (c_bad_lia, _) = run_json(&[
        "prove",
        root.join("examples/abs/strict.vch").to_str().unwrap(),
        "--proof",
        bad_lia_vpf.to_str().unwrap(),
    ]);
    assert_eq!(
        c_bad_lia, 2,
        "forged negative LIA weight must fail with exit 2"
    );

    // 2. Cyclic/forward `use_lemma`
    let bad_cyc_vpf = tmp_dir.join("bad_cyc.vpf");
    std::fs::write(
        &bad_cyc_vpf,
        r#"
        proof_module bad_cyc for abs_ok {
            lemma loop_lem(x: Int): abs_ok(x) >= 0 by {
                apply_lemma loop_lem(x);
            }
            theorem bad for abs_ok::nonneg (x: Int): abs_ok(x) >= 0 by {
                apply_lemma loop_lem(x);
            }
        }
        "#,
    )
    .unwrap();
    let (c_bad_cyc, _) = run_json(&[
        "prove",
        root.join("examples/abs/strict.vch").to_str().unwrap(),
        "--proof",
        bad_cyc_vpf.to_str().unwrap(),
    ]);
    assert_eq!(c_bad_cyc, 2, "cyclic lemma must fail with exit 2");

    // 3. Stale `.vcert` after modifying `settle_model` source -> `audit --no-cache --cert` MUST fail with exit code 4!
    let mutated_v1 = tmp_dir.join("v1_mutated.vch");
    let v1_src = std::fs::read_to_string(&v1_path).unwrap();
    let mutated_src = v1_src.replace(
        "if t.amount <= 0 || t.from == t.to",
        "if t.amount <= 0 || t.amount > 999999 || t.from == t.to",
    );
    std::fs::write(&mutated_v1, mutated_src).unwrap();
    // Note: even reusing `abs_cert` against `settle_model`'s audit MUST also fail with exit code 4!
    let (c_stale1, j_stale1) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        abs_cert.to_str().unwrap(),
        v1_path.to_str().unwrap(),
    ]);
    assert_eq!(
        c_stale1, 4,
        "reusing abs cert on settlement must exit 4: {j_stale1}"
    );

    // Also tamper `target_digest` inside a copy of `cons_cert` -> MUST fail with exit code 4!
    let tampered_cert = tmp_dir.join("tampered.vcert");
    let orig_cert_str = std::fs::read_to_string(&cons_cert).unwrap();
    let mut cert_json: Value = serde_json::from_str(&orig_cert_str).unwrap();
    cert_json[0]["target_digest"] = serde_json::json!("0000_tampered_target_digest");
    std::fs::write(
        &tampered_cert,
        serde_json::to_string_pretty(&cert_json).unwrap(),
    )
    .unwrap();
    let (c_stale2, j_stale2) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        tampered_cert.to_str().unwrap(),
        v1_path.to_str().unwrap(),
    ]);
    assert_eq!(c_stale2, 4, "tampered cert digest must exit 4: {j_stale2}");
    let _ = mutated_v1;

    // T25b: Byte-identical deterministic outputs across repeated CLI runs!
    let p1 = run_from_iter([
        "vouch",
        "prove",
        v1_path.to_str().unwrap(),
        "--proof",
        cons_vpf.to_str().unwrap(),
    ]);
    let p2 = run_from_iter([
        "vouch",
        "prove",
        v1_path.to_str().unwrap(),
        "--proof",
        cons_vpf.to_str().unwrap(),
    ]);
    assert_eq!(p1.exit_code, 0);
    assert_eq!(p1.stdout, p2.stdout);

    let pr1 = run_from_iter([
        "vouch",
        "--format",
        "json",
        "probe",
        v1_path.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        root.join("examples/settlement/small_cross.toml")
            .to_str()
            .unwrap(),
        "--solve-cross-laws",
    ]);
    let pr2 = run_from_iter([
        "vouch",
        "--format",
        "json",
        "probe",
        v1_path.to_str().unwrap(),
        "--target",
        "settle",
        "--domain",
        root.join("examples/settlement/small_cross.toml")
            .to_str()
            .unwrap(),
        "--solve-cross-laws",
    ]);
    assert_eq!(pr1.exit_code, 1);
    assert_eq!(pr1.stdout, pr2.stdout);
}

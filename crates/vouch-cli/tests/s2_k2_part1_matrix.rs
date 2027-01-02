//! End-to-end acceptance matrix for S2.1 / K2.0 (T51–T62).
//! See `docs/s2-k2-part1-implementation-plan.md`.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::compile_and_run_rust_harness;
use vouch_rt::{CowStage, DeltaMap, Int};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vouch_s2_k2_{tag}_{}_{}", std::process::id(), id));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> String {
        self.0.join(name).to_string_lossy().into_owned()
    }

    fn write(&self, name: &str, content: &str) -> String {
        let p = self.0.join(name);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&p, content).unwrap();
        p.to_string_lossy().into_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn workspace_root() -> PathBuf {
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
    let val: Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON output (exit={}): {e}\nstdout={}\nstderr={}",
            out.exit_code, out.stdout, out.stderr
        )
    });
    (out.exit_code, val)
}

#[test]
fn t51_delta_map_and_cow_stage_isolation_and_scale() {
    // 1. Scale check: N = 10,000 accounts, M = 10 transfers touching at most 20 keys.
    let mut ledger: BTreeMap<u64, Int> = (0u64..10_000).map(|k| (k, Int::from(1_000))).collect();
    let original_snapshot = ledger.clone();

    // Dirty rollback check via equals_base() without touching `ledger`.
    {
        let mut dm = DeltaMap::new(&ledger);
        for i in 0u64..10 {
            let from = i * 2;
            let to = i * 2 + 1;
            let fb = dm.get(&from).unwrap();
            let tb = dm.get(&to).unwrap();
            dm.set(from, fb - Int::from(10));
            dm.set(to, tb + Int::from(10));
        }
        assert!(dm.touched_keys() <= 20, "touched={}", dm.touched_keys());
        assert!(!dm.equals_base(), "dirty overlay must fail equals_base");

        // Restoring every touched key makes equals_base() return true in O(M log N).
        for i in 0u64..10 {
            dm.set(i * 2, Int::from(1_000));
            dm.set(i * 2 + 1, Int::from(1_000));
        }
        assert!(
            dm.equals_base(),
            "restored overlay must satisfy equals_base"
        );
    }
    assert_eq!(ledger, original_snapshot, "base ledger remained untouched");

    // Atomic commit via into_patch().apply_to(&mut ledger).
    let patch = {
        let mut dm = DeltaMap::new(&ledger);
        for i in 0u64..10 {
            let from = i * 2;
            let to = i * 2 + 1;
            let fb = dm.get(&from).unwrap();
            let tb = dm.get(&to).unwrap();
            dm.set(from, fb - Int::from(7));
            dm.set(to, tb + Int::from(7));
        }
        assert_eq!(dm.touched_keys(), 20);
        dm.into_patch()
    };
    patch.apply_to(&mut ledger);
    assert_eq!(ledger.get(&0), Some(&Int::from(993)));
    assert_eq!(ledger.get(&1), Some(&Int::from(1_007)));
    assert_eq!(ledger.get(&9_999), Some(&Int::from(1_000)));

    // 2. CowStage lazy copy-on-write and write-then-restore.
    let mut xs = vec![Int::from(1), Int::from(2), Int::from(3)];
    let cow_patch = {
        let mut stage = CowStage::new(&xs);
        assert!(!stage.is_modified());
        assert!(stage.equals_base());
        stage.as_mut().push(Int::from(4));
        assert!(stage.is_modified());
        assert!(!stage.equals_base());
        stage.as_mut().pop();
        assert!(stage.equals_base());
        stage.as_mut().push(Int::from(9));
        stage.into_patch()
    };
    assert_eq!(xs.len(), 3, "base vec untouched until apply_to");
    cow_patch.apply_to(&mut xs);
    assert_eq!(
        xs,
        vec![Int::from(1), Int::from(2), Int::from(3), Int::from(9)]
    );
}

#[test]
fn t52_verify_attribute_static_rejections_e0216() {
    let tmp = Scratch::new("t52");
    let cases: &[(&str, &str)] = &[
        (
            "missing_fallback",
            r#"
            contract c(x: Int) -> Int
            total fn w(x: Int, y: Int) -> bool { y == x }
            @verify(witness = w)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "missing_witness",
            r#"
            contract c(x: Int) -> Int
            total fn fb(x: Int) -> Int implements c { x }
            @verify(fallback = fb)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "non_total_witness",
            r#"
            contract c(x: Int) -> Int
            fn w(x: Int, y: Int) -> bool { y == x }
            total fn fb(x: Int) -> Int implements c { x }
            @verify(witness = w, fallback = fb)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "witness_with_inout",
            r#"
            contract c(x: Int) -> Int
            total fn w(inout x: Int, y: Int) -> bool { x == y }
            total fn fb(x: Int) -> Int implements c { x }
            @verify(witness = w, fallback = fb)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "witness_sig_mismatch",
            r#"
            contract c(x: Int) -> Int
            total fn w(x: Int) -> bool { x >= 0 }
            total fn fb(x: Int) -> Int implements c { x }
            @verify(witness = w, fallback = fb)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "fallback_wrong_contract",
            r#"
            contract c1(x: Int) -> Int
            contract c2(x: Int) -> Int
            total fn w(x: Int, y: Int) -> bool { y == x }
            total fn fb(x: Int) -> Int implements c2 { x }
            @verify(witness = w, fallback = fb)
            total fn f(x: Int) -> Int implements c1 { x }
            "#,
        ),
        (
            "direct_self_fallback",
            r#"
            contract c(x: Int) -> Int
            total fn w(x: Int, y: Int) -> bool { y == x }
            @verify(witness = w, fallback = f)
            total fn f(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "indirect_fallback_cycle",
            r#"
            contract c(x: Int) -> Int
            total fn w(x: Int, y: Int) -> bool { y == x }
            @verify(witness = w, fallback = g)
            total fn f(x: Int) -> Int implements c { x }
            @verify(witness = w, fallback = f)
            total fn g(x: Int) -> Int implements c { x }
            "#,
        ),
        (
            "verify_on_helper_fn",
            r#"
            contract c(x: Int) -> Int
            total fn w(x: Int, y: Int) -> bool { y == x }
            total fn fb(x: Int) -> Int implements c { x }
            @verify(witness = w, fallback = fb)
            total fn helper(x: Int) -> Int { x }
            "#,
        ),
    ];

    for (name, src) in cases {
        let p = tmp.write(&format!("{name}.vch"), src);
        let (code, j) = run_json(&["check", &p, "--target", "f"]);
        assert_eq!(code, 2, "{name}: expected exit 2, got {j}");
        let diags = j["diagnostics"].as_array().expect("diagnostics array");
        assert!(
            diags.iter().any(|d| d["code"] == "E0216"),
            "{name}: expected E0216 diagnostic, got {j}"
        );
    }
}

#[test]
fn t53_settle_batch_guarded_delta_overlay_and_bare_no_rollback() {
    let root = workspace_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let verified = root.join("examples/settlement/verified.vch");

    let (code, j) = run_json(&[
        "codegen",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        verified.to_str().unwrap(),
        "--target",
        "rust",
    ]);
    assert_eq!(code, 0, "codegen failed: {j}");
    assert_eq!(j["vir_version"], "vir-s3-v0");
    assert_eq!(j["wrappers"], serde_json::json!(["settle_batch_guarded"]));
    let generated_src = j["source"].as_str().unwrap();

    let harness = r#"
use std::collections::BTreeMap;
use vouch_gen::*;
use vouch_rt::*;

fn make_ledger(entries: &[(u64, i64)]) -> BTreeMap<u64, Int> {
    entries.iter().map(|&(k, v)| (k, int(v))).collect()
}

fn main() {
    // DEC-001: Commit(0, 0, 1) -> CandidateAccepted
    let mut l1 = make_ledger(&[(1, 1), (2, 0), (3, 0)]);
    let txs1 = vec![
        Transfer { from: 2, to: 3, amount: int(1) },
        Transfer { from: 1, to: 2, amount: int(1) },
    ];
    let mut obs1 = RecordingObserver::new();
    let st1 = settle_batch_guarded_checked(&mut l1, &txs1, &mut obs1).expect("DEC-001 must succeed");
    assert_eq!(st1, Status::Committed);
    assert_eq!(l1, make_ledger(&[(1, 0), (2, 0), (3, 1)]));
    assert_eq!(obs1.events().len(), 1);
    assert!(matches!(
        obs1.events()[0],
        WitnessEvent::CandidateAccepted { candidate: "settle_batch_guarded", touched_keys } if touched_keys <= 3
    ));

    // DEC-003: Self-transfer after valid prefix!
    // 1) Guarded candidate MUST catch AdapterOkFailed, record original failure, fall back to
    //    `settle_batch`, and keep caller ledger untouched (1, 0)!
    let mut l3_guarded = make_ledger(&[(1, 1), (2, 0)]);
    let txs3 = vec![
        Transfer { from: 1, to: 2, amount: int(1) },
        Transfer { from: 1, to: 1, amount: int(1) },
    ];
    let mut obs3 = RecordingObserver::new();
    let st3 = settle_batch_guarded_checked(&mut l3_guarded, &txs3, &mut obs3).expect("fallback succeeds");
    assert_eq!(st3, Status::Rejected);
    assert_eq!(l3_guarded, make_ledger(&[(1, 1), (2, 0)]), "guarded ledger must remain untouched");
    assert_eq!(obs3.events().len(), 2);
    assert!(matches!(
        obs3.events()[0],
        WitnessEvent::CandidateFailed {
            candidate: "settle_batch_guarded",
            reason: WitnessFailureReason::AdapterOkFailed,
            ..
        }
    ));
    assert!(matches!(
        obs3.events()[1],
        WitnessEvent::FallbackSucceeded {
            candidate: "settle_batch_guarded",
            fallback: "settle_batch",
            ..
        }
    ));

    // 2) Bare `settle_batch_no_rollback` (unannotated) MUST still corrupt the ledger faithfully!
    let mut l3_bare = make_ledger(&[(1, 1), (2, 0)]);
    let st3_bare = settle_batch_no_rollback(&mut l3_bare, &txs3);
    assert_eq!(st3_bare, Status::Rejected);
    assert_eq!(l3_bare, make_ledger(&[(1, 0), (2, 1)]), "bare unannotated candidate must stay unwrapped");
    println!("T53_OK");
}
"#;
    let out = compile_and_run_rust_harness(generated_src, harness)
        .unwrap_or_else(|e| panic!("T53 rustc compile/run failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T53_OK"), "stdout={}", out.stdout);
}

#[test]
fn t54_double_failure_publishes_no_unverified_state() {
    let tmp = Scratch::new("t54");
    let src = r#"
        pub type Ledger = Map<u64, Int>
        pub enum Outcome { Commit(Ledger), Reject }
        pub enum Status { Committed, Rejected }

        contract c(before: Ledger) -> Outcome
        pub total fn always_reject_witness(before: Ledger, out: Outcome) -> bool {
            match out {
                Outcome::Reject => true,
                Outcome::Commit(_) => false,
            }
        }
        pub total fn bad_fallback(inout ledger: Ledger) -> Status
            implements c(old(ledger)) via |st| {
                Status::Committed => Commit(ledger),
                Status::Rejected => Reject,
            }
        {
            ledger.set(1u64, 999);
            Status::Rejected
        }
        @verify(witness = always_reject_witness, fallback = bad_fallback)
        pub total fn bad_candidate(inout ledger: Ledger) -> Status
            implements c(old(ledger)) via |st| {
                Status::Committed => Commit(ledger),
                Status::Rejected => Reject,
            }
        {
            ledger.set(1u64, 777);
            Status::Committed
        }
    "#;
    let p = tmp.write("double_fail.vch", src);
    let (code, j) = run_json(&["codegen", &p, "--target", "rust"]);
    assert_eq!(code, 0, "{j}");
    let generated_src = j["source"].as_str().unwrap();

    let harness = r#"
use std::collections::BTreeMap;
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut ledger: BTreeMap<u64, Int> = [(1u64, int(10))].into_iter().collect();
    let orig = ledger.clone();
    let mut obs = RecordingObserver::new();
    let res = bad_candidate_checked(&mut ledger, &mut obs);
    assert!(res.is_err(), "double failure must return Err(WitnessRuntimeError)");
    assert_eq!(ledger, orig, "caller ledger MUST remain byte-for-byte untouched after double failure");
    assert_eq!(obs.events().len(), 2);
    assert!(matches!(
        obs.events()[0],
        WitnessEvent::CandidateFailed {
            candidate: "bad_candidate",
            reason: WitnessFailureReason::WitnessRejected,
            ..
        }
    ));
    assert!(matches!(
        obs.events()[1],
        WitnessEvent::FallbackFailed {
            candidate: "bad_candidate",
            fallback: "bad_fallback",
            reason: WitnessFailureReason::AdapterOkFailed,
        }
    ));
    println!("T54_OK");
}
"#;
    let out = compile_and_run_rust_harness(generated_src, harness)
        .unwrap_or_else(|e| panic!("T54 rustc compile/run failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T54_OK"), "stdout={}", out.stdout);
}

#[test]
fn t55_expect_where_multi_solution_and_t47_anti_self_reference() {
    let root = workspace_root();
    let v1 = root.join("examples/plan/v1.vch");
    let cands = root.join("examples/plan/candidates.vch");

    // 1. Both `plan_canonical` and `plan_alt` produce distinct valid plans and pass `check --kernel` & `audit`.
    let (c1, j1) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--target",
        "plan_canonical",
        "--kernel",
    ]);
    let (c2, j2) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--target",
        "plan_alt",
        "--kernel",
    ]);
    assert_eq!(c1, 0, "plan_canonical failed: {j1}");
    assert_eq!(c2, 0, "plan_alt failed: {j2}");
    for report in [&j1, &j2] {
        assert_eq!(
            report["decision_verifications"].as_array().unwrap().len(),
            3
        );
        assert_eq!(report["kernel_certificates"].as_array().unwrap().len(), 3);
    }
    let r1 = j1["decision_verifications"][0]["sir_result"]
        .as_str()
        .unwrap();
    let r2 = j2["decision_verifications"][0]["sir_result"]
        .as_str()
        .unwrap();
    assert_ne!(
        r1, r2,
        "multi-solution candidates should return distinct valid plans"
    );

    let (ca1, ja1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_canonical",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(ca1, 0, "{ja1}");
    assert_eq!(ja1["closed_goals"][0]["status"], "ProvedClosedEvalPred");

    // 2. T47 anti-self-reference ban MUST also reject `expect_where` predicates referencing `g`
    //    either directly or transitively through a lifted `map` callback!
    let tmp = Scratch::new("t55_t47");
    for pred in ["y == g(1)", "y == [1].map(|i| g(i)).sum()"] {
        let src = format!(
            r#"
            contract demo(x: Int) -> Int
            total fn g(x: Int) -> Int implements demo {{ x + 3 }}
            decision DEC_SELF for demo@v1 {{
                input: (1),
                expect_where: |y| {pred},
                rationale: "tautological self-reference in expect_where",
            }}
        "#
        );
        let p = tmp.write("self_ref.vch", &src);
        let (dual, check) = run_json(&["check", &p, "--target", "g", "--kernel"]);
        let (audit, rep) = run_json(&["audit", "--no-cache", "--show", "g", &p]);
        assert!(
            matches!(dual, 2 | 4)
                && check["kernel_certificates"]
                    .as_array()
                    .is_none_or(Vec::is_empty),
            "pred={pred}: expected rejection with zero certs, exit={dual}, check={check}"
        );
        let status = &rep["closed_goals"][0]["status"];
        assert!(
            matches!(audit, 2 | 4) || status == "Failed",
            "pred={pred}: audit must not certify self-referential expect_where: exit={audit}, rep={rep}"
        );
    }
}

#[test]
fn t56_plan_buggy_overdraft_raw_falsified_and_wrapper_recovers() {
    let root = workspace_root();
    let v1 = root.join("examples/plan/v1.vch");
    let cands = root.join("examples/plan/candidates.vch");

    // 1. Raw `check` catches the overdraft immediately.
    let (code_chk, j_chk) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--target",
        "plan_buggy_overdraft",
    ]);
    assert_eq!(code_chk, 1, "raw check must falsify overdraft: {j_chk}");
    assert_eq!(j_chk["finding"], "Falsified");

    // 2. Generated Rust wrapper catches overdraft via `plan_witness`/`executes_to` and falls back to `plan_canonical`.
    let (code_cg, j_cg) = run_json(&[
        "codegen",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--target",
        "rust",
    ]);
    assert_eq!(code_cg, 0, "{j_cg}");
    assert_eq!(
        j_cg["wrappers"],
        serde_json::json!(["plan_buggy_overdraft"])
    );
    let generated_src = j_cg["source"].as_str().unwrap();

    let harness = r#"
use std::collections::BTreeMap;
use vouch_gen::*;
use vouch_rt::*;

fn make_ledger(entries: &[(u64, i64)]) -> BTreeMap<u64, Int> {
    entries.iter().map(|&(k, v)| (k, int(v))).collect()
}

fn main() {
    let before = make_ledger(&[(1, 100), (2, 50), (3, 0), (4, 0)]);
    let target = make_ledger(&[(1, 0), (2, 0), (3, 80), (4, 70)]);
    let mut obs = RecordingObserver::new();
    let steps = plan_buggy_overdraft_checked(&before, &target, &mut obs).expect("fallback recovers");
    assert!(executes_to(&before, &steps, &target), "returned plan must satisfy executes_to");
    assert_eq!(steps.len(), 3);
    assert_eq!(obs.events().len(), 2);
    assert!(matches!(
        obs.events()[0],
        WitnessEvent::CandidateFailed {
            candidate: "plan_buggy_overdraft",
            reason: WitnessFailureReason::WitnessRejected,
            ..
        }
    ));
    assert!(matches!(
        obs.events()[1],
        WitnessEvent::FallbackSucceeded {
            candidate: "plan_buggy_overdraft",
            fallback: "plan_canonical",
            ..
        }
    ));
    // Verify alternate valid planner returns a distinct valid plan.
    let alt_steps = plan_alt(&before, &target);
    assert!(executes_to(&before, &alt_steps, &target));
    assert_ne!(steps, alt_steps);
    println!("T56_OK");
}
"#;
    let out = compile_and_run_rust_harness(generated_src, harness)
        .unwrap_or_else(|e| panic!("T56 rustc compile/run failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T56_OK"), "stdout={}", out.stdout);
}

#[test]
fn t57_t59_checker_soundness_proof_runtime_checked_grading_and_anti_spoofing() {
    let tmp = Scratch::new("t57_t59");
    let root = workspace_root();
    let v1 = root.join("examples/plan/v1.vch");
    let cands = root.join("examples/plan/candidates.vch");
    let proof = root.join("examples/plan/proofs/checker_soundness.vpf");
    let cert_path = tmp.path("plan_cs.vcert");

    // 1. Before proof: audit reports `RuntimeChecked (UnprovedChecker)`.
    let (ca0, ja0) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(ca0, 0, "{ja0}");
    assert_eq!(ja0["verify_policy"]["witness"], "plan_witness");
    assert_eq!(ja0["verify_policy"]["fallback"], "plan_canonical");
    assert_eq!(
        ja0["runtime_checked_obligations"][0]["status"],
        "RuntimeChecked (UnprovedChecker)"
    );

    // 2. Prove CheckerSoundness -> vcl-k3-v0 certificate.
    let (cp, jp) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--proof",
        proof.to_str().unwrap(),
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "prove failed: {jp}");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k3-v0");
    assert_eq!(jp["certificates"][0]["property_kind"], "CheckerSoundness");
    assert_eq!(
        jp["certificates"][0]["obligation_id"]["property_kind"],
        "CheckerSoundness"
    );

    // 3. With valid cert: audit upgrades to `RuntimeChecked (ProvedChecker)`.
    let (ca1, ja1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--proof",
        proof.to_str().unwrap(),
        "--cert",
        &cert_path,
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(ca1, 0, "{ja1}");
    assert_eq!(
        ja1["runtime_checked_obligations"][0]["status"],
        "RuntimeChecked (ProvedChecker)"
    );
    assert_eq!(ja1["verified_cert_file"], cert_path);

    // 4. Anti-spoofing: mutating `plan_witness` to return `true` invalidates the old cert (exit 4)
    //    AND causes re-proving with the original `.vpf` to fail (exit 2).
    let mutated_v1 = fs::read_to_string(&v1)
        .unwrap()
        .replace(
            "pub total fn plan_witness(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool {\n    executes_to(before, steps, target)\n}",
            "pub total fn plan_witness(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool {\n    true\n}",
        );
    let mutated_v1_path = tmp.write("v1_bogus.vch", &mutated_v1);
    let (c_stale, j_stale) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--proof",
        proof.to_str().unwrap(),
        "--cert",
        &cert_path,
        &mutated_v1_path,
        cands.to_str().unwrap(),
    ]);
    assert_eq!(
        c_stale, 4,
        "mutated witness reusing old cert must exit 4: {j_stale}"
    );

    let (c_bogus_prove, j_bogus_prove) = run_json(&[
        "prove",
        &mutated_v1_path,
        cands.to_str().unwrap(),
        "--proof",
        proof.to_str().unwrap(),
    ]);
    assert_eq!(
        c_bogus_prove, 2,
        "bogus always_true witness must not prove CheckerSoundness: {j_bogus_prove}"
    );
}

#[test]
fn t58_adapter_ok_ensures_cross_input_and_via_law_obligations() {
    let root = workspace_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let verified = root.join("examples/settlement/verified.vch");

    // 1. `settle_model` now generates real `ProofObligation`s for ALL 4 laws including
    //    cross-input `swap_neighbors` and `split_two` (no longer UnsupportedUniversalObligation!).
    let (c_m, j_m) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "settle_model",
        v1.to_str().unwrap(),
    ]);
    assert_eq!(c_m, 0, "{j_m}");
    let m_obs: Vec<&str> = j_m["source_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| o["obligation_id"].as_str().unwrap())
        .collect();
    assert!(
        m_obs
            .iter()
            .any(|s| s.contains("law:settle/conservation@settle_model")),
        "{m_obs:?}"
    );
    assert!(
        m_obs
            .iter()
            .any(|s| s.contains("law:settle/empty_batch@settle_model")),
        "{m_obs:?}"
    );
    assert!(
        m_obs
            .iter()
            .any(|s| s.contains("law:settle/swap_neighbors@settle_model")),
        "{m_obs:?}"
    );
    assert!(
        m_obs
            .iter()
            .any(|s| s.contains("law:settle/split_two@settle_model")),
        "{m_obs:?}"
    );

    // 2. `settle_batch_guarded` (`via` + `@verify`) generates `AdapterOk`, `via` `ContractLaw`s,
    //    and `CheckerSoundness` obligations, plus `delta_overlay` RuntimeChecked ledger.
    let (c_g, j_g) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "settle_batch_guarded",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        verified.to_str().unwrap(),
    ]);
    assert_eq!(c_g, 0, "{j_g}");
    let g_obs: Vec<&str> = j_g["source_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| o["obligation_id"].as_str().unwrap())
        .collect();
    assert!(
        g_obs.iter().any(|s| s.starts_with("adapter_ok:settle")),
        "{g_obs:?}"
    );
    assert!(
        g_obs
            .iter()
            .any(|s| s.contains("law:settle/conservation@settle_batch_guarded")),
        "{g_obs:?}"
    );
    assert!(
        g_obs
            .iter()
            .any(|s| s.contains("checker_soundness:settle/conservation@settle_batch_guarded")),
        "{g_obs:?}"
    );
    assert_eq!(j_g["verify_policy"]["isolation"], "delta_overlay");
    assert_eq!(j_g["verify_policy"]["has_via_adapter_ok"], true);
    let exec_deps: Vec<&str> = j_g["execution_dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d.as_str().unwrap())
        .collect();
    assert!(
        exec_deps.iter().any(|d| d.contains("DeltaMap")),
        "{exec_deps:?}"
    );
}

#[test]
fn t60_legacy_vcl_k1_v2_cert_rejected_without_silent_upgrade() {
    let tmp = Scratch::new("t60");
    let root = workspace_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let cons_vpf = root.join("examples/settlement/proofs/conservation.vpf");
    let cert_path = tmp.path("k20_cons.vcert");

    // 1. Fresh prove emits `vcl-k3-v0` and passes `audit --no-cache --cert`.
    let (cp, jp) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "{jp}");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k3-v0");

    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        &cert_path,
        v1.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "{ja}");

    // 2. Downgrading the cert's `vcl_version` to legacy `vcl-k1-v2`, `vcl-k2-v1`, or `vcl-k2-v2` MUST exit 4!
    let cert_raw = fs::read_to_string(&cert_path).unwrap();
    for legacy_ver in ["vcl-k1-v2", "vcl-k2-v1", "vcl-k2-v2"] {
        let legacy_raw = cert_raw.replace("vcl-k3-v0", legacy_ver);
        assert_ne!(legacy_raw, cert_raw);
        let legacy_path = tmp.write(&format!("legacy_{legacy_ver}.vcert"), &legacy_raw);

        let (cl, jl) = run_json(&[
            "audit",
            "--no-cache",
            "--proof",
            cons_vpf.to_str().unwrap(),
            "--cert",
            &legacy_path,
            v1.to_str().unwrap(),
        ]);
        assert_eq!(cl, 4, "legacy {legacy_ver} cert must exit 4: {jl}");
        let reason = jl["reason"].as_str().unwrap_or("");
        assert!(
            reason.contains(legacy_ver) && reason.contains("vcl-k3-v0"),
            "expected version mismatch message for {legacy_ver}, got: {reason}"
        );
    }
}

#[test]
fn t61_t62_l1_intra_procedural_path_witness_positive_and_invalidation() {
    let tmp = Scratch::new("t61_t62");

    let base_defs = r#"
        pub total fn is_sorted(xs: List<Int>) -> bool {
            let mut prev_opt: Option<Int> = None;
            for x in xs {
                match prev_opt {
                    Some(prev) if prev > x => return false,
                    _ => { prev_opt = Some(x); }
                }
            }
            true
        }

        pub total fn nonempty(xs: List<Int>) -> bool {
            xs.len() > 0
        }

        pub total fn guarded_head(xs: List<Int>) -> Int
            requires is_sorted(xs) && nonempty(xs)
        {
            match xs.get(0) {
                Some(v) => v,
                None => 0,
            }
        }
    "#;

    // T61: Positive L1 path witnesses via separate early-return guards AND `match bool`.
    let positive_src = format!(
        r#"{base_defs}
        contract demo(xs: List<Int>) -> Option<Int>

        pub total fn checked_first(xs: List<Int>) -> Option<Int> implements demo {{
            if !is_sorted(xs) {{
                return None;
            }}
            if !nonempty(xs) {{
                return None;
            }}
            Some(guarded_head(xs))
        }}

        pub total fn checked_match(xs: List<Int>) -> Option<Int> implements demo {{
            match is_sorted(xs) {{
                true => match nonempty(xs) {{
                    true => Some(guarded_head(xs)),
                    false => None,
                }},
                false => None,
            }}
        }}

        decision DEC_SORTED for demo@v1 {{
            input: ([1, 2, 3]),
            expect: Some(1),
            rationale: "sorted non-empty list passes both path witnesses",
        }}
        decision DEC_UNSORTED for demo@v1 {{
            input: ([3, 1, 2]),
            expect: None,
            rationale: "unsorted list exits early before calling guarded_head",
        }}
    "#
    );
    let pos_path = tmp.write("l1_pos.vch", &positive_src);
    for target in ["checked_first", "checked_match"] {
        let (code, j) = run_json(&["check", &pos_path, "--target", target, "--kernel"]);
        assert_eq!(code, 0, "T61 {target} must admit & verify: {j}");
        assert_eq!(j["kernel_certificates"].as_array().unwrap().len(), 2);
    }

    // T62a: Mutation (`xs.push(0)`) after `is_sorted(xs)` guard MUST invalidate the witness!
    let mutated_src = format!(
        r#"{base_defs}
        pub total fn bad_mutated(xs: List<Int>) -> Option<Int> {{
            let mut ys = xs;
            if !is_sorted(ys) {{
                return None;
            }}
            if !nonempty(ys) {{
                return None;
            }}
            ys.push(0);
            Some(guarded_head(ys))
        }}
    "#
    );
    let mut_path = tmp.write("l1_mut.vch", &mutated_src);
    let (c_mut, j_mut) = run_json(&["audit", "--no-cache", "--show", "bad_mutated", &mut_path]);
    assert_eq!(
        c_mut, 2,
        "T62a: mutating list after check must invalidate witness and reject admission: {j_mut}"
    );

    // T62b: Shadowing (`let xs = [3, 1];`) after guard MUST invalidate the witness!
    let shadowed_src = format!(
        r#"{base_defs}
        pub total fn bad_shadowed(xs: List<Int>) -> Option<Int> {{
            if !is_sorted(xs) {{
                return None;
            }}
            if !nonempty(xs) {{
                return None;
            }}
            let xs = [3, 1];
            Some(guarded_head(xs))
        }}
    "#
    );
    let shad_path = tmp.write("l1_shad.vch", &shadowed_src);
    let (c_shad, j_shad) = run_json(&["audit", "--no-cache", "--show", "bad_shadowed", &shad_path]);
    assert_eq!(
        c_shad, 2,
        "T62b: shadowing variable after check must invalidate witness and reject admission: {j_shad}"
    );
}

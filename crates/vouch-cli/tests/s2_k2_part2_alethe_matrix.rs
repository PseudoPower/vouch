//! End-to-end acceptance matrix for S2.2 / K2.1 Alethe 2.0 proof reconstruction (T74–T83).
//! See `docs/s2-k2-part2-implementation-plan.md`.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_smt::check_balanced_parens;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_s2_k2_alethe_{tag}_{}_{}",
            std::process::id(),
            id
        ));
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
fn t74_abs_nonneg_alethe_end_to_end_prove_and_no_cache_audit() {
    let tmp = Scratch::new("t74");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");
    let abs_alethe = root.join("examples/abs/proofs/abs_nonneg.alethe");
    let cert_path = tmp.path("abs_alethe.vcert");

    let (cp, jp) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--alethe",
        abs_alethe.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "prove --alethe failed: {jp}");
    assert_eq!(jp["proof_source"], "alethe-reconstructed");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k2-v1");
    assert_eq!(
        jp["certificates"][0]["proof_source"],
        "alethe-reconstructed"
    );
    assert_eq!(jp["certificates"][0]["property_kind"], "ContractEnsures");
    assert!(jp["alethe_steps_reconstructed"].as_u64().unwrap() >= 12);
    let trusted_p: Vec<&str> = jp["trusted_dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        !trusted_p
            .iter()
            .any(|d| d.contains("alethe") || d.contains("cvc5")),
        "untrusted reconstructor/solver must NEVER enter trusted_dependencies: {trusted_p:?}"
    );

    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "abs_ok",
        "--alethe",
        abs_alethe.to_str().unwrap(),
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
        "--cert",
        &cert_path,
        abs_vch.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "audit --alethe --cert failed: {ja}");
    assert_eq!(ja["verified_cert_file"], cert_path);
    assert_eq!(
        ja["covered_obligations"][0]["obligation_id"],
        "ensures:abs/ensures_0@abs_ok"
    );
    let trusted_a: Vec<&str> = ja["trusted_dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        !trusted_a
            .iter()
            .any(|d| d.contains("alethe") || d.contains("cvc5")),
        "audit trusted_dependencies must exclude vouch-alethe and cvc5: {trusted_a:?}"
    );
}

#[test]
fn t75_plan_checker_soundness_alethe_upgrades_runtime_checked_ledger() {
    let tmp = Scratch::new("t75");
    let root = workspace_root();
    let v1 = root.join("examples/plan/v1.vch");
    let cands = root.join("examples/plan/candidates.vch");
    let alethe = root.join("examples/plan/proofs/checker_soundness.alethe");
    let cert_path = tmp.path("plan_alethe.vcert");

    let (cp, jp) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--alethe",
        alethe.to_str().unwrap(),
        "--target",
        "plan_buggy_overdraft",
        "--obligation",
        "checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft",
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "plan Alethe prove failed: {jp}");
    assert_eq!(jp["certificates"][0]["property_kind"], "CheckerSoundness");
    assert_eq!(
        jp["certificates"][0]["proof_source"],
        "alethe-reconstructed"
    );

    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--alethe",
        alethe.to_str().unwrap(),
        "--obligation",
        "checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft",
        "--cert",
        &cert_path,
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "plan Alethe audit failed: {ja}");
    assert_eq!(ja["verified_cert_file"], cert_path);
    assert_eq!(
        ja["runtime_checked_obligations"][0]["status"],
        "RuntimeChecked (ProvedChecker)"
    );
}

#[test]
fn t76_core_qf_uf_qf_lia_rational_farkas_antisym_totality_anchor_and_sharing() {
    let tmp = Scratch::new("t76");

    // 1. Rational Farkas (`(/ 1 2)` LCM clearing) + `la_disequality` (`IntAntisym`) + `:named` sharing
    let src = r#"
        pub total fn h(z: Int) -> Int { z + 1 }
        contract clamp_eq(a: Int, b: Int) -> Int
            requires 2 * a <= 2 * b && 2 * b <= 2 * a
            ensures |r| r == h(b)
        pub total fn impl_h(a: Int, b: Int) -> Int implements clamp_eq { h(a) }
    "#;
    let vch_path = tmp.write("uf_lia.vch", src);
    let alethe_src = r#"
        unsat
        (
          (assume a_req (and (<= (* 2 a) (* 2 b)) (<= (* 2 b) (* 2 a))))
          (assume a_neg (not (= (impl_h a b) (h b))))
          (step t_def (cl (= (impl_h a b) (h a))) :rule def_unfold)
          (step t_l1 (cl (<= (* 2 a) (* 2 b))) :rule and :premises (a_req) :args (0))
          (step t_l2 (cl (<= (* 2 b) (* 2 a))) :rule and :premises (a_req) :args (1))
          (step t_la1 (cl (not (<= (* 2 a) (* 2 b))) (<= a b)) :rule la_generic :args ((/ 1 2) 1))
          (step t_la2 (cl (not (<= (* 2 b) (* 2 a))) (<= b a)) :rule la_generic :args ((/ 1 2) 1))
          (step t_ab (cl (! (<= a b) :named @p_ab)) :rule resolution :premises (t_la1 t_l1))
          (step t_ba (cl (! (<= b a) :named @p_ba)) :rule resolution :premises (t_la2 t_l2))
          (step t_anti (cl (= a b) (not @p_ab) (not @p_ba)) :rule la_disequality)
          (step t_eq (cl (= a b)) :rule resolution :premises (t_anti t_ab t_ba))
          (step t_cong (cl (= (h a) (h b))) :rule cong :premises (t_eq))
          (step t_tr (cl (= (impl_h a b) (h b))) :rule trans :premises (t_def t_cong))
          (step t_end (cl) :rule resolution :premises (t_tr a_neg))
        )
    "#;
    let alethe_path = tmp.write("uf_lia.alethe", alethe_src);
    let (code, j) = run_json(&[
        "prove",
        &vch_path,
        "--alethe",
        &alethe_path,
        "--target",
        "impl_h",
    ]);
    assert_eq!(
        code, 0,
        "T76 UF+LIA+rational+IntAntisym+sharing failed: {j}"
    );
    let rules: Vec<&str> = j["certificates"][0]["rules_used"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(rules.contains(&"LinearArith"), "{rules:?}");
    assert!(rules.contains(&"IntAntisym"), "{rules:?}");
    assert!(rules.contains(&"Cong"), "{rules:?}");
    assert!(rules.contains(&"Trans"), "{rules:?}");
    assert!(rules.contains(&"DefUnfold"), "{rules:?}");

    // 2. `la_totality` + `anchor`/`subproof`
    let tot_src = r#"
        contract order_ok(x: Int, y: Int) -> bool
            ensures |r| r == (x <= y || y <= x)
        pub total fn always_true(x: Int, y: Int) -> bool implements order_ok { true }
    "#;
    let tot_vch = tmp.write("tot.vch", tot_src);
    let tot_alethe = tmp.write(
        "tot.alethe",
        r#"
        unsat
        (
          (assume a_neg (not (= (always_true x y) (or (<= x y) (<= y x)))))
          (step t_def (cl (= (always_true x y) true)) :rule def_unfold)
          (anchor :step t_sub)
          (assume h_not_or (not (or (<= x y) (<= y x))))
          (step s_tot (cl (<= x y) (<= y x)) :rule la_totality)
          (step s_n1 (cl (not (<= x y))) :rule not_or :premises (h_not_or) :args (0))
          (step s_n2 (cl (not (<= y x))) :rule not_or :premises (h_not_or) :args (1))
          (step s_bot (cl) :rule resolution :premises (s_tot s_n1 s_n2))
          (step t_sub (cl (not (not (or (<= x y) (<= y x))))) :rule subproof)
          (step t_dne (cl (or (<= x y) (<= y x))) :rule not_not :premises (t_sub))
          (step t_true (cl true) :rule true)
          (step t_eq_ax (cl (= (or (<= x y) (<= y x)) true) (not (or (<= x y) (<= y x))) (not true)) :rule equiv_neg1)
          (step t_eq_true (cl (= (or (<= x y) (<= y x)) true)) :rule resolution :premises (t_eq_ax t_dne t_true))
          (step t_sym (cl (= true (or (<= x y) (<= y x)))) :rule symm :premises (t_eq_true))
          (step t_tr (cl (= (always_true x y) (or (<= x y) (<= y x)))) :rule trans :premises (t_def t_sym))
          (step t_end (cl) :rule resolution :premises (t_tr a_neg))
        )
    "#,
    );
    let (c2, j2) = run_json(&[
        "prove",
        &tot_vch,
        "--alethe",
        &tot_alethe,
        "--target",
        "always_true",
    ]);
    assert_eq!(c2, 0, "T76 la_totality + anchor subproof failed: {j2}");
}

#[test]
fn t77_unsupported_rules_trust_hole_all_simplify_fail_closed_as_unknown() {
    let tmp = Scratch::new("t77");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");

    for (label, rule_stmt) in [
        ("trust", "(step t1 (cl (>= (abs_ok x) 0)) :rule trust)"),
        ("hole", "(step t1 (cl (>= (abs_ok x) 0)) :rule hole)"),
        (
            "all_simplify",
            "(step t1 (cl (>= (abs_ok x) 0)) :rule all_simplify)",
        ),
        (
            "unknown_rule",
            "(step t1 (cl (>= (abs_ok x) 0)) :rule magic_oracle_v99)",
        ),
    ] {
        let proof = format!(
            "(assume a0 (not (>= (abs_ok x) 0)))\n{rule_stmt}\n(step t2 (cl) :rule resolution :premises (t1 a0))\n"
        );
        let p = tmp.write(&format!("{label}.alethe"), &proof);
        let cert = tmp.path(&format!("{label}.vcert"));
        let (code, j) = run_json(&[
            "prove",
            abs_vch.to_str().unwrap(),
            "--alethe",
            &p,
            "--target",
            "abs_ok",
            "--obligation",
            "ensures:abs/ensures_0@abs_ok",
            "--cert-out",
            &cert,
        ]);
        assert_eq!(code, 3, "{label}: must exit 3 (Unknown), got {j}");
        assert_eq!(j["status"], "Unknown", "{label}: {j}");
        assert!(
            j["certificates"].as_array().unwrap().is_empty(),
            "{label}: must emit zero certs"
        );
        assert!(
            !PathBuf::from(&cert).exists(),
            "{label}: must not write certificate file"
        );
    }
}

#[test]
fn t78_tampered_conclusion_and_dropped_premise_rejected() {
    let tmp = Scratch::new("t78");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");
    let valid = fs::read_to_string(root.join("examples/abs/proofs/abs_nonneg.alethe")).unwrap();

    // 1. Altered step conclusion (skip directly to `(= (abs_ok x) x)` without case condition)
    let bad_concl = valid.replace(
        "(step t9 (cl (< x 0) (= (abs_ok x) x)) :rule resolution :premises (t5 t1 t3))",
        "(step t9 (cl (= (abs_ok x) x)) :rule resolution :premises (t5 t1 t3))",
    );
    assert_ne!(bad_concl, valid);
    let p1 = tmp.write("bad_concl.alethe", &bad_concl);
    let (c1, j1) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--alethe",
        &p1,
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
    ]);
    assert_eq!(c1, 2, "tampered conclusion must exit 2: {j1}");

    // 2. Dropped premise (`t10` drops `a0`)
    let dropped_prem = valid.replace(
        "(step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8 a0))",
        "(step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8))",
    );
    assert_ne!(dropped_prem, valid);
    let p2 = tmp.write("dropped_prem.alethe", &dropped_prem);
    let (c2, j2) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--alethe",
        &p2,
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
    ]);
    assert_eq!(c2, 2, "dropped premise must exit 2: {j2}");
}

#[test]
fn t79_tampered_farkas_coefficients_rejected_by_kernel() {
    let tmp = Scratch::new("t79");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");
    let valid = fs::read_to_string(root.join("examples/abs/proofs/abs_nonneg.alethe")).unwrap();

    for (label, replacement) in [
        (
            "flipped_sign",
            "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args ((- 1) 1 1))",
        ),
        (
            "wrong_multiplier",
            "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (2 1 1))",
        ),
        (
            "missing_args",
            "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic)",
        ),
    ] {
        let tampered = valid.replace(
            "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))",
            replacement,
        );
        assert_ne!(tampered, valid);
        let p = tmp.write(&format!("{label}.alethe"), &tampered);
        let (code, j) = run_json(&[
            "prove",
            abs_vch.to_str().unwrap(),
            "--alethe",
            &p,
            "--target",
            "abs_ok",
            "--obligation",
            "ensures:abs/ensures_0@abs_ok",
        ]);
        assert_eq!(code, 2, "{label}: tampered Farkas must exit 2: {j}");
    }
}

#[test]
fn t80_untrusted_assume_smuggling_rejected() {
    let tmp = Scratch::new("t80");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");

    for (label, proof) in [
        (
            "smuggle_zero_eq_one",
            r#"
            (assume a0 (not (>= (abs_ok x) 0)))
            (assume a_fake (= 0 1))
            (step t1 (cl (not (= 0 1))) :rule la_generic :args (1))
            (step t2 (cl) :rule resolution :premises (t1 a_fake))
            "#,
        ),
        (
            "smuggle_bogus_def_body",
            r#"
            (assume a0 (not (>= (abs_ok x) 0)))
            (assume a_bad (= (abs_ok x) 7))
            (step t1 (cl (not (= (abs_ok x) 7)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1))
            (step t2 (cl) :rule resolution :premises (t1 a_bad a0))
            "#,
        ),
        (
            "smuggle_conclusion_directly",
            r#"
            (assume a0 (not (>= (abs_ok x) 0)))
            (assume a_free (>= (abs_ok x) 0))
            (step t1 (cl) :rule resolution :premises (a_free a0))
            "#,
        ),
    ] {
        let p = tmp.write(&format!("{label}.alethe"), proof);
        let (code, j) = run_json(&[
            "prove",
            abs_vch.to_str().unwrap(),
            "--alethe",
            &p,
            "--target",
            "abs_ok",
            "--obligation",
            "ensures:abs/ensures_0@abs_ok",
        ]);
        assert_eq!(code, 2, "{label}: smuggled assume must exit 2: {j}");
    }
}

#[test]
fn t81_cross_obligation_policy_mutation_and_vpf_alethe_cert_swap_rejected() {
    let tmp = Scratch::new("t81");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");
    let abs_alethe = root.join("examples/abs/proofs/abs_nonneg.alethe");

    // 1. Replaying valid `ensures_0` Alethe proof against `ensures_1` MUST be rejected (exit 2).
    let (c_wrong_ob, j_wrong_ob) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--alethe",
        abs_alethe.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_1@abs_ok",
    ]);
    assert_eq!(
        c_wrong_ob, 2,
        "valid Alethe proof on wrong obligation must fail: {j_wrong_ob}"
    );

    // 2. Plan CheckerSoundness: changing `fallback = plan_canonical` -> `fallback = plan_alt`
    //    MUST invalidate an existing Alethe `.vcert` (exit 4, preserving T69!).
    let v1 = root.join("examples/plan/v1.vch");
    let cands = root.join("examples/plan/candidates.vch");
    let plan_alethe = root.join("examples/plan/proofs/checker_soundness.alethe");
    let plan_vpf = root.join("examples/plan/proofs/checker_soundness.vpf");
    let alethe_cert = tmp.path("plan_alethe.vcert");
    let vpf_cert = tmp.path("plan_vpf.vcert");

    let (cp_a, _) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--alethe",
        plan_alethe.to_str().unwrap(),
        "--target",
        "plan_buggy_overdraft",
        "--obligation",
        "checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft",
        "--cert-out",
        &alethe_cert,
    ]);
    assert_eq!(cp_a, 0);

    let (cp_v, _) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
        "--proof",
        plan_vpf.to_str().unwrap(),
        "--cert-out",
        &vpf_cert,
    ]);
    assert_eq!(cp_v, 0);

    // 2a. Policy mutation (`fallback = plan_alt`) invalidates Alethe cert (exit 4).
    let mutated_cands = fs::read_to_string(&cands).unwrap().replace(
        "@verify(witness = plan_witness, fallback = plan_canonical)",
        "@verify(witness = plan_witness, fallback = plan_alt)",
    );
    let mutated_cands_path = tmp.write("cands_mut.vch", &mutated_cands);
    let (c_pol, j_pol) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--alethe",
        plan_alethe.to_str().unwrap(),
        "--obligation",
        "checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft",
        "--cert",
        &alethe_cert,
        v1.to_str().unwrap(),
        &mutated_cands_path,
    ]);
    assert_eq!(
        c_pol, 4,
        "changing fallback must invalidate Alethe cert (exit 4): {j_pol}"
    );

    // 2b. Swapping `.vpf` cert under `--alethe` replay MUST exit 4!
    let (c_swap1, j_swap1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--alethe",
        plan_alethe.to_str().unwrap(),
        "--obligation",
        "checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft",
        "--cert",
        &vpf_cert,
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(
        c_swap1, 4,
        "vpf cert replayed under --alethe must exit 4: {j_swap1}"
    );

    // 2c. Swapping `.alethe` cert under `--proof` replay MUST exit 4!
    let (c_swap2, j_swap2) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_buggy_overdraft",
        "--proof",
        plan_vpf.to_str().unwrap(),
        "--cert",
        &alethe_cert,
        v1.to_str().unwrap(),
        cands.to_str().unwrap(),
    ]);
    assert_eq!(
        c_swap2, 4,
        "alethe cert replayed under --proof must exit 4: {j_swap2}"
    );
}

#[test]
fn t82_malformed_sexpr_cyclic_ids_and_dangling_sharing_rejected_cleanly() {
    let tmp = Scratch::new("t82");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");

    for (label, raw) in [
        ("unclosed_paren", "(assume a0 (not (>= (abs_ok x) 0))"),
        (
            "duplicate_id",
            "(assume a0 (not (>= (abs_ok x) 0)))\n(step a0 (cl) :rule refl)\n",
        ),
        (
            "forward_ref",
            "(assume a0 (not (>= (abs_ok x) 0)))\n(step t1 (cl) :rule resolution :premises (t2 a0))\n(step t2 (cl (>= (abs_ok x) 0)) :rule refl)\n",
        ),
        (
            "dangling_sharing",
            "(assume a0 (not (>= (abs_ok x) 0)))\n(step t1 (cl @p_missing) :rule refl)\n",
        ),
        (
            "unclosed_anchor",
            "(assume a0 (not (>= (abs_ok x) 0)))\n(anchor :step t_never_closed)\n(step t1 (cl (= x x)) :rule refl)\n",
        ),
    ] {
        let p = tmp.write(&format!("{label}.alethe"), raw);
        let (code, j) = run_json(&[
            "prove",
            abs_vch.to_str().unwrap(),
            "--alethe",
            &p,
            "--target",
            "abs_ok",
            "--obligation",
            "ensures:abs/ensures_0@abs_ok",
        ]);
        assert_eq!(code, 2, "{label}: malformed Alethe must exit 2: {j}");
    }
}

#[test]
fn t83_emit_smt2_balanced_and_missing_cvc5_degrades_to_unknown() {
    let tmp = Scratch::new("t83");
    let root = workspace_root();
    let abs_vch = root.join("examples/abs/strict.vch");
    let abs_alethe = root.join("examples/abs/proofs/abs_nonneg.alethe");
    let smt2_out = tmp.path("abs_nonneg.smt2");

    // 1. `--emit-smt2` exports valid, balanced SMT-LIB2 alongside offline `--alethe`.
    let (c1, j1) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--alethe",
        abs_alethe.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
        "--emit-smt2",
        &smt2_out,
    ]);
    assert_eq!(c1, 0, "{j1}");
    let smt2_text = fs::read_to_string(&smt2_out).expect("smt2 file must be written");
    assert!(
        check_balanced_parens(&smt2_text),
        "unbalanced SMT2:\n{smt2_text}"
    );
    assert!(smt2_text.contains("(check-sat)"), "{smt2_text}");
    assert!(smt2_text.contains("(get-proof)"), "{smt2_text}");

    // 2. `--solver cvc5 --solver-cmd /nonexistent/cvc5` MUST exit 3 (`Unknown`), zero certs, zero panic!
    let cert_path = tmp.path("should_not_exist.vcert");
    let (c2, j2) = run_json(&[
        "prove",
        abs_vch.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
        "--solver",
        "cvc5",
        "--solver-cmd",
        "/nonexistent/vouch_missing_cvc5_binary",
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(c2, 3, "missing cvc5 binary must exit 3 (Unknown): {j2}");
    assert_eq!(j2["status"], "Unknown");
    assert!(j2["certificates"].as_array().unwrap().is_empty());
    assert!(!PathBuf::from(&cert_path).exists());
}

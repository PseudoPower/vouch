use std::path::PathBuf;
use std::process::Command;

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
fn t01_abs_three_step_demo_and_binary_cli() {
    let root = repo_root();
    let loose = root.join("examples/abs/loose.vch");
    let strict = root.join("examples/abs/strict.vch");

    // 1.1 `vouch probe examples/abs/loose.vch --target abs --input 'x=-1' --output '0..=2'`
    let (code, j1) = run_json(&[
        "probe",
        loose.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=-1",
        "--output",
        "0..=2",
    ]);
    assert_eq!(code, 1);
    assert_eq!(j1["command"], "probe");
    assert_eq!(j1["target"], "abs");
    assert_eq!(j1["finding"], "Ambiguous");
    assert_eq!(j1["input"]["x"], -1);
    assert_eq!(j1["witnesses"], serde_json::json!([0, 1]));
    assert_eq!(j1["output_domain"], "0..=2");
    assert_eq!(j1["outputs_tried"], 2);
    assert_eq!(j1["exhausted"], false);
    assert_eq!(j1["omitted_laws"], serde_json::json!([]));

    // 1.2a `vouch probe examples/abs/strict.vch --target abs --input 'x=-16..=16' --output=-16..=16`
    let (code2, j2) = run_json(&[
        "probe",
        strict.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=-16..=16",
        "--output=-16..=16",
    ]);
    assert_eq!(code2, 0);
    assert_eq!(j2["finding"], "BoundedUnique");
    assert_eq!(j2["inputs_tried"], 33);
    assert_eq!(j2["valid_inputs"], 33);
    assert_eq!(j2["pairs_checked"], 1089);
    assert_eq!(j2["input_exhausts_type"], false);
    assert_eq!(j2["output_exhausts_type"], false);

    // Also verify human text output does NOT claim universal `Proved`
    let text_probe = run_from_iter([
        "vouch",
        "probe",
        strict.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=-16..=16",
        "--output=-16..=16",
    ]);
    assert_eq!(text_probe.exit_code, 0);
    assert!(text_probe.stdout.contains("BoundedUnique"));
    assert!(text_probe.stdout.contains("not universal Proved"));

    // 1.2b `vouch check examples/abs/strict.vch --target abs_bad --input 'x=-1'`
    let (code3, j3) = run_json(&[
        "check",
        strict.to_str().unwrap(),
        "--target",
        "abs_bad",
        "--input",
        "x=-1",
    ]);
    assert_eq!(code3, 1);
    assert_eq!(j3["finding"], "Falsified");
    assert_eq!(j3["failure"]["input"]["x"], -1);
    assert_eq!(j3["failure"]["actual_output"], -1);
    assert_eq!(j3["failure"]["condition"], "y >= 0");
    assert_eq!(j3["failure_location"]["line"], 2);

    // 1.2c `vouch check examples/abs/strict.vch --target abs_ok --input 'x=-16..=16'` (+ `--kernel`)
    let (code4, j4) = run_json(&[
        "check",
        strict.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--input",
        "x=-16..=16",
        "--kernel",
    ]);
    assert_eq!(code4, 0);
    assert_eq!(j4["finding"], "BoundedPassed");
    assert_eq!(j4["valid_calls"], 33);
    assert_eq!(j4["candidate_invocations"], 33);
    assert!(!j4["kernel_certificates"].as_array().unwrap().is_empty());

    // Verify actual compiled `vouch` binary over OS process spawning
    let bin = env!("CARGO_BIN_EXE_vouch");
    let status = Command::new(bin)
        .args([
            "probe",
            loose.to_str().unwrap(),
            "--target",
            "abs",
            "--input",
            "x=-1",
            "--output",
            "0..=2",
        ])
        .output()
        .expect("spawn vouch binary");
    assert_eq!(status.status.code(), Some(1));
    let stdout_str = String::from_utf8_lossy(&status.stdout);
    assert!(stdout_str.contains("Ambiguous"));
}

#[test]
fn t02_output_truncation_vs_contradiction_and_vacuous_requires() {
    let root = repo_root();
    let strict = root.join("examples/abs/strict.vch");
    let contra = root.join("examples/abs/contradiction_bool.vch");
    let vacuous = root.join("tests/fixtures/vacuous_requires.vch");

    // Truncated output domain `0..=0` on `x=-1` must report `NoResultInDomain` (exit 3), NOT `Infeasible`!
    let (code_trunc, j_trunc) = run_json(&[
        "probe",
        strict.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=-1",
        "--output",
        "0..=0",
    ]);
    assert_eq!(code_trunc, 3);
    assert_eq!(j_trunc["finding"], "NoResultInDomain");
    assert_eq!(j_trunc["output_exhausts_type"], false);

    // Exhausted `Bool` output domain `{false, true}` with `b && !b` must report genuine `Infeasible` (exit 1)!
    let (code_contra, j_contra) = run_json(&[
        "probe",
        contra.to_str().unwrap(),
        "--target",
        "impossible_bool",
        "--input",
        "x=0",
    ]);
    assert_eq!(code_contra, 1);
    assert_eq!(j_contra["finding"], "Infeasible");
    assert_eq!(j_contra["output_exhausts_type"], true);

    // Vacuous `requires x > 100` on `x=0..=10` must NOT silently pass with exit 0!
    let (code_vp, j_vp) = run_json(&[
        "probe",
        vacuous.to_str().unwrap(),
        "--target",
        "pos_only",
        "--input",
        "x=0..=10",
        "--output",
        "0..=10",
    ]);
    assert_eq!(code_vp, 3);
    assert_eq!(j_vp["finding"], "VacuousInputDomain");

    let (code_vc, j_vc) = run_json(&[
        "check",
        vacuous.to_str().unwrap(),
        "--target",
        "pos_id",
        "--input",
        "x=0..=10",
    ]);
    assert_eq!(code_vc, 3);
    assert_eq!(j_vc["finding"], "VacuousInputDomain");
}

#[test]
fn t03_scalar_spec_desugaring_bigint_and_candidate_digest_isolation() {
    let spec_src = r#"
        spec clamp_nonneg(x: Int) -> Int {
            if x < 0 { 0 } else { x }
        }
    "#;
    let explicit_src = r#"
        total fn clamp_body(x: Int) -> Int {
            if x < 0 { 0 } else { x }
        }

        @deterministic
        contract clamp_nonneg(x: Int) -> Int
            ensures |result| result == clamp_body(x)
    "#;
    let with_extra_candidate_src = r#"
        contract abs(x: Int) -> Int
            ensures |y| y >= 0
            ensures |y| y == x || y == -x

        total fn abs_alt(x: Int) -> Int implements abs {
            let mut r = x;
            if r < 0 {
                return -r;
            }
            r
        }
    "#;

    let (_, res_spec) = vouch_sir::compile_single("spec.vch", spec_src);
    let (_, res_exp) = vouch_sir::compile_single("explicit.vch", explicit_src);
    let mod_spec = res_spec.unwrap();
    let mod_exp = res_exp.unwrap();

    // `spec` desugaring produces the exact same semantic contract digest as explicit expansion!
    assert_eq!(
        mod_spec.contracts[0].semantic_digest,
        mod_exp.contracts[0].semantic_digest
    );

    // Replacing `abs_bad` + `abs_ok` with `abs_alt` leaves `abs` contract digest unchanged!
    let strict_path = repo_root().join("examples/abs/strict.vch");
    let strict_src = std::fs::read_to_string(&strict_path).unwrap();
    let (_, res_strict) = vouch_sir::compile_single("strict.vch", strict_src);
    let (_, res_alt) = vouch_sir::compile_single("alt.vch", with_extra_candidate_src);
    assert_eq!(
        res_strict.unwrap().contracts[0].semantic_digest,
        res_alt.unwrap().contracts[0].semantic_digest
    );

    // Arbitrary-precision BigInt (> 128-bit) check via CLI
    let tmp_dir = std::env::temp_dir().join("vouch_s0_bigint_test");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let alt_file = tmp_dir.join("alt_abs.vch");
    std::fs::write(&alt_file, with_extra_candidate_src).unwrap();

    let (code_big, j_big) = run_json(&[
        "check",
        alt_file.to_str().unwrap(),
        "--target",
        "abs_alt",
        "--input",
        "x=-10000000000000000000000000000000000000000..=-9999999999999999999999999999999999999998",
        "--kernel",
    ]);
    assert_eq!(code_big, 0);
    assert_eq!(j_big["valid_calls"], 3);
}

#[test]
fn t05_nondet_call_identity_vs_let_reference() {
    let root = repo_root();
    let two_calls = root.join("tests/fixtures/nondet_two_calls.vch");
    let let_reuse = root.join("tests/fixtures/nondet_let_reuse.vch");

    let (code_bad, j_bad) = run_json(&[
        "probe",
        two_calls.to_str().unwrap(),
        "--target",
        "choose",
        "--input",
        "x=0",
        "--output",
        "0..=2",
    ]);
    assert_eq!(code_bad, 2);
    assert_eq!(j_bad["diagnostics"][0]["code"], "E0209");

    let (code_ok, j_ok) = run_json(&[
        "probe",
        let_reuse.to_str().unwrap(),
        "--target",
        "choose",
        "--input",
        "x=0",
        "--output",
        "0..=2",
    ]);
    assert_eq!(code_ok, 0);
    assert_eq!(j_ok["finding"], "BoundedFeasibleNondet");
}

#[test]
fn t06_short_circuit_four_cases_end_to_end() {
    let sc = repo_root().join("tests/fixtures/short_circuit.vch");
    let path = sc.to_str().unwrap();

    // Two safe expressions pass kernel admission AND evaluate safely across `-2..=2` (including `x = 0`!)
    for safe_fn in ["safe_and", "safe_or"] {
        let (code, j) = run_json(&[
            "check", path, "--target", safe_fn, "--input", "x=-2..=2", "--kernel",
        ]);
        assert_eq!(code, 0, "{safe_fn} must pass: {j}");
        assert_eq!(j["valid_calls"], 5);
    }

    // Two unsafe expressions MUST fail kernel admission even when input sample `1..=2` omits `x = 0`!
    for unsafe_fn in ["unsafe_and", "unsafe_or"] {
        let (code, j) = run_json(&[
            "check", path, "--target", unsafe_fn, "--input", "x=1..=2", "--kernel",
        ]);
        assert_eq!(code, 2, "{unsafe_fn} must fail kernel admission: {j}");
        assert_eq!(j["diagnostics"][0]["code"], "E0301");
    }
}

#[test]
fn t09_and_p0_diagnostics_cyclic_tampered_dec_and_budgets() {
    let root = repo_root();
    let cyclic = root.join("tests/fixtures/cyclic_fn.vch");
    let strict = root.join("examples/abs/strict.vch");

    // 1. Cyclic `pure fn f(x) = f(x) + 1` rejected by kernel admission
    let (code_cyc, j_cyc) = run_json(&["audit", "--show", "f", cyclic.to_str().unwrap()]);
    assert_eq!(code_cyc, 2);
    assert_eq!(j_cyc["diagnostics"][0]["code"], "E0301");
    assert!(
        j_cyc["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("cyclic")
    );

    // 2. Invalid range `5..=2` rejected with exit code 2 (`E0002`)
    let (code_rng, j_rng) = run_json(&[
        "probe",
        strict.to_str().unwrap(),
        "--target",
        "abs",
        "--input",
        "x=5..=2",
        "--output",
        "0..=5",
    ]);
    assert_eq!(code_rng, 2);
    assert_eq!(j_rng["diagnostics"][0]["code"], "E0002");

    // 3. Decision replay + kernel certificate + tampered expectation failure
    let tmp_dir = std::env::temp_dir().join("vouch_s0_dec_test");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let good_dec = tmp_dir.join("dec_good.vch");
    std::fs::write(
        &good_dec,
        r#"
        decision DEC_ABS_NEG7 for abs@v1 {
            input: (-7),
            expect: 7,
            rationale: "negative input flips sign",
        }
        "#,
    )
    .unwrap();

    let (code_dec_ok, j_dec_ok) = run_json(&[
        "check",
        strict.to_str().unwrap(),
        "--decisions",
        good_dec.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--kernel",
    ]);
    assert_eq!(code_dec_ok, 0);
    assert_eq!(j_dec_ok["decisions_checked"], 1);
    assert_eq!(
        j_dec_ok["kernel_certificates"][0]["goal_id"],
        "abs_ok::DEC_ABS_NEG7"
    );

    // Tamper `expect: 7` -> `expect: 8`
    let bad_dec = tmp_dir.join("dec_tampered.vch");
    std::fs::write(
        &bad_dec,
        r#"
        decision DEC_ABS_NEG7 for abs@v1 {
            input: (-7),
            expect: 8,
            rationale: "tampered expected value",
        }
        "#,
    )
    .unwrap();
    let (code_dec_bad, j_dec_bad) = run_json(&[
        "check",
        strict.to_str().unwrap(),
        "--decisions",
        bad_dec.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--kernel",
    ]);
    assert_eq!(code_dec_bad, 1);
    assert_eq!(j_dec_bad["finding"], "Falsified");
    assert_eq!(j_dec_bad["failure"]["kind"], "DecisionMismatch");

    // 4. Step budget exhaustion returns exit code 3
    let (code_fuel, j_fuel) = run_json(&[
        "check",
        strict.to_str().unwrap(),
        "--target",
        "abs_ok",
        "--input",
        "x=-1",
        "--fuel",
        "1",
    ]);
    assert_eq!(code_fuel, 3);
    assert_eq!(j_fuel["finding"], "BudgetExhausted");
}

#[test]
fn t10_alpha_renaming_invariance_and_repeatability() {
    let src_a = r#"
        contract abs(x: Int) -> Int
            ensures |y| y >= 0
            ensures |y| y == x || y == -x

        law even_sym(x: Int) for abs {
            abs(-x) == abs(x)
        }
    "#;
    let src_b = r#"
        contract magnitude(n: Int) -> Int
            ensures |res| res >= 0
            ensures |res| res == n || res == -n

        law symmetry(v: Int) for magnitude {
            magnitude(-v) == magnitude(v)
        }
    "#;

    let (_, res_a) = vouch_sir::compile_single("a.vch", src_a);
    let (_, res_b) = vouch_sir::compile_single("b.vch", src_b);
    let mod_a = res_a.unwrap();
    let mod_b = res_b.unwrap();
    assert_eq!(
        mod_a.contracts[0].semantic_digest,
        mod_b.contracts[0].semantic_digest
    );

    // Also verify cross-input law causes `probe` on underconstrained contract to report `LocalCandidate` (exit 3)
    let loose_with_cross = r#"
        contract abs_loose(x: Int) -> Int
            ensures |y| y >= 0

        law even_sym(x: Int) for abs_loose {
            abs_loose(-x) == abs_loose(x)
        }
    "#;
    let tmp_dir = std::env::temp_dir().join("vouch_s0_t10_test");
    let _ = std::fs::create_dir_all(&tmp_dir);
    let fpath = tmp_dir.join("loose_cross.vch");
    std::fs::write(&fpath, loose_with_cross).unwrap();

    let (code1, j1) = run_json(&[
        "probe",
        fpath.to_str().unwrap(),
        "--target",
        "abs_loose",
        "--input",
        "x=-1",
        "--output",
        "0..=2",
    ]);
    let (code2, j2) = run_json(&[
        "probe",
        fpath.to_str().unwrap(),
        "--target",
        "abs_loose",
        "--input",
        "x=-1",
        "--output",
        "0..=2",
    ]);
    assert_eq!(code1, 3);
    assert_eq!(j1["finding"], "LocalCandidate");
    assert_eq!(j1["omitted_laws"], serde_json::json!(["even_sym"]));
    assert_eq!(code1, code2);
    assert_eq!(j1, j2);
}

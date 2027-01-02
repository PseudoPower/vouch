#![forbid(unsafe_code)]
//! Phase 1 Verified-Core Bootstrap fixed-point and cross-backend verification suite:
//! 1. `self-verify/vouch.toml` release gate (`--no-cache`) + `vouch.certs.lock` check.
//! 2. Stage1 == Stage2 byte-for-byte reproducibility of all 4 `crates/vouch-self-core/src/*.rs`
//!    micro-kernels generated via `vouch codegen --target rust --rust-mode module`.
//! 3. Stage1 == Stage2 byte-for-byte reproducibility of `crates/vouch-rt/tests/delta_map_vectors.rs`
//!    exported via `vouch export-rust`.
//! 4. Three-way cross-validation of `witness_fsm.vch` across the SIR interpreter, the generated
//!    `vouch_self_core::witness_fsm` Rust module, and C11 Route B v0 + Route A (`export-c`).
//! 5. CLI regression tests for `--rust-mode` and `vouch export-rust` (including fail-closed checks).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_explore::{SirValue, evaluate_function};
use vouch_self_core::witness_fsm::{WitnessDecision, WitnessFailureKind, arbitrate_witness};
use vouch_sir::compile;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_self_bootstrap_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn path_str(&self, name: &str) -> String {
        self.path(name).to_string_lossy().into_owned()
    }

    fn write(&self, name: &str, content: &str) -> String {
        let p = self.path(name);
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
    assert!(
        out.stderr.is_empty(),
        "unexpected stderr in JSON mode: {}",
        out.stderr
    );
    let val: Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON output (exit={}): {e}\nstdout={}\nstderr={}",
            out.exit_code, out.stdout, out.stderr
        )
    });
    (out.exit_code, val)
}

fn find_c_compiler() -> Option<&'static str> {
    for bin in ["cc", "clang", "gcc"] {
        if let Ok(out) = Command::new(bin).arg("--version").output()
            && out.status.success()
        {
            return Some(bin);
        }
    }
    None
}

// =============================================================================
// 1. Self-Verify Release Gate (`--no-cache`)
// =============================================================================

#[test]
fn phase1_self_verify_gate_passes_cleanly_no_cache() {
    let root = workspace_root();
    let cfg = root.join("self-verify/vouch.toml");
    let cfg_s = cfg.to_string_lossy().into_owned();

    let (code, j) = run_json(&["gate", "--config", &cfg_s, "--no-cache"]);
    assert_eq!(code, 0, "self-verify gate failed: {j}");
    assert_eq!(j["command"], "gate");
    assert_eq!(j["status"], "GatePassed");
    assert_eq!(j["no_cache"], true);
    assert_eq!(j["lockfile_status"], "VerifiedNoCacheReplay");
    assert_eq!(j["layout_checked"], true);
    assert_eq!(j["layout_violations"], serde_json::json!([]));
    assert_eq!(j["disallowed_assumptions"], serde_json::json!([]));

    let gates = j["gates"].as_array().expect("gates array");
    assert!(!gates.is_empty());
    for g in gates {
        assert_eq!(g["satisfied"], true, "unsatisfied gate entry: {g}");
    }

    let proofs = j["proofs"].as_array().expect("proofs array");
    assert_eq!(proofs.len(), 7);
    for p in proofs {
        assert_eq!(p["status"], "UniversalProved", "proof not proved: {p}");
        assert_eq!(
            p["external_assumptions"],
            serde_json::json!([]),
            "unexpected external assumptions on proof: {p}"
        );
    }
}

// =============================================================================
// 2. Stage1 == Stage2 Byte-for-Byte Fixed-Point Check (4 Micro-Kernels)
// =============================================================================

#[test]
fn phase1_stage1_equals_stage2_micro_kernels_byte_for_byte() {
    let root = workspace_root();
    let tmp = Scratch::new("stage2_kernels");

    for name in ["gate_policy", "smt_verify", "linear_arith", "witness_fsm"] {
        let spec_path = root.join(format!("self-verify/specs/{name}.vch"));
        let committed_path = root.join(format!("crates/vouch-self-core/src/{name}.rs"));
        let regen_path = tmp.path(&format!("{name}.rs"));

        let spec_s = spec_path.to_string_lossy().into_owned();
        let regen_s = regen_path.to_string_lossy().into_owned();

        let (code, j) = run_json(&[
            "codegen",
            &spec_s,
            "--target",
            "rust",
            "--rust-mode",
            "module",
            "-o",
            &regen_s,
        ]);
        assert_eq!(code, 0, "stage2 codegen failed for {name}: {j}");
        assert_eq!(j["rust_mode"], "module");

        let committed = fs::read_to_string(&committed_path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", committed_path.display()));
        let regenerated = fs::read_to_string(&regen_path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", regen_path.display()));
        assert_eq!(
            regenerated, committed,
            "Stage1 != Stage2 drift detected in crates/vouch-self-core/src/{name}.rs"
        );
    }
}

// =============================================================================
// 3. Stage1 == Stage2 Byte-for-Byte Fixed-Point Check (`delta_map_vectors.rs`)
// =============================================================================

#[test]
fn phase1_stage1_equals_stage2_delta_map_vectors_byte_for_byte() {
    let root = workspace_root();
    let tmp = Scratch::new("stage2_delta_map");

    let spec_s = root
        .join("self-verify/specs/delta_map_model.vch")
        .to_string_lossy()
        .into_owned();
    let domain_s = root
        .join("self-verify/delta_map.toml")
        .to_string_lossy()
        .into_owned();
    let regen_path = tmp.path("delta_map_vectors.rs");
    let regen_s = regen_path.to_string_lossy().into_owned();

    let (code, j) = run_json(&[
        "export-rust",
        &spec_s,
        "--target",
        "delta_map_eval",
        "--domain",
        &domain_s,
        "-o",
        &regen_s,
    ]);
    assert_eq!(code, 0, "stage2 export-rust failed: {j}");
    assert_eq!(j["command"], "export-rust");
    assert_eq!(j["target"], "delta_map_eval");
    assert_eq!(j["case_counts"]["decision_exact"], 4);
    assert_eq!(j["case_counts"]["decision_where"], 1);
    assert_eq!(j["case_counts"]["sampled_oracle"], 7);
    assert_eq!(j["case_counts"]["total"], 12);

    let committed_path = root.join("crates/vouch-rt/tests/delta_map_vectors.rs");
    let committed = fs::read_to_string(&committed_path).unwrap();
    let regenerated = fs::read_to_string(&regen_path).unwrap();
    assert_eq!(
        regenerated, committed,
        "Stage1 != Stage2 drift detected in crates/vouch-rt/tests/delta_map_vectors.rs"
    );
}

// =============================================================================
// 4. Three-Way Cross-Validation (`SIR` vs `Rust` vs `C11 Route B v0 + Route A`)
// =============================================================================

fn sir_failure_kind_name(val: &SirValue) -> &'static str {
    match val {
        SirValue::Enum { variant_name, .. } => match variant_name.as_str() {
            "AdapterOkFailed" => "AdapterOkFailed",
            "WitnessRejected" => "WitnessRejected",
            other => panic!("unexpected WitnessFailureKind variant '{other}'"),
        },
        other => panic!("expected WitnessFailureKind enum, got {other}"),
    }
}

fn rust_failure_kind_name(k: &WitnessFailureKind) -> &'static str {
    match k {
        WitnessFailureKind::AdapterOkFailed => "AdapterOkFailed",
        WitnessFailureKind::WitnessRejected => "WitnessRejected",
    }
}

fn canonical_decision_key(val: &SirValue) -> String {
    match val {
        SirValue::Enum {
            variant_name,
            payload,
            ..
        } => match (variant_name.as_str(), payload.as_deref()) {
            ("CommitCandidate", None) => "CommitCandidate".to_string(),
            ("CommitFallbackAfterCandidateFail", Some(fk)) => {
                format!("CommitFallback({})", sir_failure_kind_name(fk))
            }
            ("AbortBothFailed", Some(SirValue::Struct { fields, .. })) => {
                let mut cand = None;
                let mut fin = None;
                for (fname, fv) in fields {
                    match fname.as_str() {
                        "candidate_reason" => cand = Some(sir_failure_kind_name(fv)),
                        "final_reason" => fin = Some(sir_failure_kind_name(fv)),
                        _ => {}
                    }
                }
                format!("Abort({}, {})", cand.unwrap(), fin.unwrap())
            }
            other => panic!("unexpected SIR WitnessDecision {other:?}"),
        },
        other => panic!("expected WitnessDecision enum, got {other}"),
    }
}

fn canonical_rust_decision_key(dec: &WitnessDecision) -> String {
    match dec {
        WitnessDecision::CommitCandidate => "CommitCandidate".to_string(),
        WitnessDecision::CommitFallbackAfterCandidateFail(fk) => {
            format!("CommitFallback({})", rust_failure_kind_name(fk))
        }
        WitnessDecision::AbortBothFailed(ar) => format!(
            "Abort({}, {})",
            rust_failure_kind_name(&ar.candidate_reason),
            rust_failure_kind_name(&ar.final_reason)
        ),
    }
}

#[test]
fn phase1_witness_fsm_three_way_sir_rust_c11_cross_validation() {
    let root = workspace_root();
    let spec_path = root.join("self-verify/specs/witness_fsm.vch");
    let spec_src = fs::read_to_string(&spec_path).unwrap();
    let spec_s = spec_path.to_string_lossy().into_owned();

    // Leg 1 & 2: SIR interpreter vs generated Rust module across all 16 boolean combinations.
    let (_sm, sir_res) = compile(&[(spec_s.clone(), spec_src)]);
    let sir_module = sir_res.expect("witness_fsm.vch must compile to SIR");
    let sir_fn = sir_module
        .find_function("arbitrate_witness")
        .expect("arbitrate_witness fn");

    let mut truth_table = Vec::with_capacity(16);
    for mask in 0u8..16 {
        let ca = (mask & 8) != 0;
        let cw = (mask & 4) != 0;
        let fa = (mask & 2) != 0;
        let fw = (mask & 1) != 0;

        let (sir_val, _) = evaluate_function(
            &sir_module,
            sir_fn.id,
            &[
                SirValue::Bool(ca),
                SirValue::Bool(cw),
                SirValue::Bool(fa),
                SirValue::Bool(fw),
            ],
            20_000,
        )
        .expect("SIR eval must succeed");
        let rust_val = arbitrate_witness(ca, cw, fa, fw);

        let sir_key = canonical_decision_key(&sir_val);
        let rust_key = canonical_rust_decision_key(&rust_val);
        assert_eq!(
            sir_key, rust_key,
            "SIR vs Rust mismatch on ({ca}, {cw}, {fa}, {fw})"
        );
        truth_table.push((ca, cw, fa, fw, rust_val));
    }

    // Leg 3: C11 Route B v0 (`codegen --target c`) + Route A (`export-c`).
    let tmp = Scratch::new("witness_fsm_c11");
    let route_a_h = tmp.path_str("wfsm_route_a.h");
    let route_b_h = tmp.path_str("wfsm_route_b.h");

    let (code_a, j_a) = run_json(&[
        "export-c",
        &spec_s,
        "--target",
        "arbitrate_witness",
        "--prefix",
        "wfsm",
        "-o",
        &route_a_h,
    ]);
    assert_eq!(code_a, 0, "export-c failed: {j_a}");
    assert_eq!(j_a["case_counts"]["decision_exact"], 5);
    assert_eq!(j_a["case_counts"]["sampled_oracle"], 16);
    assert_eq!(j_a["case_counts"]["total"], 21);

    let (code_b, j_b) = run_json(&[
        "codegen", &spec_s, "--target", "c", "--prefix", "wfsm", "-o", &route_b_h,
    ]);
    assert_eq!(code_b, 0, "codegen --target c failed: {j_b}");
    assert_eq!(j_b["non_abi_items"], serde_json::json!([]));

    let hdr_a = fs::read_to_string(&route_a_h).unwrap();
    let hdr_b = fs::read_to_string(&route_b_h).unwrap();
    assert!(hdr_a.contains("WFSM_ARBITRATE_WITNESS_CASE_COUNT 21u"));
    assert!(hdr_b.contains("wfsm_arbitrate_witness("));
    assert!(hdr_b.contains("wfsm_WitnessDecision_t"));

    if let Some(cc) = find_c_compiler() {
        let mut exhaust_checks = String::new();
        for (ca, cw, fa, fw, rust_dec) in &truth_table {
            let ca_c = if *ca { "true" } else { "false" };
            let cw_c = if *cw { "true" } else { "false" };
            let fa_c = if *fa { "true" } else { "false" };
            let fw_c = if *fw { "true" } else { "false" };
            exhaust_checks.push_str(&format!(
                "    {{\n\
                 \x20       wfsm_WitnessDecision_t got = wfsm_arbitrate_witness({ca_c}, {cw_c}, {fa_c}, {fw_c});\n"
            ));
            match rust_dec {
                WitnessDecision::CommitCandidate => {
                    exhaust_checks.push_str(
                        "        assert(got.tag == WFSM_WITNESSDECISION_COMMITCANDIDATE);\n",
                    );
                }
                WitnessDecision::CommitFallbackAfterCandidateFail(fk) => {
                    let tag = match fk {
                        WitnessFailureKind::AdapterOkFailed => {
                            "WFSM_WITNESSFAILUREKIND_ADAPTEROKFAILED"
                        }
                        WitnessFailureKind::WitnessRejected => {
                            "WFSM_WITNESSFAILUREKIND_WITNESSREJECTED"
                        }
                    };
                    exhaust_checks.push_str(&format!(
                        "        assert(got.tag == WFSM_WITNESSDECISION_COMMITFALLBACKAFTERCANDIDATEFAIL);\n\
                         \x20       assert(got.data.CommitFallbackAfterCandidateFail.tag == {tag});\n"
                    ));
                }
                WitnessDecision::AbortBothFailed(ar) => {
                    let c_tag = match ar.candidate_reason {
                        WitnessFailureKind::AdapterOkFailed => {
                            "WFSM_WITNESSFAILUREKIND_ADAPTEROKFAILED"
                        }
                        WitnessFailureKind::WitnessRejected => {
                            "WFSM_WITNESSFAILUREKIND_WITNESSREJECTED"
                        }
                    };
                    let f_tag = match ar.final_reason {
                        WitnessFailureKind::AdapterOkFailed => {
                            "WFSM_WITNESSFAILUREKIND_ADAPTEROKFAILED"
                        }
                        WitnessFailureKind::WitnessRejected => {
                            "WFSM_WITNESSFAILUREKIND_WITNESSREJECTED"
                        }
                    };
                    exhaust_checks.push_str(&format!(
                        "        assert(got.tag == WFSM_WITNESSDECISION_ABORTBOTHFAILED);\n\
                         \x20       assert(got.data.AbortBothFailed.candidate_reason.tag == {c_tag});\n\
                         \x20       assert(got.data.AbortBothFailed.final_reason.tag == {f_tag});\n"
                    ));
                }
            }
            exhaust_checks.push_str("    }\n");
        }

        for (order_name, inc_first, inc_second) in [
            ("a_then_b", "wfsm_route_a.h", "wfsm_route_b.h"),
            ("b_then_a", "wfsm_route_b.h", "wfsm_route_a.h"),
        ] {
            let driver_c = format!(
                "#include \"{inc_first}\"\n\
                 #include \"{inc_second}\"\n\
                 #include <assert.h>\n\
                 #include <stdio.h>\n\
                 \n\
                 int main(void) {{\n\
                 \x20   for (size_t i = 0; i < WFSM_ARBITRATE_WITNESS_CASE_COUNT; ++i) {{\n\
                 \x20       const wfsm_arbitrate_witness_case_t *tc = &wfsm_arbitrate_witness_cases[i];\n\
                 \x20       wfsm_WitnessDecision_t actual = wfsm_arbitrate_witness(\n\
                 \x20           tc->input.cand_adapter_ok,\n\
                 \x20           tc->input.cand_witness_ok,\n\
                 \x20           tc->input.fb_adapter_ok,\n\
                 \x20           tc->input.fb_witness_ok\n\
                 \x20       );\n\
                 \x20       assert(wfsm_arbitrate_witness_check_output(tc, &actual));\n\
                 \x20   }}\n\
                 {exhaust_checks}\
                 \x20   printf(\"WFSM_THREE_WAY_OK_{order_name}\\n\");\n\
                 \x20   return 0;\n\
                 }}\n"
            );
            let c_path = tmp.path(&format!("driver_{order_name}.c"));
            let bin_path = tmp.path(&format!("driver_{order_name}.bin"));
            fs::write(&c_path, &driver_c).unwrap();

            let cc_out = Command::new(cc)
                .args([
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-Wpedantic",
                ])
                .arg("-I")
                .arg(&tmp.0)
                .arg(&c_path)
                .arg("-o")
                .arg(&bin_path)
                .output()
                .expect("failed to invoke C11 compiler");
            assert!(
                cc_out.status.success(),
                "C11 compilation ({order_name}) failed:\nstderr={}\nsource=\n{}",
                String::from_utf8_lossy(&cc_out.stderr),
                driver_c
            );

            let run_out = Command::new(&bin_path).output().unwrap();
            assert!(
                run_out.status.success(),
                "C11 binary ({order_name}) failed:\nstderr={}",
                String::from_utf8_lossy(&run_out.stderr)
            );
            let stdout = String::from_utf8(run_out.stdout).unwrap();
            assert!(stdout.contains(&format!("WFSM_THREE_WAY_OK_{order_name}")));
        }
    }
}

// =============================================================================
// 5. CLI Regression Tests for `export-rust` and `--rust-mode`
// =============================================================================

#[test]
fn phase1_export_rust_options_corpus_and_fail_closed_checks() {
    let tmp = Scratch::new("export_rust_cli");
    let vch_s = tmp.write(
        "abs_model.vch",
        r#"
contract abs_spec(x: Int) -> Int
    ensures |r| r >= 0

pub total fn abs_ok(x: Int) -> Int
    implements abs_spec
{
    if x < 0 { -x } else { x }
}

pub total fn abs_bad(x: Int) -> Int
    implements abs_spec
{
    x
}

decision DEC_ABS_NEG for abs_spec {
    input: (-5),
    expect: 5,
    rationale: "Negative input negates to positive",
}

decision DEC_ABS_WHERE for abs_spec {
    input: (7),
    expect_where: |r| r == 7,
    rationale: "Positive input stays 7",
}
"#,
    );

    let corpus_s = tmp.path_str("abs.vcases.json");
    let (code_fal, j_fal) = run_json(&[
        "falsify",
        &vch_s,
        "--target",
        "abs_bad",
        "--input",
        "x=-11..=-11",
        "--corpus",
        &corpus_s,
    ]);
    assert_eq!(code_fal, 1, "falsify must find counterexample: {j_fal}");

    let out_rs = tmp.path_str("abs_vectors.rs");
    let (code_ok, j_ok) = run_json(&[
        "export-rust",
        &vch_s,
        "--target",
        "abs_spec",
        "--oracle",
        "abs_ok",
        "--corpus",
        &corpus_s,
        "--input",
        "x=-2..=2",
        "-o",
        &out_rs,
    ]);
    assert_eq!(code_ok, 0, "export-rust failed: {j_ok}");
    assert_eq!(j_ok["case_counts"]["decision_exact"], 1);
    assert_eq!(j_ok["case_counts"]["decision_where"], 1);
    assert_eq!(j_ok["case_counts"]["corpus_regression"], 1);
    assert_eq!(j_ok["case_counts"]["sampled_oracle"], 5);
    assert_eq!(j_ok["case_counts"]["total"], 8);

    let emitted = fs::read_to_string(&out_rs).unwrap();
    assert!(emitted.starts_with("#![forbid(unsafe_code)]\n"));
    assert!(emitted.contains("pub enum OracleCaseKind"));
    assert!(emitted.contains("pub struct OracleCase"));
    assert!(emitted.contains("pub fn cases() -> Vec<OracleCase>"));
    assert!(emitted.contains("pub fn verify_all<F>(mut f: F)"));
    assert!(emitted.contains("OracleCaseKind::CorpusRegression"));

    // `--no-sample` exports only decisions when no domain/corpus is supplied.
    let (code_ns, j_ns) = run_json(&["export-rust", &vch_s, "--target", "abs_ok", "--no-sample"]);
    assert_eq!(code_ns, 0, "{j_ns}");
    assert_eq!(j_ns["case_counts"]["sampled_oracle"], 0);
    assert_eq!(j_ns["case_counts"]["total"], 2);

    // Fail-closed: buggy oracle (`abs_bad`) must exit 2 and never write `-o`.
    let forbidden = tmp.path("must_not_exist.rs");
    let forbidden_s = forbidden.to_string_lossy().into_owned();
    let (code_bad, j_bad) = run_json(&[
        "export-rust",
        &vch_s,
        "--target",
        "abs_spec",
        "--oracle",
        "abs_bad",
        "-o",
        &forbidden_s,
    ]);
    assert_eq!(code_bad, 2, "buggy oracle must fail closed: {j_bad}");
    assert!(!forbidden.exists(), "failed export-rust must not write -o");
}

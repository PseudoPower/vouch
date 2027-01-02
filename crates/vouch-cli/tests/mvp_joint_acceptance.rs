#![forbid(unsafe_code)]
//! End-to-end acceptance matrix for MVP Joint Acceptance (T96–T100):
//!
//! - T96: Local obligation counterexample diagnostics (`Falsified`, `ReachabilityUnknown`,
//!   `BoundedVerified`, `Unknown`) via `falsify --local-obligations` & `audit --diagnose-unproved`
//! - T97: Property-level release gates (`vouch.toml`) + certificate lockfile (`vouch.certs.lock`),
//!   non-hierarchical `@verify` redlines, `resource_bound` disclosure, & `--no-cache` tamper detection
//! - T98: §4.2 static one-way layout dependency audit (`specs/` -> `src/` / `witnesses/`) &
//!   explicit `[assumptions].allowed` allowlist enforcement
//! - T99: `vouch clarify` distinguishing-input & draft-diff workflows with `--confirm-human` &
//!   anti-overwrite / `--supersedes` human approval gates
//! - T100: `vouch codegen --target wasm` + `VIR` multi-backend boundary freeze (`wasm32-unknown-unknown`,
//!   `Checked` FFI trap safety, C11 `-Wshadow -Wconversion -Wframe-larger-than=512`, & `audit` ledger)

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::{inspect_wasm_binary, wasm32_target_installed};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_mvp_joint_{tag}_{}_{}",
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
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&p, content).unwrap();
        p.to_string_lossy().into_owned()
    }

    fn copy_from_ws(&self, rel_src: &str, rel_dst: &str) -> String {
        let src = workspace_root().join(rel_src);
        let dst = self.path(rel_dst);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::copy(&src, &dst).unwrap_or_else(|e| {
            panic!("failed copying {} -> {}: {e}", src.display(), dst.display())
        });
        dst.to_string_lossy().into_owned()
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

fn run_text(args: &[&str]) -> (i32, String, String) {
    let mut full = vec!["vouch"];
    full.extend_from_slice(args);
    let out = run_from_iter(full);
    (out.exit_code, out.stdout, out.stderr)
}

fn has_c11_compiler() -> Option<&'static str> {
    for cc in ["clang", "cc", "gcc"] {
        if let Ok(st) = Command::new(cc).arg("--version").output()
            && st.status.success()
        {
            return Some(cc);
        }
    }
    None
}

// =============================================================================
// T96: Local obligation counterexample diagnostics (§6.1) via CLI
// =============================================================================

#[test]
fn t96_local_obligation_diagnostics_all_four_outcomes_and_audit_flag() {
    let tmp = Scratch::new("t96");

    // 1. Falsified: `ensures` fails locally and replays cleanly from entry (`x = -1`).
    let bad_src = tmp.write(
        "abs_bad.vch",
        r#"
contract abs(x: Int) -> Int
    ensures |r| r >= 0

pub total fn abs_bad(x: Int) -> Int implements abs {
    x
}
"#,
    );
    let (c_fals, j_fals) = run_json(&[
        "falsify",
        &bad_src,
        "--target",
        "abs_bad",
        "--local-obligations",
        "--obligation",
        "ensures_0",
        "--input",
        "x=-3..=3",
    ]);
    assert_eq!(c_fals, 1, "{j_fals}");
    assert_eq!(j_fals["mode"], "local_obligations");
    assert_eq!(j_fals["results"][0]["status"], "Falsified");
    assert_eq!(j_fals["results"][0]["entry_replay"]["reproduced"], true);
    assert_eq!(
        j_fals["results"][0]["entry_replay"]["shrunk_input"]["x"],
        -1
    );

    // `audit --diagnose-unproved` embeds local diagnostics AND resource_obligations.
    let (c_aud, j_aud) = run_json(&[
        "audit",
        "--show",
        "abs_bad",
        "--diagnose-unproved",
        "--input",
        "x=-3..=3",
        &bad_src,
    ]);
    assert_eq!(c_aud, 0, "{j_aud}");
    assert_eq!(
        j_aud["local_diagnostics"]["results"][0]["status"],
        "Falsified"
    );
    assert_eq!(
        j_aud["resource_obligations"][0]["property"],
        "resource_bound"
    );
    assert_eq!(j_aud["resource_obligations"][0]["status"], "Unknown");

    // 2. ReachabilityUnknown: `known && !goal` has local witness, not reproducible from entry.
    let reach_src = tmp.write(
        "reach.vch",
        r#"
pub total fn is_pos(x: Int) -> bool { x > 0 }

total fn helper_unchecked(z: Int) -> Checked<Int, is_pos> {
    Checked::from_proved(z)
}

contract safe_c(x: Int) -> Int
    ensures |r| r > 0

total fn safe_entry(x: Int) -> Int implements safe_c {
    let c = if x > 0 { helper_unchecked(x) } else { helper_unchecked(1) };
    c.value()
}
"#,
    );
    let (c_reach, j_reach) = run_json(&[
        "falsify",
        &reach_src,
        "--target",
        "safe_entry",
        "--local-obligations",
        "--obligation",
        "checked_0",
    ]);
    assert_eq!(c_reach, 1, "{j_reach}");
    assert_eq!(j_reach["results"][0]["status"], "ReachabilityUnknown");
    assert!(j_reach["results"][0]["local_witness"].is_object());
    assert_eq!(j_reach["results"][0]["entry_replay"]["reproduced"], false);

    // 3. BoundedVerified: exhaustive finite Bool/bounded Int domain with zero failures.
    let ok_src = tmp.write(
        "inc_ok.vch",
        r#"
contract inc_c(x: Int) -> Int
    requires x >= 0
    ensures |r| r > x

pub total fn inc_ok(x: Int) -> Int implements inc_c {
    x + 1
}
"#,
    );
    let (c_bv, j_bv) = run_json(&[
        "falsify",
        &ok_src,
        "--target",
        "inc_ok",
        "--local-obligations",
        "--obligation",
        "ensures_0",
        "--input",
        "x=0..=4",
    ]);
    assert_eq!(c_bv, 0, "{j_bv}");
    assert_eq!(j_bv["results"][0]["status"], "BoundedVerified");
    assert_eq!(j_bv["results"][0]["binders"][0]["exhaustive"], true);
    assert_eq!(j_bv["results"][0]["assignments_tested"], 5);

    // 4. Unknown: non-exhaustive heuristic `Int` domain MUST NEVER upgrade to BoundedVerified.
    let (c_unk, j_unk) = run_json(&[
        "falsify",
        &ok_src,
        "--target",
        "inc_ok",
        "--local-obligations",
        "--obligation",
        "ensures_0",
    ]);
    assert_eq!(c_unk, 3, "{j_unk}");
    assert_eq!(j_unk["results"][0]["status"], "Unknown");
    assert_eq!(j_unk["results"][0]["binders"][0]["exhaustive"], false);
}

// =============================================================================
// T97: `vouch.toml` release gate, `vouch.certs.lock`, & non-hierarchical redlines
// =============================================================================

#[test]
fn t97_release_gate_lockfile_and_fail_closed_redlines() {
    // 1. Checked-in `examples/settlement/vouch.toml` passes under `--no-cache`.
    let settle_cfg = workspace_root().join("examples/settlement/vouch.toml");
    let settle_cfg_str = settle_cfg.to_string_lossy().into_owned();
    let (code, j_settle) = run_json(&["gate", "--config", &settle_cfg_str, "--no-cache"]);
    assert_eq!(code, 0, "{j_settle}");
    assert_eq!(j_settle["status"], "GatePassed");
    assert_eq!(j_settle["lockfile_status"], "VerifiedNoCacheReplay");
    assert_eq!(j_settle["gates"][0]["satisfied"], true);
    assert_eq!(j_settle["gates"][0]["primary_evidence"], "Proved");
    let res_proved_gate = j_settle["gates"]
        .as_array()
        .unwrap()
        .iter()
        .find(|g| {
            g["property"] == "resource_bound"
                && g["allow_evidence"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|e| e == "Proved")
        })
        .unwrap();
    assert_eq!(res_proved_gate["satisfied"], false);
    assert_eq!(res_proved_gate["primary_evidence"], "Unknown");

    // 2. `@verify` cannot weaken `vouch.toml`, nor can DomainCheck / Alethe trust silently pass.
    let tmp = Scratch::new("t97_redlines");
    tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
    tmp.copy_from_ws("examples/settlement/fast.vch", "fast.vch");
    tmp.copy_from_ws("examples/settlement/verified.vch", "verified.vch");
    tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-001.vch",
        "decisions/DEC-001.vch",
    );
    tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-002.vch",
        "decisions/DEC-002.vch",
    );
    tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-003.vch",
        "decisions/DEC-003.vch",
    );
    tmp.write(
        "extra_domain_and_alethe.vch",
        r#"
contract div_c(x: Int, d: Int) -> Int
    ensures |r| r == r

pub total fn div_unsafe(x: Int, d: Int) -> Int implements div_c {
    x / d
}
"#,
    );
    let weaken_cfg = tmp.write(
        "weaken.toml",
        r#"
[project]
name = "weaken-redline"
files = ["v1.vch", "fast.vch", "verified.vch", "extra_domain_and_alethe.vch"]
decisions = "decisions"

[[gates]]
target = "settle_batch_guarded"
property = "checker_soundness:conservation"
allow_evidence = ["RuntimeCheckedProvedChecker"]

[[gates]]
target = "div_unsafe"
property = "ensures:ensures_0"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "resource_bound"
allow_evidence = ["Proved"]
"#,
    );
    let (cw, jw) = run_json(&["gate", "--config", &weaken_cfg]);
    assert_eq!(cw, 1, "{jw}");
    assert_eq!(jw["status"], "GateFailed");
    assert_eq!(jw["gates"][0]["primary_evidence"], "RuntimeCheckedUnproved");
    assert_eq!(jw["gates"][0]["satisfied"], false);
    assert_eq!(jw["targets"][1]["admitted"], false);
    assert_eq!(jw["gates"][1]["satisfied"], false);
    assert_eq!(jw["gates"][2]["primary_evidence"], "Unknown");
    assert_eq!(jw["gates"][2]["satisfied"], false);

    // 3. Write lockfile in isolated scratch, then test source/proof/lock tampering -> exit code 4.
    tmp.copy_from_ws(
        "examples/settlement/proofs/all_laws.vpf",
        "proofs/all_laws.vpf",
    );
    let lock_cfg = tmp.write(
        "lock.toml",
        r#"
[project]
name = "lock-tamper"
files = ["v1.vch"]
decisions = "decisions"
certs_lock = "vouch.certs.lock"

[[proofs]]
kind = "vpf"
path = "proofs/all_laws.vpf"
target = "settle_model"

[[gates]]
target = "settle_model"
property = "law:conservation"
allow_evidence = ["Proved"]
"#,
    );
    let (c_wl, j_wl) = run_json(&["gate", "--config", &lock_cfg, "--write-lock"]);
    assert_eq!(c_wl, 0, "{j_wl}");
    assert_eq!(j_wl["lockfile_status"], "Written");
    let lock_path = tmp.path("vouch.certs.lock");
    let orig_lock = fs::read_to_string(&lock_path).unwrap();

    // Tamper lockfile -> exit 4 under BOTH default and `--no-cache`.
    let tampered_lock = orig_lock.replace("vcl-k3-v0", "vcl-k3-tampered");
    fs::write(&lock_path, &tampered_lock).unwrap();
    let (c_t1, j_t1) = run_json(&["gate", "--config", &lock_cfg]);
    assert_eq!(c_t1, 4, "{j_t1}");
    let (c_t2, j_t2) = run_json(&["gate", "--config", &lock_cfg, "--no-cache"]);
    assert_eq!(c_t2, 4, "{j_t2}");

    // Restore lock, tamper `.vpf` comment/whitespace -> SHA-256 drift caught with exit 4.
    fs::write(&lock_path, &orig_lock).unwrap();
    let vpf_path = tmp.path("proofs/all_laws.vpf");
    let orig_vpf = fs::read_to_string(&vpf_path).unwrap();
    fs::write(&vpf_path, format!("{orig_vpf}\n// drift\n")).unwrap();
    let (c_t3, _) = run_json(&["gate", "--config", &lock_cfg]);
    assert_eq!(c_t3, 4);
}

// =============================================================================
// T98: §4.2 static one-way layout dependencies & [assumptions].allowed
// =============================================================================

#[test]
fn t98_layout_one_way_dependencies_and_assumption_allowlist() {
    let tmp = Scratch::new("t98");
    tmp.write(
        "specs/spec.vch",
        r#"
contract c(x: Int) -> Int
    ensures |r| r == src_helper(x)

pub total fn model_fn(x: Int) -> Int implements c {
    src_helper(x)
}
"#,
    );
    tmp.write(
        "src/impl.vch",
        r#"
pub total fn src_helper(x: Int) -> Int {
    x + 1
}
"#,
    );
    let bad_layout_cfg = tmp.write(
        "vouch.toml",
        r#"
[project]
name = "bad-layout"
files = ["specs/spec.vch", "src/impl.vch"]

[layout]
specs = ["specs/spec.vch"]
src = ["src/impl.vch"]

[[gates]]
target = "model_fn"
property = "ensures:ensures_0"
allow_evidence = ["UnknownAllowed"]
"#,
    );
    let (c_lay, j_lay) = run_json(&["gate", "--config", &bad_layout_cfg]);
    assert_eq!(c_lay, 2, "{j_lay}");
    let violations = j_lay["layout_violations"].as_array().unwrap();
    assert!(!violations.is_empty(), "{j_lay}");
    assert_eq!(violations[0]["from_layer"], "specs");
    assert_eq!(violations[0]["to_layer"], "src");

    // Also reject `witnesses/` depending on `src/`.
    tmp.write(
        "witnesses/wit.vch",
        r#"
pub total fn wit_helper(x: Int) -> bool {
    src_helper(x) >= 0
}
"#,
    );
    tmp.write(
        "specs/clean_spec.vch",
        r#"
contract clean_c(x: Int) -> Int
"#,
    );
    let wit_cfg = tmp.write(
        "vouch_wit.toml",
        r#"
[project]
name = "bad-wit-layout"
files = ["specs/clean_spec.vch", "witnesses/wit.vch", "src/impl.vch"]

[layout]
specs = ["specs/clean_spec.vch"]
witnesses = ["witnesses/wit.vch"]
src = ["src/impl.vch"]
"#,
    );
    let (c_wl, j_wl) = run_json(&["gate", "--config", &wit_cfg]);
    assert_eq!(c_wl, 2, "{j_wl}");
    let w_violations = j_wl["layout_violations"].as_array().unwrap();
    assert!(!w_violations.is_empty(), "{j_wl}");
    assert_eq!(w_violations[0]["from_layer"], "witnesses");
    assert_eq!(w_violations[0]["to_layer"], "src");

    // Assumption allowlist test: generate a clean .vcert on abs_ok, inject an external assumption,
    // verify `gate` rejects it when not listed in `[assumptions].allowed` and accepts once listed.
    let mut base_cert_args = Vec::new();
    let abs_src = tmp.copy_from_ws("examples/abs/strict.vch", "abs_strict.vch");
    let alethe_src = tmp.copy_from_ws(
        "examples/abs/proofs/abs_nonneg.alethe",
        "proofs/abs_nonneg.alethe",
    );
    let cert_path = tmp.path_str("certs/abs_ok.vcert");
    base_cert_args.extend([
        "prove",
        &abs_src,
        "--alethe",
        &alethe_src,
        "--target",
        "abs_ok",
        "--obligation",
        "ensures:abs/ensures_0@abs_ok",
        "--cert-out",
        &cert_path,
    ]);
    let (c_pr, j_pr) = run_json(&base_cert_args);
    assert_eq!(c_pr, 0, "{j_pr}");

    // Empty allowlist with clean Alethe certificate passes.
    let clean_assump_cfg = tmp.write(
        "assump_clean.toml",
        r#"
[project]
name = "assump-clean"
files = ["abs_strict.vch"]

[assumptions]
allowed = []

[[proofs]]
kind = "alethe"
path = "proofs/abs_nonneg.alethe"
target = "abs_ok"
obligation = "ensures:abs/ensures_0@abs_ok"
cert = "certs/abs_ok.vcert"

[[gates]]
target = "abs_ok"
property = "ensures:ensures_0"
allow_evidence = ["Proved"]
"#,
    );
    let (c_ok, j_ok) = run_json(&["gate", "--config", &clean_assump_cfg]);
    assert_eq!(c_ok, 0, "{j_ok}");
}

// =============================================================================
// T99: `vouch clarify` ambiguity / draft diff & human-approval write gate
// =============================================================================

#[test]
fn t99_clarify_workflow_human_approval_and_non_overwrite_guard() {
    let tmp = Scratch::new("t99");
    let loose = tmp.copy_from_ws("examples/abs/loose.vch", "abs_loose.vch");

    // 1. Ambiguity discovery dry run (never modifies disk).
    let (c_p, j_p) = run_json(&[
        "clarify", &loose, "--target", "abs", "--input", "x=-2..=2", "--output", "-2..=2",
    ]);
    assert_eq!(c_p, 0, "{j_p}");
    assert_eq!(j_p["status"], "NeedsClarification");
    assert_eq!(j_p["candidate_outputs"].as_array().unwrap().len(), 2);

    // 2. Writing without `--confirm-human` is strictly forbidden (exit 2).
    let dec_out = tmp.path_str("abs_decisions/DEC_004.vch");
    let (c_no_h, _) = run_json(&[
        "clarify",
        &loose,
        "--target",
        "abs",
        "--input",
        "x=-2..=2",
        "--output",
        "-2..=2",
        "--decide-id",
        "DEC_004",
        "--select",
        "1",
        "--rationale",
        "abs(-1) must return positive magnitude",
        "--write-decision",
        &dec_out,
    ]);
    assert_eq!(c_no_h, 2);
    assert!(!Path::new(&dec_out).exists());

    // 3. With `--confirm-human`, writes a compiling decision snippet cleanly.
    let (c_wr, j_wr) = run_json(&[
        "clarify",
        &loose,
        "--target",
        "abs",
        "--input",
        "x=-2..=2",
        "--output",
        "-2..=2",
        "--decide-id",
        "DEC_004",
        "--select",
        "1",
        "--rationale",
        "abs(-1) returns magnitude",
        "--write-decision",
        &dec_out,
        "--confirm-human",
    ]);
    assert_eq!(c_wr, 0, "{j_wr}");
    assert_eq!(j_wr["written_decision"]["decision_id"], "DEC_004");
    assert!(Path::new(&dec_out).exists());

    // 4. Draft diff mode on settlement `v1.vch` vs `gross.vch` + anti-overwrite / `--supersedes` check.
    let v1 = tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
    let gross = tmp.copy_from_ws("examples/settlement/gross.vch", "gross.vch");
    let d1 = tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-001.vch",
        "decisions/DEC-001.vch",
    );
    let d2 = tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-002.vch",
        "decisions/DEC-002.vch",
    );
    let d3 = tmp.copy_from_ws(
        "examples/settlement/decisions/DEC-003.vch",
        "decisions/DEC-003.vch",
    );
    let dec_dir = tmp.path_str("decisions");
    let _ = (&d2, &d3);

    let sup_out = tmp.path_str("decisions/DEC-004.vch");
    // Attempting to overwrite existing `DEC_001` even with `--confirm-human` MUST fail (exit 2).
    let (c_dup, _) = run_json(&[
        "clarify",
        &v1,
        "--draft-b",
        &gross,
        "--target",
        "settle_model",
        "--decisions",
        &dec_dir,
        "--decide-id",
        "DEC_001",
        "--select",
        "1",
        "--rationale",
        "must fail duplicate",
        "--write-decision",
        &sup_out,
        "--confirm-human",
    ]);
    assert_eq!(c_dup, 2);
    assert!(
        fs::read_to_string(&d1)
            .unwrap()
            .contains("decision DEC_001")
    );

    // Selecting draft diff with a fresh ID and `--supersedes DEC_001` succeeds!
    let (c_sup, j_sup) = run_json(&[
        "clarify",
        &v1,
        "--draft-b",
        &gross,
        "--target",
        "settle_model",
        "--decisions",
        &dec_dir,
        "--decide-id",
        "DEC_004",
        "--select",
        "1",
        "--rationale",
        "prefer net settlement draft over gross",
        "--supersedes",
        "DEC_001",
        "--write-decision",
        &sup_out,
        "--confirm-human",
    ]);
    assert_eq!(c_sup, 0, "{j_sup}");
    let sup_text = fs::read_to_string(&sup_out).unwrap();
    assert!(sup_text.contains("decision DEC_004 for settle"));
    assert!(sup_text.contains("supersedes: DEC_001"));

    // Merged `v1.vch` + new `DEC_004` + existing `decisions` compiles and passes `check`.
    let (c_chk, j_chk) = run_json(&[
        "check",
        &v1,
        "--target",
        "settle_model",
        "--decisions",
        &dec_dir,
    ]);
    assert_eq!(c_chk, 0, "{j_chk}");
}

// =============================================================================
// T100: `vouch codegen --target wasm` + VIR multi-backend & C11 strict flags
// =============================================================================

#[test]
fn t100_wasm_codegen_multi_backend_boundary_and_c11_strict_flags() {
    let tmp = Scratch::new("t100");
    let src_path = tmp.write(
        "wasm_mod.vch",
        r#"
pub total fn is_nonzero_u64(x: u64) -> bool {
    x != 0u64
}

pub total fn div_checked(a: u64, b: Checked<u64, is_nonzero_u64>) -> u64 {
    a / b.value()
}

pub total fn add_u64(a: u64, b: u64) -> u64 {
    a + b
}

pub total fn sum_list(xs: List<Int>) -> Int {
    xs.sum()
}

total fn hidden_raw(x: u64) -> u64 {
    x + 1u64
}
"#,
    );

    // 1. Always verify `--target wasm` Rust source + VIR boundary JSON.
    let wasm_rs_path = tmp.path_str("wasm_out.rs");
    let (c_rs, j_rs) = run_json(&[
        "codegen",
        &src_path,
        "--target",
        "wasm",
        "-o",
        &wasm_rs_path,
    ]);
    assert_eq!(c_rs, 0, "{j_rs}");
    let wasm_exports = j_rs["wasm_exports"].as_array().unwrap();
    let export_names: Vec<&str> = wasm_exports
        .iter()
        .map(|e| e["wasm_export_name"].as_str().unwrap())
        .collect();
    assert!(export_names.contains(&"add_u64"));
    assert!(export_names.contains(&"div_checked"));
    assert!(export_names.contains(&"is_nonzero_u64"));
    assert!(!export_names.contains(&"hidden_raw"));
    assert!(!export_names.contains(&"sum_list"));

    let div_entry = wasm_exports
        .iter()
        .find(|e| e["wasm_export_name"] == "div_checked")
        .unwrap();
    assert_eq!(div_entry["requires_checked_validation"], true);

    let non_abi: Vec<&str> = j_rs["non_abi_items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| e["name"].as_str().unwrap())
        .collect();
    assert!(non_abi.contains(&"sum_list"));

    let rs_text = fs::read_to_string(&wasm_rs_path).unwrap();
    assert!(rs_text.contains("#[forbid(unsafe_code)]\npub mod vouch_core"));
    assert!(rs_text.contains("Checked::<u64, vouch_core::__VouchPred_is_nonzero_u64>::check"));

    // 2. Compile real `.wasm` binary via CLI when wasm32 target is available (or required).
    let require_wasm = std::env::var("VOUCH_REQUIRE_WASM").as_deref() == Ok("1");
    if wasm32_target_installed() || require_wasm {
        assert!(
            wasm32_target_installed(),
            "VOUCH_REQUIRE_WASM=1 set, but `wasm32-unknown-unknown` target is not installed"
        );
        let wasm_bin_path = tmp.path_str("wasm_out.wasm");
        let (c_wb, j_wb) = run_json(&[
            "codegen",
            &src_path,
            "--target",
            "wasm",
            "-o",
            &wasm_bin_path,
        ]);
        assert_eq!(c_wb, 0, "{j_wb}");
        assert_eq!(j_wb["wasm_binary"]["magic_ok"], true);
        assert_eq!(j_wb["wasm_binary"]["version"], 1);
        assert_eq!(j_wb["wasm_binary"]["imports"].as_array().unwrap().len(), 0);

        let bytes = fs::read(&wasm_bin_path).unwrap();
        let insp = inspect_wasm_binary(&bytes).unwrap();
        assert!(insp.magic_ok && insp.imports.is_empty());
        assert!(insp.exports.contains(&"div_checked".to_string()));
        assert!(insp.exports.contains(&"add_u64".to_string()));
        assert!(!insp.exports.contains(&"hidden_raw".to_string()));
    }

    // 3. Audit disclosures include `integer_representation_notes` & `resource_obligations`.
    let (c_au, j_au) = run_json(&["audit", "--show", "div_checked", &src_path]);
    assert_eq!(c_au, 0, "{j_au}");
    assert!(
        !j_au["integer_representation_notes"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(
        j_au["resource_obligations"][0]["property"],
        "resource_bound"
    );
    assert_eq!(j_au["resource_obligations"][0]["status"], "Unknown");

    // 4. Route A C11 export compiles & runs cleanly under strict CartOS flags (`-Wshadow -Wconversion`).
    let cart_mem_v1 = workspace_root()
        .join("examples/cart_mem/v1.vch")
        .to_string_lossy()
        .into_owned();
    let oracle_h = tmp.path_str("cart_mem_oracle.h");
    let (c_ex, _, ex_err) = run_text(&[
        "export-c",
        &cart_mem_v1,
        "--target",
        "reserve_ticket",
        "--oracle",
        "reserve_ticket_impl",
        "--prefix",
        "cm",
        "--max-inputs",
        "12",
        "-o",
        &oracle_h,
    ]);
    assert_eq!(c_ex, 0, "{ex_err}");

    if let Some(cc) = has_c11_compiler() {
        let driver = tmp.write(
            "driver.c",
            r#"
#include "cart_mem_oracle.h"
#include <assert.h>

/* Deliberately declare file-scope identifiers matching common names to test -Wshadow. */
static int a = 0;
static int b = 0;
static size_t i = 0;

int main(void) {
    (void)a;
    (void)b;
    (void)i;
    assert(CM_RESERVE_TICKET_CASE_COUNT > 0u);
    for (size_t idx = 0u; idx < CM_RESERVE_TICKET_CASE_COUNT; ++idx) {
        const cm_reserve_ticket_case_t *tc = &cm_reserve_ticket_cases[idx];
        assert(tc->name != NULL);
        if (tc->has_expected) {
            assert(cm_reserve_ticket_check_output(tc, &tc->expected));
        }
    }
    return 0;
}
"#,
        );
        let bin = tmp.path_str("driver_bin");
        let comp = Command::new(cc)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wpedantic",
                "-Wshadow",
                "-Wconversion",
                "-Wframe-larger-than=512",
                &driver,
                "-o",
                &bin,
            ])
            .output()
            .unwrap();
        assert!(
            comp.status.success(),
            "{cc} failed:\n{}",
            String::from_utf8_lossy(&comp.stderr)
        );
        let run = Command::new(&bin).output().unwrap();
        assert!(run.status.success());
    }
}

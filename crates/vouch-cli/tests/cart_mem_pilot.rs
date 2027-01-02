#![forbid(unsafe_code)]
//! End-to-end verification pilot for CartOS L3 host-memory accounting (`cart_mem.c`):
//! - Test 1: `probe` discovers `Ambiguous` on `loose.vch` (`pref_req = 0`), and `check --kernel`
//!   verifies strict `plan_grant_bytes` DECs.
//! - Test 2: `diff --semantic --contracts` confirms `RefinementInDomain` from `loose.vch` to `v1.vch`.
//! - Test 3: `check --kernel` verifies all 5 ledger operations, cross-generation laws, and DECs.
//! - Test 4: `falsify` catches and shrinks `reserve_buggy_partial_write` (`AdapterOkViolated`) and
//!   replays the saved `.vcases.json` corpus.
//! - Test 5: `prove` + `audit --no-cache` issue and re-verify `vcl-k2-v2` `.vpf` and `.alethe` certs.
//! - Test 6: `codegen --target rust` verifies fail-closed `Checked` gate and `@verify` runtime
//!   fallback (`CowStage` + `AdapterOkFailed` -> `reserve_inplace`).
//! - Test 7: Live C11 <-> Vouch differential harness compiling `cartos/core/src/cart_mem.c` when
//!   available (hard-failing if missing when `VOUCH_REQUIRE_CARTOS=1`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::compile_and_run_rust_harness;
use vouch_kernel::VCL_VERSION;
use vouch_vir::VIR_VERSION;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_cart_mem_pilot_{tag}_{}_{}",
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

fn example_path(rel: &str) -> String {
    workspace_root()
        .join("examples/cart_mem")
        .join(rel)
        .to_string_lossy()
        .into_owned()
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

#[test]
fn t1_probe_loose_plan_grant_surfaces_ambiguous_omitted_pref() {
    let loose = example_path("loose.vch");
    let v1 = example_path("v1.vch");

    let (code, j) = run_json(&[
        "probe",
        &loose,
        "--target",
        "plan_grant_bytes",
        "--input",
        "cap=4,min_req=1,pref_req=0",
        "--output",
        "0..=4",
    ]);
    assert_eq!(code, 1, "expected Ambiguous exit=1, got {j}");
    assert_eq!(j["finding"], "Ambiguous");
    assert_eq!(j["input"]["cap"], 4);
    assert_eq!(j["input"]["min_req"], 1);
    assert_eq!(j["input"]["pref_req"], 0);
    let witnesses = j["witnesses"].as_array().unwrap();
    assert_eq!(witnesses.len(), 2, "expected 2 witnesses: {j}");
    assert_eq!(witnesses[0], 1);
    assert_eq!(witnesses[1], 2);

    // Strict `plan_grant_bytes_model` pins `pref_req == 0` -> full `cap` and passes all 3 grant DECs.
    let (code_chk, j_chk) = run_json(&[
        "check",
        &v1,
        "--target",
        "plan_grant_bytes_model",
        "--input",
        "cap=4,min_req=0..=4,pref_req=0..=6",
        "--kernel",
    ]);
    assert_eq!(code_chk, 0, "plan_grant_bytes_model check failed: {j_chk}");
    assert_eq!(j_chk["finding"], "BoundedPassed");
    assert_eq!(j_chk["decisions_checked"], 3);
    assert_eq!(j_chk["kernel_certificates"].as_array().unwrap().len(), 3);
}

#[test]
fn t2_diff_contracts_loose_to_v1_is_refinement_in_domain() {
    let loose = example_path("loose.vch");
    let v1 = example_path("v1.vch");

    let (code, j) = run_json(&[
        "diff",
        "--semantic",
        "--contracts",
        &loose,
        &v1,
        "--target",
        "plan_grant_bytes",
        "--input",
        "cap=4,min_req=1,pref_req=0..=4",
        "--output",
        "0..=4",
    ]);
    assert_eq!(code, 1, "expected RefinementInDomain exit=1, got {j}");
    assert_eq!(j["finding"], "RefinementInDomain");
    assert!(
        j["precondition_strengthened"]
            .as_array()
            .unwrap()
            .is_empty(),
        "expected no precondition strengthening: {j}"
    );
    assert!(
        j["added_behaviors"].as_array().unwrap().is_empty(),
        "expected no added behaviors: {j}"
    );
    let removed = j["removed_behaviors"].as_array().unwrap();
    assert!(
        removed
            .iter()
            .any(|w| w["input"]["pref_req"] == 0 && w["output"] == 1),
        "expected (pref_req=0, output=1) in removed_behaviors: {j}"
    );
}

#[test]
fn t3_check_kernel_verifies_all_ledger_contracts_laws_and_decs() {
    let v1 = example_path("v1.vch");
    let inplace = example_path("inplace.vch");

    for (target, expected_decs) in [
        ("activate_app_impl", 4usize),
        ("retire_app_impl", 1usize),
        ("commit_ticket_impl", 2usize),
        ("release_ticket_impl", 1usize),
    ] {
        let (code, j) = run_json(&["check", &v1, "--target", target, "--kernel"]);
        assert_eq!(code, 0, "{target} check --kernel failed: {j}");
        assert_eq!(j["finding"], "BoundedPassed", "{target}: {j}");
        assert_eq!(
            j["decisions_checked"].as_u64().unwrap() as usize,
            expected_decs,
            "{target}: {j}"
        );
        assert_eq!(
            j["kernel_certificates"].as_array().unwrap().len(),
            expected_decs,
            "{target}: {j}"
        );
    }

    // Verify commit cross-input laws were actually exercised.
    let (code_c, j_c) = run_json(&["check", &v1, "--target", "commit_ticket_impl", "--kernel"]);
    assert_eq!(code_c, 0, "{j_c}");
    let commit_laws: Vec<&str> = j_c["cross_laws_checked"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        commit_laws.contains(&"commit_returns_unused_allowance"),
        "{commit_laws:?}"
    );
    assert!(
        commit_laws.contains(&"retired_settle_isolates_active"),
        "{commit_laws:?}"
    );

    // Check production in-place `reserve_inplace` passes `check --kernel` (exit 0),
    // while `reserve_guarded`'s intentionally defective raw body is caught (`AdapterOkViolated`, exit 1)
    // before runtime `@verify` wrapping.
    let (code_ri, j_ri) = run_json(&[
        "check",
        &v1,
        &inplace,
        "--target",
        "reserve_inplace",
        "--kernel",
    ]);
    assert_eq!(code_ri, 0, "reserve_inplace check --kernel failed: {j_ri}");
    assert_eq!(j_ri["finding"], "BoundedPassed", "{j_ri}");
    assert_eq!(j_ri["decisions_checked"], 2, "{j_ri}");
    let laws_ri: Vec<&str> = j_ri["cross_laws_checked"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        laws_ri.contains(&"reserve_per_service_cap_enforced"),
        "reserve_inplace laws: {laws_ri:?}"
    );

    let (code_rg, j_rg) = run_json(&[
        "check",
        &v1,
        &inplace,
        "--target",
        "reserve_guarded",
        "--kernel",
    ]);
    assert_eq!(
        code_rg, 1,
        "raw reserve_guarded must falsify AdapterOk: {j_rg}"
    );
    assert_eq!(j_rg["finding"], "Falsified");
    assert_eq!(j_rg["failure"]["kind"], "AdapterOkViolated");
}

#[test]
fn t4_falsify_catches_and_shrinks_buggy_partial_write_and_replays_corpus() {
    let tmp = Scratch::new("t4");
    let v1 = example_path("v1.vch");
    let inplace = example_path("inplace.vch");
    let bloated_dom = example_path("reserve_falsify.toml");
    let corpus = tmp.path("cart_mem.vcases.json");

    // 1. Bare `check` catches `reserve_buggy_partial_write` via `AdapterOkViolated`.
    let (c_chk, j_chk) = run_json(&[
        "check",
        &v1,
        &inplace,
        "--target",
        "reserve_buggy_partial_write",
    ]);
    assert_eq!(c_chk, 1, "check must catch partial write: {j_chk}");
    assert_eq!(j_chk["finding"], "Falsified");
    assert_eq!(j_chk["failure"]["kind"], "AdapterOkViolated");
    assert_eq!(j_chk["failure"]["raw_return"], "ErrQuota");

    // 2. Semantic diff between `reserve_inplace` and `reserve_buggy_partial_write` catches divergence.
    let (c_diff, j_diff) = run_json(&[
        "diff",
        "--semantic",
        &inplace,
        &inplace,
        "--shared",
        &v1,
        "--target",
        "reserve_inplace",
        "--new-target",
        "reserve_buggy_partial_write",
        "--domain",
        &bloated_dom,
    ]);
    assert_eq!(
        c_diff, 1,
        "diff must catch reserve_buggy_partial_write: {j_diff}"
    );
    assert_eq!(j_diff["finding"], "DifferenceFound");

    // 3. `falsify` shrinks the bloated input in `reserve_falsify.toml` down to `LocalMinimum`.
    let (c_fal, j_fal) = run_json(&[
        "falsify",
        &v1,
        &inplace,
        "--target",
        "reserve_buggy_partial_write",
        "--domain",
        &bloated_dom,
        "--corpus",
        &corpus,
    ]);
    assert_eq!(
        c_fal, 1,
        "falsify must converge to LocalMinimum with exit 1: {j_fal}"
    );
    assert_eq!(j_fal["finding"], "Falsified");
    let shrink = &j_fal["shrink"];
    assert_eq!(shrink["minimality"], "LocalMinimum");
    assert_eq!(shrink["final_failure"]["kind"], "AdapterOkViolated");
    assert!(shrink["shrink_steps"].as_u64().unwrap() >= 20);
    assert_eq!(shrink["original_input"]["bytes"], 64);
    assert_eq!(shrink["shrunk_input"]["bytes"], 1);
    assert_eq!(
        shrink["original_input"]["ledger"]["services"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        shrink["shrunk_input"]["ledger"]["services"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(shrink["shrunk_input"]["ledger"]["app_pool_bytes"], 1);
    assert_eq!(shrink["shrunk_input"]["pool"], "App");
    assert_eq!(
        shrink["final_failure"]["inout_after"]["ledger"]["app_reserved"],
        1
    );

    // 4. Replaying saved corpus via `check --corpus` catches it immediately.
    let (c_rep, j_rep) = run_json(&[
        "check",
        &v1,
        &inplace,
        "--target",
        "reserve_buggy_partial_write",
        "--corpus",
        &corpus,
    ]);
    assert_eq!(c_rep, 1, "corpus replay must falsify: {j_rep}");
    assert_eq!(j_rep["corpus_replayed"], 1);
    assert_eq!(j_rep["failure"]["kind"], "AdapterOkViolated");
}

#[test]
fn t5_prove_and_audit_no_cache_verify_vpf_and_alethe_vcl_k2_v2_certs() {
    let tmp = Scratch::new("t5");
    let v1 = example_path("v1.vch");
    let inplace = example_path("inplace.vch");
    let pgc_vpf = example_path("proofs/plan_grant_checked.vpf");
    let pgb_alethe = example_path("proofs/plan_grant_bounds.alethe");
    let rs_vpf = example_path("proofs/reserve_soundness.vpf");

    let pgc_cert = tmp.path("plan_grant_checked.vcert");
    let pgb_cert = tmp.path("plan_grant_bounds.vcert");
    let rs_cert = tmp.path("reserve_soundness.vcert");

    // 1. `.vpf` proof of `plan_grant_checked` (`CheckedConstruct` + `ContractEnsures`).
    let (cp1, jp1) = run_json(&["prove", &v1, "--proof", &pgc_vpf, "--cert-out", &pgc_cert]);
    assert_eq!(cp1, 0, "plan_grant_checked.vpf prove failed: {jp1}");
    assert_eq!(jp1["vcl_version"], VCL_VERSION);
    let certs1 = jp1["certificates"].as_array().unwrap();
    assert_eq!(certs1.len(), 3);
    assert_eq!(certs1[0]["vcl_version"], "vcl-k2-v2");
    assert_eq!(certs1[0]["property_kind"], "CheckedConstruct");
    assert_eq!(certs1[1]["property_kind"], "ContractEnsures");
    assert_eq!(certs1[2]["property_kind"], "ContractEnsures");

    let (ca1, ja1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_grant_checked",
        "--proof",
        &pgc_vpf,
        "--cert",
        &pgc_cert,
        &v1,
    ]);
    assert_eq!(ca1, 0, "plan_grant_checked audit failed: {ja1}");
    assert_eq!(ja1["admitted"], true);
    assert_eq!(ja1["verified_cert_file"], pgc_cert);
    assert!(
        ja1["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty(),
        "{ja1}"
    );

    // 2. Alethe 2.0 proof of `plan_grant_bytes_model` (`ensures_0`).
    let (cp2, jp2) = run_json(&[
        "prove",
        &v1,
        "--target",
        "plan_grant_bytes_model",
        "--obligation",
        "ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model",
        "--alethe",
        &pgb_alethe,
        "--cert-out",
        &pgb_cert,
    ]);
    assert_eq!(cp2, 0, "plan_grant_bounds.alethe prove failed: {jp2}");
    assert_eq!(jp2["certificates"][0]["vcl_version"], "vcl-k2-v2");
    assert_eq!(
        jp2["certificates"][0]["proof_source"],
        "alethe-reconstructed"
    );
    assert!(jp2["alethe_steps_reconstructed"].as_u64().unwrap() >= 45);
    let trusted: Vec<&str> = jp2["trusted_dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        !trusted
            .iter()
            .any(|d| d.contains("alethe") || d.contains("cvc5")),
        "untrusted solver/reconstructor leaked into trusted_dependencies: {trusted:?}"
    );

    let (ca2, ja2) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "plan_grant_bytes_model",
        "--alethe",
        &pgb_alethe,
        "--obligation",
        "ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model",
        "--cert",
        &pgb_cert,
        &v1,
    ]);
    assert_eq!(ca2, 0, "plan_grant_bytes_model Alethe audit failed: {ja2}");
    assert_eq!(ja2["verified_cert_file"], pgb_cert);
    assert_eq!(
        ja2["covered_obligations"][0]["obligation_id"],
        "ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model"
    );

    // 3. `.vpf` proof of `reserve_guarded` `CheckerSoundness` (`ensures_0` + `conservation_and_bounds`).
    let (cp3, jp3) = run_json(&[
        "prove",
        &v1,
        &inplace,
        "--proof",
        &rs_vpf,
        "--cert-out",
        &rs_cert,
    ]);
    assert_eq!(cp3, 0, "reserve_soundness.vpf prove failed: {jp3}");
    let certs3 = jp3["certificates"].as_array().unwrap();
    assert_eq!(certs3.len(), 2);
    assert_eq!(certs3[0]["property_kind"], "CheckerSoundness");
    assert_eq!(certs3[1]["property_kind"], "CheckerSoundness");

    let (ca3, ja3) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "reserve_guarded",
        "--proof",
        &rs_vpf,
        "--cert",
        &rs_cert,
        &v1,
        &inplace,
    ]);
    assert_eq!(ca3, 0, "reserve_guarded audit failed: {ja3}");
    assert_eq!(ja3["verified_cert_file"], rs_cert);
    let rt_obs = ja3["runtime_checked_obligations"].as_array().unwrap();
    assert_eq!(
        rt_obs
            .iter()
            .filter(|r| r["status"] == "RuntimeChecked (ProvedChecker)")
            .count(),
        2,
        "expected both CheckerSoundness obligations to upgrade to ProvedChecker: {ja3}"
    );
}

#[test]
fn t6_codegen_fail_closed_checked_gate_and_verify_runtime_fallback() {
    let tmp = Scratch::new("t6");
    let v1 = example_path("v1.vch");
    let inplace = example_path("inplace.vch");
    let pgc_vpf = example_path("proofs/plan_grant_checked.vpf");

    // 1. Bare `codegen` without `--proof` fails closed (E0301) due to unproved `Checked::from_proved`.
    let should_not_exist = tmp.path("should_not_exist.rs");
    let (c_fail, j_fail) = run_json(&[
        "codegen",
        &v1,
        &inplace,
        "--target",
        "rust",
        "-o",
        &should_not_exist,
    ]);
    assert_eq!(c_fail, 2, "unproved Checked codegen must fail: {j_fail}");
    assert_eq!(j_fail["diagnostics"][0]["code"], "E0301");
    assert!(!PathBuf::from(&should_not_exist).exists());

    // 2. Passing `--proof plan_grant_checked.vpf` passes the gate and emits verified Rust.
    let gen_path = tmp.path("cart_mem_gen.rs");
    let (c_ok, j_ok) = run_json(&[
        "codegen", &v1, &inplace, "--target", "rust", "--proof", &pgc_vpf, "-o", &gen_path,
    ]);
    assert_eq!(c_ok, 0, "verified codegen failed: {j_ok}");
    assert_eq!(j_ok["vir_version"], VIR_VERSION);
    assert_eq!(j_ok["wrappers"], serde_json::json!(["reserve_guarded"]));
    let rust_src = fs::read_to_string(&gen_path).unwrap();
    assert!(rust_src.contains("#![forbid(unsafe_code)]"));

    // 3. Compile and run Rust harness exercising `Checked`, `reserve_guarded_checked` fallback,
    //    and bare `reserve_buggy_partial_write` dirty mutation.
    let harness = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    // Checked non-negative grant construction and usage
    let cap = __vouch_checked::Checked::<Int, __VouchPred_is_nonneg>::check(int(512)).unwrap();
    let min_req = __vouch_checked::Checked::<Int, __VouchPred_is_nonneg>::check(int(64)).unwrap();
    let pref_zero = __vouch_checked::Checked::<Int, __VouchPred_is_nonneg>::check(int(0)).unwrap();
    let grant = plan_grant_checked(&cap, &min_req, &pref_zero);
    assert_eq!(grant.value(), &int(512));

    let svcs = vec![
        SvcPolicy { svc_id: 1, max_app_bytes: int(400), allow_system: true, allow_background: false },
        SvcPolicy { svc_id: 2, max_app_bytes: int(150), allow_system: false, allow_background: true },
    ];
    let l0 = empty_ledger(&int(512), &int(512), &int(256), &int(128), &svcs);
    let MemOutcome::Ok(mut ledger) = activate_app_impl(&l0, &int(1), &int(64), &int(0)) else {
        panic!("activate failed");
    };

    // Valid reserve succeeds -> CandidateAccepted
    let mut obs_ok = RecordingObserver::new();
    let st_ok = reserve_guarded_checked(&mut ledger, &int(1), 1u64, &MemPool::App, &int(120), &mut obs_ok)
        .expect("valid reserve succeeds");
    assert_eq!(st_ok, MemReserveStatus::Ok(1u64));
    assert_eq!(ledger.app_reserved, int(120));
    assert!(matches!(
        obs_ok.events(),
        [WitnessEvent::CandidateAccepted { candidate: "reserve_guarded", .. }]
    ));

    // Per-service quota failure (svc 2 max_app_bytes = 150, request = 200):
    // - `reserve_guarded_checked` catches `AdapterOkFailed` via `CowStage`, leaves `ledger` untouched,
    //   and falls back to `reserve_inplace` -> `Ok(ErrQuota)`!
    let snapshot_before_fail = ledger.clone();
    let mut obs_fb = RecordingObserver::new();
    let st_fb = reserve_guarded_checked(&mut ledger, &int(1), 2u64, &MemPool::App, &int(200), &mut obs_fb)
        .expect("fallback recovers cleanly");
    assert_eq!(st_fb, MemReserveStatus::ErrQuota);
    assert_eq!(ledger, snapshot_before_fail, "guarded ledger must remain byte-for-byte untouched");
    assert!(matches!(
        obs_fb.events(),
        [
            WitnessEvent::CandidateFailed {
                candidate: "reserve_guarded",
                reason: WitnessFailureReason::AdapterOkFailed,
                ..
            },
            WitnessEvent::FallbackSucceeded {
                candidate: "reserve_guarded",
                fallback: "reserve_inplace",
                ..
            }
        ]
    ));

    // Bare unguarded `reserve_buggy_partial_write` faithfully leaves `app_reserved` dirty (320 instead of 120)!
    let mut dirty = snapshot_before_fail;
    let st_dirty = reserve_buggy_partial_write(&mut dirty, &int(1), 2u64, &MemPool::App, &int(200));
    assert_eq!(st_dirty, MemReserveStatus::ErrQuota);
    assert_eq!(dirty.app_reserved, int(320));
    assert!(!ledger_invariant(&dirty));

    println!("T6_OK");
}
"#;
    let out = compile_and_run_rust_harness(&rust_src, harness)
        .unwrap_or_else(|e| panic!("T6 rustc compile/run failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T6_OK"), "stdout={}", out.stdout);
}

#[test]
fn t7_live_c11_cart_mem_differential_trace() {
    let cartos_root = std::env::var_os("CARTOS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root().parent().unwrap().join("cartos"));
    let cart_mem_c = cartos_root.join("core/src/cart_mem.c");

    if !cart_mem_c.exists() {
        if std::env::var("VOUCH_REQUIRE_CARTOS").as_deref() == Ok("1") {
            panic!(
                "VOUCH_REQUIRE_CARTOS=1 is set, but CartOS reference C source was not found at {}",
                cart_mem_c.display()
            );
        }
        eprintln!(
            "skipping live C11 differential test: {} not found (set VOUCH_REQUIRE_CARTOS=1 to require)",
            cart_mem_c.display()
        );
        return;
    }

    let tmp = Scratch::new("t7_c11_diff");

    // 1. Write and compile the C11 differential driver into `tmp` (NEVER inside `cartos`).
    let c_driver_path = tmp.path("diff_driver.c");
    let c_bin_path = tmp.path("diff_driver");
    let c_driver_src = r#"
#include "cart_mem_internal.h"
#include <stdio.h>
#include <string.h>

static void noop_lock(void *ctx) { (void)ctx; }
static void noop_unlock(void *ctx) { (void)ctx; }

static void emit_step(const char *tag, cart_err_t err, uint64_t extra, const cart_mem_ledger_t *l) {
    const cart_mem_stats_t *s = &l->stats;
    printf("%s err=%d extra=%llu app_gen=%u grant=%u "
           "act=%u/%u/%u app=%u/%u/%u sys=%u/%u/%u bg=%u/%u/%u stopping=%d\n",
           tag,
           (int)err,
           (unsigned long long)extra,
           s->app_gen,
           s->grant_bytes,
           s->active.reserved_bytes, s->active.committed_bytes, s->active.peak_bytes,
           s->app_pool.reserved_bytes, s->app_pool.committed_bytes, s->app_pool.peak_bytes,
           s->system.reserved_bytes, s->system.committed_bytes, s->system.peak_bytes,
           s->background.reserved_bytes, s->background.committed_bytes, s->background.peak_bytes,
           l->stopping ? 1 : 0);
}

int main(void) {
    const cart_service_t svc1 = {
        .name = "svc.one",
        .version = 1,
        .memory = { .max_app_bytes = 400, .allow_system = true, .allow_background = false },
    };
    const cart_service_t svc2 = {
        .name = "svc.two",
        .version = 1,
        .memory = { .max_app_bytes = 150, .allow_system = false, .allow_background = true },
    };
    const cart_service_t *services[CART_SERVICE_CAP] = { &svc1, &svc2 };

    const cart_host_cfg_t cfg = {
        .sys = { .ctx = NULL, .lock_fn = noop_lock, .unlock_fn = noop_unlock },
        .supported_abi_ver = 1,
        .memory = {
            .max_app_host_bytes = 512,
            .app_pool_bytes = 512,
            .system_pool_bytes = 256,
            .background_pool_bytes = 128,
        },
    };

    cart_mem_ledger_t l;
    memset(&l, 0, sizeof(l));
    l.cfg = &cfg;
    l.services = services;

    // 4 plan checks
    struct { uint32_t min_b; uint32_t pref_b; const char *tag; } plan_cases[4] = {
        { 64, 0, "PLAN_01_PREF0" },
        { 64, 900, "PLAN_02_CAPPED" },
        { 600, 600, "PLAN_03_QUOTA" },
        { 100, 50, "PLAN_04_INVALID" },
    };
    for (int i = 0; i < 4; ++i) {
        cart_manifest_t m;
        memset(&m, 0, sizeof(m));
        memcpy(m.id, "app.test", 8);
        m.resources.host_memory_min_bytes = plan_cases[i].min_b;
        m.resources.host_memory_preferred_bytes = plan_cases[i].pref_b;
        cart_preflight_diag_t diag;
        uint32_t grant = 0;
        cart_err_t perr = cart_mem_plan(&cfg.memory, &m, &diag, &grant);
        printf("%s err=%d grant=%u\n", plan_cases[i].tag, (int)perr, grant);
    }

    cart_mem_ticket_t t1 = 0, t2 = 0, t3 = 0, t4 = 0, t5 = 0, tmp_t = 0;
    cart_err_t err;

    // 1. Edge 1: activate Gen 1 with pref=0 -> full cap 512
    err = cart_mem_activate_locked(&l, 1, &(cart_resource_req_t){ 100, 0 });
    emit_step("STEP_01_ACT1_PREF0", err, 0, &l);

    // 2. Busy activate while Gen 1 active
    err = cart_mem_activate_locked(&l, 2, &(cart_resource_req_t){ 64, 128 });
    emit_step("STEP_02_ACT2_BUSY", err, 0, &l);

    // 3. Reserve APP on svc1 (200) -> t1=1
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 1, 1, CART_MEM_APP }, 200, &t1);
    emit_step("STEP_03_RES_APP_1", err, t1, &l);

    // 4. Per-service Quota on svc2 (160 > 150)
    tmp_t = 0;
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 1, 2, CART_MEM_APP }, 160, &tmp_t);
    emit_step("STEP_04_RES_SVC_QUOTA", err, tmp_t, &l);

    // 5. Reserve APP on svc2 (120) -> t2=2
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 1, 2, CART_MEM_APP }, 120, &t2);
    emit_step("STEP_05_RES_APP_2", err, t2, &l);

    // 6. Commit t1 (200 -> 80), returning 120 unused bytes while peak stays 320
    err = cart_mem_commit(&l, t1, 80);
    emit_step("STEP_06_COMMIT_SHRINK", err, 0, &l);

    // 7. Edge 4: Double commit on t1 with actual=999 > 80 -> CART_ERR_STALE (masks OVERFLOW)
    err = cart_mem_commit(&l, t1, 999);
    emit_step("STEP_07_DOUBLE_COMMIT_STALE", err, 0, &l);

    // 8. Reserve SYSTEM on svc1 (100) -> t3=3
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 0, 1, CART_MEM_SYSTEM }, 100, &t3);
    emit_step("STEP_08_RES_SYS", err, t3, &l);

    // 9. Denied BACKGROUND on svc1
    tmp_t = 0;
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 0, 1, CART_MEM_BACKGROUND }, 50, &tmp_t);
    emit_step("STEP_09_RES_BG_DENIED", err, tmp_t, &l);

    // 10. Reserve BACKGROUND on svc2 (64) -> t4=4
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 0, 2, CART_MEM_BACKGROUND }, 64, &t4);
    emit_step("STEP_10_RES_BG", err, t4, &l);

    // 11. Retire Gen 1 (shutdown = false): active cleared, app_pool retains 200 (120 res + 80 com)
    cart_mem_retire_locked(&l, false);
    emit_step("STEP_11_RETIRE_SOFT", CART_OK, 0, &l);

    // 12. Edge 2b: Activate Gen 2 with min=400 <= cap(512), residual=312 < 400 -> CART_ERR_BUSY
    err = cart_mem_activate_locked(&l, 2, &(cart_resource_req_t){ 400, 512 });
    emit_step("STEP_12_ACT2_TRANSIENT_BUSY", err, 0, &l);

    // 13. Edge 2a: Activate Gen 2 with min=600 > cap(512) -> CART_ERR_QUOTA
    err = cart_mem_activate_locked(&l, 2, &(cart_resource_req_t){ 600, 600 });
    emit_step("STEP_13_ACT2_STATIC_QUOTA", err, 0, &l);

    // 14. Edge 3: Activate Gen 2 with min=200, pref=512 -> shrunk grant_bytes = 312
    err = cart_mem_activate_locked(&l, 2, &(cart_resource_req_t){ 200, 512 });
    emit_step("STEP_14_ACT2_SHRUNK_GRANT", err, 0, &l);

    // 15. Reserve APP on Gen 2 svc1 (150) -> t5=5
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 2, 1, CART_MEM_APP }, 150, &t5);
    emit_step("STEP_15_RES_GEN2", err, t5, &l);

    // 16. Commit Gen 1's retired t2 (120 -> 100) while Gen 2 is active -> active isolated!
    err = cart_mem_commit(&l, t2, 100);
    emit_step("STEP_16_COMMIT_RETIRED_T2", err, 0, &l);

    // 17. Release Gen 1's t1 (80) -> app_pool drops, Gen 2 grant_bytes remains 312
    err = cart_mem_release(&l, t1);
    emit_step("STEP_17_RELEASE_GEN1_T1", err, 0, &l);

    // 18. Edge 3: Reserve 170 on Gen 2 (150 + 170 = 320 > shrunk grant 312, even though app_pool has 262 free) -> QUOTA
    tmp_t = 0;
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 2, 1, CART_MEM_APP }, 170, &tmp_t);
    emit_step("STEP_18_GEN2_SHRUNK_QUOTA", err, tmp_t, &l);

    // 19. Edge 5: Retire(shutdown = true) sets stopping = true
    cart_mem_retire_locked(&l, true);
    emit_step("STEP_19_RETIRE_SHUTDOWN", CART_OK, 0, &l);

    // 20. Edge 5: Activate during shutdown -> CART_ERR_STALE
    err = cart_mem_activate_locked(&l, 3, &(cart_resource_req_t){ 64, 0 });
    emit_step("STEP_20_SHUTDOWN_ACT_STALE", err, 0, &l);

    // 21. Edge 5: Reserve SYSTEM during shutdown -> CART_ERR_STALE
    tmp_t = 0;
    err = cart_mem_reserve(&l, (cart_mem_account_t){ 0, 1, CART_MEM_SYSTEM }, 10, &tmp_t);
    emit_step("STEP_21_SHUTDOWN_RES_STALE", err, tmp_t, &l);

    // 22. Edge 5: Commit t5 (150 -> 90) STILL succeeds during shutdown!
    err = cart_mem_commit(&l, t5, 90);
    emit_step("STEP_22_SHUTDOWN_COMMIT_OK", err, 0, &l);

    // 23. Release t2, t3, t4, t5 -> all pools drain to 0/0
    err = cart_mem_release(&l, t2);
    emit_step("STEP_23_REL_T2", err, 0, &l);
    err = cart_mem_release(&l, t3);
    emit_step("STEP_24_REL_T3", err, 0, &l);
    err = cart_mem_release(&l, t4);
    emit_step("STEP_25_REL_T4", err, 0, &l);
    err = cart_mem_release(&l, t5);
    emit_step("STEP_26_REL_T5", err, 0, &l);

    // 24. Double release t5 -> CART_ERR_STALE
    err = cart_mem_release(&l, t5);
    emit_step("STEP_27_DOUBLE_REL_STALE", err, 0, &l);

    return 0;
}
"#;
    fs::write(&c_driver_path, c_driver_src).unwrap();

    let core_src_inc = cartos_root.join("core/src");
    let core_inc = cartos_root.join("core/include");
    let abi_inc = cartos_root.join("abi/include");
    let cc_out = Command::new("cc")
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-I")
        .arg(&core_src_inc)
        .arg("-I")
        .arg(&core_inc)
        .arg("-I")
        .arg(&abi_inc)
        .arg(&cart_mem_c)
        .arg(&c_driver_path)
        .arg("-o")
        .arg(&c_bin_path)
        .output()
        .expect("failed to invoke C compiler `cc`");
    assert!(
        cc_out.status.success(),
        "C11 compilation of cart_mem.c failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let c_run = Command::new(&c_bin_path)
        .output()
        .expect("failed to run C11 differential driver");
    assert!(
        c_run.status.success(),
        "C11 driver exited {:?}: stderr={}",
        c_run.status.code(),
        String::from_utf8_lossy(&c_run.stderr)
    );
    let c_trace = String::from_utf8(c_run.stdout).unwrap();

    // 2. Generate verified Rust from `v1.vch` + `inplace.vch` and execute the exact same trace.
    let v1 = example_path("v1.vch");
    let inplace = example_path("inplace.vch");
    let pgc_vpf = example_path("proofs/plan_grant_checked.vpf");
    let (c_cg, j_cg) = run_json(&[
        "codegen", &v1, &inplace, "--target", "rust", "--proof", &pgc_vpf,
    ]);
    assert_eq!(c_cg, 0, "codegen failed: {j_cg}");
    let rust_src = j_cg["source"].as_str().unwrap();

    let rust_harness = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn err_code(e: &MemErr) -> i32 {
    match e {
        MemErr::Invalid => -1,
        MemErr::Busy => -4,
        MemErr::Denied => -5,
        MemErr::Overflow => -6,
        MemErr::Stale => -9,
        MemErr::Quota => -11,
    }
}

fn emit_step(tag: &str, err: i32, extra: u64, l: &MemLedger) {
    assert!(ledger_invariant(l), "{tag}: ledger_invariant failed!");
    println!(
        "{tag} err={err} extra={extra} app_gen={} grant={} act={}/{}/{} app={}/{}/{} sys={}/{}/{} bg={}/{}/{} stopping={}",
        l.app_gen,
        l.grant_bytes,
        l.active_reserved,
        l.active_committed,
        l.active_peak,
        l.app_reserved,
        l.app_committed,
        l.app_peak,
        l.sys_reserved,
        l.sys_committed,
        l.sys_peak,
        l.bg_reserved,
        l.bg_committed,
        l.bg_peak,
        if l.stopping { 1 } else { 0 },
    );
}

fn run_plan(tag: &str, cap: i64, min_b: i64, pref_b: i64) {
    if pref_b != 0 && pref_b < min_b {
        println!("{tag} err=-1 grant=0");
    } else if cap < min_b {
        println!("{tag} err=-11 grant=0");
    } else {
        let g = plan_grant_bytes_model(&int(cap), &int(min_b), &int(pref_b));
        println!("{tag} err=0 grant={g}");
    }
}

fn apply_activate(tag: &str, l: &mut MemLedger, g: i64, min_b: i64, pref_b: i64) {
    match activate_app_impl(l, &int(g), &int(min_b), &int(pref_b)) {
        MemOutcome::Ok(next) => {
            *l = next;
            emit_step(tag, 0, 0, l);
        }
        MemOutcome::Err(e) => emit_step(tag, err_code(&e), 0, l),
        MemOutcome::Reserved((_, _)) => unreachable!(),
    }
}

fn apply_reserve(
    tag: &str,
    l: &mut MemLedger,
    app_gen: i64,
    svc_id: u64,
    pool: i64,
    bytes: i64,
    out_ticket: &mut u64,
) {
    let mpool = match pool {
        0 => MemPool::App,
        1 => MemPool::System,
        2 => MemPool::Background,
        other => panic!("unexpected pool {other}"),
    };
    let model_out = reserve_ticket_impl(l, &int(app_gen), svc_id, &mpool, &int(bytes));

    // Cross-check `@verify` `reserve_guarded_checked` (CowStage + fallback) produces identical status + ledger!
    let mut guarded_l = l.clone();
    let mut obs = RecordingObserver::new();
    let guarded_status = reserve_guarded_checked(
        &mut guarded_l,
        &int(app_gen),
        svc_id,
        &mpool,
        &int(bytes),
        &mut obs,
    )
    .expect("reserve_guarded fallback must always succeed");

    match (model_out, guarded_status) {
        (MemOutcome::Reserved((next, t)), MemReserveStatus::Ok(gt)) => {
            assert_eq!(t, gt);
            assert_eq!(next, guarded_l);
            *l = next;
            *out_ticket = t;
            emit_step(tag, 0, t, l);
        }
        (MemOutcome::Err(e), st) => {
            let expected_st = match e {
                MemErr::Invalid => MemReserveStatus::ErrInvalid,
                MemErr::Busy => MemReserveStatus::ErrBusy,
                MemErr::Denied => MemReserveStatus::ErrDenied,
                MemErr::Overflow => MemReserveStatus::ErrOverflow,
                MemErr::Stale => MemReserveStatus::ErrStale,
                MemErr::Quota => MemReserveStatus::ErrQuota,
            };
            assert_eq!(st, expected_st);
            assert_eq!(*l, guarded_l);
            emit_step(tag, err_code(&e), 0, l);
        }
        other => panic!("{tag}: model vs guarded mismatch: {other:?}"),
    }
}

fn apply_commit(tag: &str, l: &mut MemLedger, ticket: u64, actual: i64) {
    match commit_ticket_impl(l, ticket, &int(actual)) {
        MemOutcome::Ok(next) => {
            *l = next;
            emit_step(tag, 0, 0, l);
        }
        MemOutcome::Err(e) => emit_step(tag, err_code(&e), 0, l),
        MemOutcome::Reserved((_, _)) => unreachable!(),
    }
}

fn apply_release(tag: &str, l: &mut MemLedger, ticket: u64) {
    match release_ticket_impl(l, ticket) {
        MemOutcome::Ok(next) => {
            *l = next;
            emit_step(tag, 0, 0, l);
        }
        MemOutcome::Err(e) => emit_step(tag, err_code(&e), 0, l),
        MemOutcome::Reserved((_, _)) => unreachable!(),
    }
}

fn main() {
    run_plan("PLAN_01_PREF0", 512, 64, 0);
    run_plan("PLAN_02_CAPPED", 512, 64, 900);
    run_plan("PLAN_03_QUOTA", 512, 600, 600);
    run_plan("PLAN_04_INVALID", 512, 100, 50);

    let svcs = vec![
        SvcPolicy { svc_id: 1, max_app_bytes: int(400), allow_system: true, allow_background: false },
        SvcPolicy { svc_id: 2, max_app_bytes: int(150), allow_system: false, allow_background: true },
    ];
    let mut l = empty_ledger(&int(512), &int(512), &int(256), &int(128), &svcs);

    let (mut t1, mut t2, mut t3, mut t4, mut t5, mut tmp_t) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);

    apply_activate("STEP_01_ACT1_PREF0", &mut l, 1, 100, 0);
    apply_activate("STEP_02_ACT2_BUSY", &mut l, 2, 64, 128);
    apply_reserve("STEP_03_RES_APP_1", &mut l, 1, 1, 0, 200, &mut t1);
    apply_reserve("STEP_04_RES_SVC_QUOTA", &mut l, 1, 2, 0, 160, &mut tmp_t);
    apply_reserve("STEP_05_RES_APP_2", &mut l, 1, 2, 0, 120, &mut t2);
    apply_commit("STEP_06_COMMIT_SHRINK", &mut l, t1, 80);
    apply_commit("STEP_07_DOUBLE_COMMIT_STALE", &mut l, t1, 999);
    apply_reserve("STEP_08_RES_SYS", &mut l, 0, 1, 1, 100, &mut t3);
    apply_reserve("STEP_09_RES_BG_DENIED", &mut l, 0, 1, 2, 50, &mut tmp_t);
    apply_reserve("STEP_10_RES_BG", &mut l, 0, 2, 2, 64, &mut t4);

    l = retire_app_impl(&l, false);
    emit_step("STEP_11_RETIRE_SOFT", 0, 0, &l);

    apply_activate("STEP_12_ACT2_TRANSIENT_BUSY", &mut l, 2, 400, 512);
    apply_activate("STEP_13_ACT2_STATIC_QUOTA", &mut l, 2, 600, 600);
    apply_activate("STEP_14_ACT2_SHRUNK_GRANT", &mut l, 2, 200, 512);
    apply_reserve("STEP_15_RES_GEN2", &mut l, 2, 1, 0, 150, &mut t5);
    apply_commit("STEP_16_COMMIT_RETIRED_T2", &mut l, t2, 100);
    apply_release("STEP_17_RELEASE_GEN1_T1", &mut l, t1);
    apply_reserve("STEP_18_GEN2_SHRUNK_QUOTA", &mut l, 2, 1, 0, 170, &mut tmp_t);

    l = retire_app_impl(&l, true);
    emit_step("STEP_19_RETIRE_SHUTDOWN", 0, 0, &l);

    apply_activate("STEP_20_SHUTDOWN_ACT_STALE", &mut l, 3, 64, 0);
    apply_reserve("STEP_21_SHUTDOWN_RES_STALE", &mut l, 0, 1, 1, 10, &mut tmp_t);
    apply_commit("STEP_22_SHUTDOWN_COMMIT_OK", &mut l, t5, 90);

    apply_release("STEP_23_REL_T2", &mut l, t2);
    apply_release("STEP_24_REL_T3", &mut l, t3);
    apply_release("STEP_25_REL_T4", &mut l, t4);
    apply_release("STEP_26_REL_T5", &mut l, t5);
    apply_release("STEP_27_DOUBLE_REL_STALE", &mut l, t5);
}
"#;

    let rust_run = compile_and_run_rust_harness(rust_src, rust_harness)
        .unwrap_or_else(|e| panic!("T7 rustc compile/run failed: {e}"));
    assert_eq!(rust_run.exit_code, 0, "stderr={}", rust_run.stderr);

    let c_lines: Vec<&str> = c_trace.lines().collect();
    let r_lines: Vec<&str> = rust_run.stdout.lines().collect();
    assert_eq!(c_lines.len(), 31, "expected 4 plan + 27 ledger steps in C");
    assert_eq!(
        c_lines, r_lines,
        "C11 cart_mem.c vs Vouch differential mismatch!\n--- C11 ---\n{c_trace}\n--- Vouch ---\n{}",
        rust_run.stdout
    );
}

//! Direction 1 CartVM pilot tests (`examples/cartvm_pilot/`).
//!
//! - Unconditional pure-Vouch tests run in all environments (including CI without
//!   `../cartvm`, `../cartos`, or `riscv32imc-unknown-none-elf`).
//! - Cross-repo RV32IMC -> `cart_pack.py` -> `cartvm.c` tests run automatically when
//!   all prerequisites are installed, fail hard if `VOUCH_REQUIRE_CARTVM=1` is set
//!   and any prerequisite is missing, and skip cleanly otherwise.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::compile_and_run_rust_harness;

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

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("{prefix}_{}_{}", std::process::id(), id));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[test]
fn t01_pilot_core_kernel_checks_and_defective_detection() {
    let pilot_vch = repo_root().join("examples/cartvm_pilot/pilot_core.vch");
    let vch_str = pilot_vch.to_str().unwrap();

    // Tier A: pure u64 checked arithmetic passes kernel dual-verification.
    let (c_u64, j_u64) = run_json(&["check", vch_str, "--target", "calc_grant_u64", "--kernel"]);
    assert_eq!(c_u64, 0, "calc_grant_u64 --kernel failed: {j_u64}");
    assert_eq!(j_u64["finding"], "BoundedPassed");
    assert_eq!(j_u64["decisions_checked"], 2);

    // Tier B: pure BigInt scalar arithmetic passes kernel dual-verification.
    let (c_int, j_int) = run_json(&[
        "check",
        vch_str,
        "--target",
        "calc_grant_bigint",
        "--kernel",
    ]);
    assert_eq!(c_int, 0, "calc_grant_bigint --kernel failed: {j_int}");
    assert_eq!(j_int["finding"], "BoundedPassed");
    assert_eq!(j_int["decisions_checked"], 1);

    // Tier C safe fallback: passes kernel dual-verification + AdapterOk.
    let (c_safe, j_safe) = run_json(&[
        "check",
        vch_str,
        "--target",
        "apply_charges_safe",
        "--kernel",
    ]);
    assert_eq!(c_safe, 0, "apply_charges_safe --kernel failed: {j_safe}");
    assert_eq!(j_safe["finding"], "BoundedPassed");
    assert_eq!(j_safe["decisions_checked"], 2);

    // Tier C defective candidate: kernel catches AdapterOkViolated on svc = 99.
    let (c_fast, j_fast) = run_json(&[
        "check",
        vch_str,
        "--target",
        "apply_charges_fast",
        "--kernel",
    ]);
    assert_eq!(
        c_fast, 1,
        "apply_charges_fast --kernel must report Falsified: {j_fast}"
    );
    assert_eq!(j_fast["finding"], "Falsified");
    assert_eq!(j_fast["failure"]["kind"], "AdapterOkViolated");
    assert_eq!(j_fast["failure"]["raw_return"], "Rejected");
    assert_eq!(j_fast["failure"]["adapter_ok"], false);
    assert_eq!(
        j_fast["failure"]["inout_after"]["accounts"],
        serde_json::json!({ "1": 128, "2": 512, "3": 256 })
    );
}

#[test]
fn t02_pilot_core_codegen_no_std_and_host_harness_e2e() {
    // Ensure `vouch_rt` is linked as a dev-dependency so `libvouch_rt-*.rlib` is present.
    assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

    let root = repo_root();
    let pilot_vch = root.join("examples/cartvm_pilot/pilot_core.vch");
    let committed_gen = root.join("examples/cartvm_pilot/guest/vouch_gen/src/lib.rs");
    let tmp = TempDirGuard::new("vouch_cartvm_codegen");
    let out_rs = tmp.path().join("pilot_gen.rs");

    let (code_cg, j_cg) = run_json(&[
        "codegen",
        pilot_vch.to_str().unwrap(),
        "--target",
        "rust",
        "-o",
        out_rs.to_str().unwrap(),
    ]);
    assert_eq!(code_cg, 0, "codegen failed: {j_cg}");

    let generated = fs::read_to_string(&out_rs).expect("read generated Rust");
    assert!(generated.starts_with("#![forbid(unsafe_code)]\n"));
    assert!(generated.contains("#![no_std]\n"));
    assert!(generated.contains("extern crate alloc;"));
    assert!(generated.contains("use vouch_rt::*;"));
    assert!(!generated.contains("HashMap"));

    let committed =
        fs::read_to_string(&committed_gen).expect("read committed vouch_gen/src/lib.rs");
    assert_eq!(
        generated, committed,
        "examples/cartvm_pilot/guest/vouch_gen/src/lib.rs is out of sync with pilot_core.vch"
    );

    let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn mk_accounts() -> BTreeMap<u64, Int> {
    let mut m = BTreeMap::new();
    m.insert(1u64, int(1024));
    m.insert(2u64, int(512));
    m.insert(3u64, int(256));
    m
}

fn main() {
    // Scenario 1: Tier A (pure u64)
    assert_eq!(calc_grant_u64(4096, 2048, 512, 1024, 0), 2048);
    assert_eq!(calc_grant_u64(1024, 2048, 2048, 512, 0), 0);

    // Scenario 2: Tier B (BigInt)
    assert_eq!(
        calc_grant_bigint(&int(4096), &int(2048), &int(512), &int(1024), &int(0)),
        int(2048)
    );

    // Scenario 3: Tier C happy path (svc = 1) -> CandidateAccepted
    let mut acc_ok = mk_accounts();
    let mut obs = RecordingObserver::new();
    let st_ok = apply_charges_fast_checked(&mut acc_ok, 1u64, &int(128), &int(2048), &mut obs);
    assert_eq!(st_ok, Ok(Status::Committed));
    assert_eq!(acc_ok.get(&1), Some(&int(1152)));
    assert_eq!(acc_ok.get(&2), Some(&int(512)));
    assert_eq!(acc_ok.get(&3), Some(&int(256)));
    assert_eq!(
        obs.events(),
        &[WitnessEvent::CandidateAccepted {
            candidate: "apply_charges_fast",
            touched_keys: 1,
        }]
    );

    // Scenario 4: Tier C defective trigger (svc = 99) -> AdapterOkFailed + FallbackSucceeded, map untouched
    let orig = mk_accounts();
    let mut acc_bad = orig.clone();
    obs.clear();
    let st_bad = apply_charges_fast_checked(&mut acc_bad, 99u64, &int(128), &int(2048), &mut obs);
    assert_eq!(st_bad, Ok(Status::Rejected));
    assert_eq!(acc_bad, orig);
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "apply_charges_fast",
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: 1,
            },
            WitnessEvent::FallbackSucceeded {
                candidate: "apply_charges_fast",
                fallback: "apply_charges_safe",
                touched_keys: 0,
            },
        ]
    );
    println!("PILOT_PURE_VOUCH_OK");
}
"#;

    let run = compile_and_run_rust_harness(&generated, harness)
        .unwrap_or_else(|e| panic!("pilot harness compile/run failed:\n{e}"));
    assert_eq!(
        run.exit_code, 0,
        "stdout:\n{}\nstderr:\n{}",
        run.stdout, run.stderr
    );
    assert!(run.stdout.contains("PILOT_PURE_VOUCH_OK"));
}

#[test]
fn t03_pilot_manifest_json_valid() {
    let manifest_path = repo_root().join("examples/cartvm_pilot/manifest.json");
    let raw = fs::read_to_string(&manifest_path).expect("read manifest.json");
    let val: Value = serde_json::from_str(&raw).expect("parse manifest.json");
    assert_eq!(val["id"], "vouch_pilot");
    assert_eq!(val["name"], "Vouch Pilot");
    assert_eq!(val["runtime"]["abi"], 1);
    assert!(val["runtime"]["ram_bytes"].as_u64().unwrap() >= 98304);
}

struct CrossRepoPrereqs {
    cartvm_c: PathBuf,
    cartvm_inc: PathBuf,
    cart_pack_py: PathBuf,
}

fn resolve_cross_repo_prereqs() -> Option<CrossRepoPrereqs> {
    let root = repo_root();
    let projects_dir = root.parent()?;
    let cartvm_c = projects_dir.join("cartvm/src/cartvm.c");
    let cartvm_inc = projects_dir.join("cartvm/include");
    let cart_pack_py = projects_dir.join("cartos/tools/cart_pack.py");

    let mut missing = Vec::new();
    if !cartvm_c.is_file() {
        missing.push(format!("missing {}", cartvm_c.display()));
    }
    if !cartvm_inc.join("cartvm.h").is_file() {
        missing.push(format!("missing {}", cartvm_inc.join("cartvm.h").display()));
    }
    if !cart_pack_py.is_file() {
        missing.push(format!("missing {}", cart_pack_py.display()));
    }

    let has_rv32_target = Command::new("rustup")
        .args(["target", "list", "--installed"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .is_some_and(|o| {
            String::from_utf8_lossy(&o.stdout)
                .lines()
                .any(|l| l.trim() == "riscv32imc-unknown-none-elf")
        });
    if !has_rv32_target {
        missing.push("missing rustup target riscv32imc-unknown-none-elf".to_string());
    }

    let has_clang = Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_clang {
        missing.push("missing clang".to_string());
    }

    let has_python3 = Command::new("python3")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !has_python3 {
        missing.push("missing python3".to_string());
    }

    if missing.is_empty() {
        return Some(CrossRepoPrereqs {
            cartvm_c,
            cartvm_inc,
            cart_pack_py,
        });
    }

    let require = std::env::var("VOUCH_REQUIRE_CARTVM")
        .is_ok_and(|v| !v.trim().is_empty() && v.trim() != "0");
    let detail = missing.join("; ");
    if require {
        panic!("VOUCH_REQUIRE_CARTVM=1 is set, but CartVM prerequisites are missing: {detail}");
    }
    eprintln!("skipping CartVM RV32IMC cross-repo test ({detail})");
    None
}

#[test]
fn t04_rv32imc_build_pack_and_execute_cartvm() {
    let Some(prereqs) = resolve_cross_repo_prereqs() else {
        return;
    };

    let root = repo_root();
    let pilot_dir = root.join("examples/cartvm_pilot");
    let guest_dir = pilot_dir.join("guest");
    let manifest_path = pilot_dir.join("manifest.json");
    let host_runner_c = pilot_dir.join("host_runner.c");
    let tmp = TempDirGuard::new("vouch_cartvm_exec");

    // 1. Build RV32IMC cartridge ELF (`--locked --release` from `guest/` so `.cargo/config.toml` applies).
    let build_out = Command::new("cargo")
        .current_dir(&guest_dir)
        .args([
            "build",
            "--locked",
            "--release",
            "--target",
            "riscv32imc-unknown-none-elf",
        ])
        .output()
        .expect("spawn cargo build for riscv32imc-unknown-none-elf");
    assert!(
        build_out.status.success(),
        "RV32IMC guest build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    let elf_path = guest_dir.join("target/riscv32imc-unknown-none-elf/release/cart_app");
    assert!(elf_path.is_file(), "expected ELF at {}", elf_path.display());

    // 2. Pack into `.cart` WITHOUT `--allow-data` via `../cartos/tools/cart_pack.py`.
    let cart_path = tmp.path().join("vouch_pilot.cart");
    let pack_out = Command::new("python3")
        .arg(&prereqs.cart_pack_py)
        .arg(&elf_path)
        .arg("--manifest")
        .arg(&manifest_path)
        .arg("--entry")
        .arg("APP_VOUCH_PILOT")
        .arg("-o")
        .arg(&cart_path)
        .output()
        .expect("spawn cart_pack.py");
    assert!(
        pack_out.status.success(),
        "cart_pack.py failed (without --allow-data):\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&pack_out.stdout),
        String::from_utf8_lossy(&pack_out.stderr)
    );

    // 3. Compile `host_runner.c` against `../cartvm/src/cartvm.c` with strict warnings.
    let runner_bin = tmp.path().join("cartvm_pilot_runner");
    let cc_out = Command::new("clang")
        .args(["-O2", "-Wall", "-Wextra", "-Werror"])
        .arg("-I")
        .arg(&prereqs.cartvm_inc)
        .arg(&host_runner_c)
        .arg(&prereqs.cartvm_c)
        .arg("-o")
        .arg(&runner_bin)
        .output()
        .expect("spawn clang for host_runner.c");
    assert!(
        cc_out.status.success(),
        "clang host_runner.c failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    // 4. Execute scenarios 1..=4 + max_insns=64 slicing determinism check.
    let run_out = Command::new(&runner_bin)
        .arg(&cart_path)
        .output()
        .expect("run cartvm_pilot_runner");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "cartvm_pilot_runner failed (status {:?}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        run_out.status.code()
    );

    assert!(stdout.contains("id=vouch_pilot"), "{stdout}");
    assert!(stdout.contains("data_bytes=0"), "{stdout}");
    assert!(
        stdout.contains("scenario=1 ")
            && stdout.contains("allocs=0 deallocs=0 live_bytes=0 peak_arena_bytes=0")
            && stdout.contains("result_val=2048"),
        "{stdout}"
    );
    assert!(
        stdout.contains("scenario=2 ") && stdout.contains("result_val=2048"),
        "{stdout}"
    );
    assert!(
        stdout.contains("scenario=3 ")
            && stdout.contains("result_code=1 result_val=1152 acc1=1152 acc2=512 acc3=256")
            && stdout.contains("obs[0] kind=CandidateAccepted reason=None touched_keys=1"),
        "{stdout}"
    );
    assert!(
        stdout.contains("scenario=4 ")
            && stdout.contains("result_code=2 result_val=1024 acc1=1024 acc2=512 acc3=256")
            && stdout.contains("obs[0] kind=CandidateFailed reason=AdapterOkFailed touched_keys=1")
            && stdout.contains("obs[1] kind=FallbackSucceeded reason=None touched_keys=0"),
        "{stdout}"
    );
    assert!(
        stdout.contains("slicing_check scenario=4 slice_budget=64")
            && stdout.contains("deterministic=true"),
        "{stdout}"
    );
}

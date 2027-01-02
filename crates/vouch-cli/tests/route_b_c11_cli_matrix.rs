#![forbid(unsafe_code)]
//! CLI integration tests for Route B v0 (`vouch codegen --target c`):
//! - RB-03: Static `Checked::from_proved` admission gate (fail-closed without writing `-o`,
//!   PathFacts auto-discharge, `.vpf` discharge) + CLI `--prefix` & output format checks.
//! - RB-06: Self-contained Route A × Route B differential harness in BOTH `#include` orders
//!   (`A -> B` and `B -> A`) covering `Struct`, `Enum`, `Tuple`, `Option`, `Checked`
//!   (including `spec` predicate), and guarded `match`.
//! - RB-07: Live CartOS `ui_dirty.vch` Route A × Route B differential self-consistency across
//!   all 3 contracts (`clip_rect`, `dirty_bounds`, `dirty_add`) in BOTH include orders,
//!   under `-std=c11 -O2 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic -Wframe-larger-than=512`.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_c::C11_ABI_VERSION;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_route_b_cli_{tag}_{}_{}",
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

fn run_text(args: &[&str]) -> (i32, String, String) {
    let mut full = vec!["vouch"];
    full.extend_from_slice(args);
    let out = run_from_iter(full);
    (out.exit_code, out.stdout, out.stderr)
}

fn compile_and_run_strict_c11(
    dir: &Scratch,
    driver_name: &str,
    extra_flags: &[&str],
    c_source: &str,
) -> String {
    let c_path = dir.path(driver_name);
    let bin_path = dir.path(&format!("{driver_name}.bin"));
    fs::write(&c_path, c_source).unwrap();

    let mut cmd = Command::new("cc");
    cmd.arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wshadow")
        .arg("-Wconversion")
        .arg("-Wpedantic");
    for flag in extra_flags {
        cmd.arg(flag);
    }
    cmd.arg("-I")
        .arg(&dir.0)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path);

    let cc_out = cmd.output().expect("failed to invoke C compiler `cc`");
    assert!(
        cc_out.status.success(),
        "C11 strict compilation failed:\nstdout={}\nstderr={}\nsource=\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        c_source
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("failed to run compiled C11 binary");
    assert!(
        run_out.status.success(),
        "C11 binary exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).unwrap()
}

// =============================================================================
// RB-03: Static `Checked::from_proved` gate & CLI validation
// =============================================================================

#[test]
fn rb03_codegen_c_checked_from_proved_gate_and_cli_validation() {
    let tmp = Scratch::new("rb03");

    // 1. Unproved `Checked::from_proved` MUST fail closed with exit code 2 and NOT write `-o`.
    let unproved_vch = tmp.write(
        "unproved.vch",
        r#"
pub total fn is_nonzero(x: u64) -> bool {
    x > 0u64
}

pub type NonZeroU64 = Checked<u64, is_nonzero>

pub total fn force_nonzero(x: u64) -> NonZeroU64 {
    NonZeroU64::from_proved(if x > 0u64 { x } else { 1u64 })
}
"#,
    );
    let unproved_out = tmp.path("must_not_exist_unproved.h");
    let unproved_out_s = unproved_out.to_string_lossy().into_owned();

    let (code_unp, j_unp) = run_json(&[
        "codegen",
        &unproved_vch,
        "--target",
        "c",
        "--prefix",
        "nz",
        "-o",
        &unproved_out_s,
    ]);
    assert_eq!(
        code_unp, 2,
        "unproved Checked::from_proved must fail: {j_unp}"
    );
    assert!(
        !unproved_out.exists(),
        "failed codegen must NEVER create `-o` file"
    );

    // 2. Providing a valid `.vpf` proof discharges `Checked::from_proved` and emits working C11!
    let vpf_path = tmp.write(
        "force_nonzero.vpf",
        r#"
proof_module force_nz for force_nonzero {
    theorem force_nonzero_site_0 for force_nonzero::checked::checked_0(x: u64):
        is_nonzero(if x > 0u64 then x else 1u64)
    by {
        case_split (x > 0u64) as (h_pos, h_zero) {
            true => {
                rewrite h_pos;
                reduce;
                unfold is_nonzero(x);
                assume h_pos;
            }
            false => {
                rewrite h_zero;
                reduce;
                unfold is_nonzero(1u64);
                have h_1_gt_0: (1u64 > 0u64) == true by {
                    eval_eq;
                }
                rewrite h_1_gt_0;
                reduce;
            }
        }
    }
}
"#,
    );
    let proved_out = tmp.path_str("proved_nz.h");
    let (code_vpf, j_vpf) = run_json(&[
        "codegen",
        &unproved_vch,
        "--target",
        "c",
        "--prefix",
        "nz",
        "--proof",
        &vpf_path,
        "-o",
        &proved_out,
    ]);
    assert_eq!(
        code_vpf, 0,
        "proved Checked::from_proved must succeed: {j_vpf}"
    );
    assert_eq!(j_vpf["command"], "codegen");
    assert_eq!(j_vpf["target"], "c");
    assert_eq!(j_vpf["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_vpf["prefix"], "nz");
    assert_eq!(j_vpf["non_abi_items"], serde_json::json!([]));
    assert!(tmp.path("proved_nz.h").exists());

    let c_proved_driver = r#"
#include "proved_nz.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    nz_checked_is_nonzero_u64_t a = nz_force_nonzero(UINT64_C(0));
    nz_checked_is_nonzero_u64_t b = nz_force_nonzero(UINT64_C(42));
    assert(a.value == UINT64_C(1));
    assert(b.value == UINT64_C(42));
    printf("RB03_VPF_PROVED_OK\n");
    return 0;
}
"#;
    let run_vpf = compile_and_run_strict_c11(&tmp, "proved_nz.c", &["-O2"], c_proved_driver);
    assert!(run_vpf.contains("RB03_VPF_PROVED_OK"));

    // 3. Intra-procedural `PathFacts` auto-discharge succeeds without external proof script!
    let auto_vch = tmp.write(
        "auto_pathfacts.vch",
        r#"
pub total fn is_nonzero(x: u64) -> bool {
    x != 0u64
}

pub type NonZeroU64 = Checked<u64, is_nonzero>

pub total fn try_nonzero(x: u64) -> Option<NonZeroU64> {
    if x == 0u64 {
        None
    } else {
        Some(NonZeroU64::from_proved(x))
    }
}

pub total fn safe_div_u64(a: u64, d: NonZeroU64) -> u64 {
    a / d.value()
}
"#,
    );
    let auto_out = tmp.path_str("auto_pf.h");
    let (code_txt, stdout_txt, stderr_txt) = run_text(&[
        "codegen", &auto_vch, "--target", "c", "--prefix", "pf", "-o", &auto_out,
    ]);
    assert_eq!(code_txt, 0, "stderr={stderr_txt}");
    assert!(
        stdout_txt.contains("codegen c =>")
            && stdout_txt.contains("abi=vouch-c11-abi-v1")
            && stdout_txt.contains("vir=vir-s2-v1")
            && stdout_txt.contains("prefix=pf"),
        "unexpected text summary: {stdout_txt}"
    );

    // Also check stdout emission (omitting `-o`) in both JSON (`source` field) and text mode.
    let (code_stdout_json, j_stdout) = run_json(&["codegen", &auto_vch, "--target", "c"]);
    assert_eq!(code_stdout_json, 0, "{j_stdout}");
    assert_eq!(j_stdout["prefix"], "vouch");
    assert!(
        j_stdout["source"]
            .as_str()
            .unwrap()
            .contains("vouch_try_nonzero")
    );
    let (code_stdout_txt, raw_h, raw_err) = run_text(&["codegen", &auto_vch, "--target", "c"]);
    assert_eq!(code_stdout_txt, 0, "stderr={raw_err}");
    assert!(raw_h.contains("#ifndef VOUCH_VOUCH_C11_CODEGEN_H"));

    let c_auto_driver = r#"
#include "auto_pf.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    pf_opt_checked_is_nonzero_u64_t z = pf_try_nonzero(UINT64_C(0));
    assert(!z.is_some);
    pf_opt_checked_is_nonzero_u64_t d = pf_try_nonzero(UINT64_C(5));
    assert(d.is_some);
    assert(pf_safe_div_u64(UINT64_C(45), d.value) == UINT64_C(9));
    printf("RB03_PATHFACTS_OK\n");
    return 0;
}
"#;
    let run_auto = compile_and_run_strict_c11(&tmp, "auto_pf.c", &["-O2"], c_auto_driver);
    assert!(run_auto.contains("RB03_PATHFACTS_OK"));

    // 4. `--prefix` rejected on `--target rust` and `--target wasm` with exit code 2.
    for non_c_target in ["rust", "wasm"] {
        let forbidden_out = tmp.path(&format!("forbidden_{non_c_target}.rs"));
        let forbidden_s = forbidden_out.to_string_lossy().into_owned();
        let (code, j) = run_json(&[
            "codegen",
            &auto_vch,
            "--target",
            non_c_target,
            "--prefix",
            "foo",
            "-o",
            &forbidden_s,
        ]);
        assert_eq!(
            code, 2,
            "--prefix with --target {non_c_target} must exit 2: {j}"
        );
        assert!(!forbidden_out.exists());
    }

    // 5. Invalid `--prefix` values rejected with exit code 2 and no `-o` created.
    for bad_prefix in ["1bad", "__x", "_Bad", "int", ""] {
        let bad_out = tmp.path("must_not_exist_bad_prefix.h");
        let bad_out_s = bad_out.to_string_lossy().into_owned();
        let (code, j) = run_json(&[
            "codegen", &auto_vch, "--target", "c", "--prefix", bad_prefix, "-o", &bad_out_s,
        ]);
        assert_eq!(code, 2, "invalid prefix '{bad_prefix}' must exit 2: {j}");
        assert!(!bad_out.exists());
    }

    // 6. Unsupported Route B v0 feature (`Int` / `BigInt`) rejected with exit code 2 & no `-o`.
    let bigint_vch = tmp.write(
        "bigint_bad.vch",
        r#"
pub total fn inc_int(x: Int) -> Int {
    x + 1
}
"#,
    );
    let bigint_out = tmp.path("must_not_exist_bigint.h");
    let bigint_out_s = bigint_out.to_string_lossy().into_owned();
    let (code_bi, j_bi) = run_json(&["codegen", &bigint_vch, "--target", "c", "-o", &bigint_out_s]);
    assert_eq!(code_bi, 2, "BigInt must be rejected in Route B v0: {j_bi}");
    assert!(!bigint_out.exists());
}

// =============================================================================
// RB-06: Self-contained Route A × Route B differential test (A->B and B->A)
// =============================================================================

#[test]
fn rb06_self_contained_route_a_times_route_b_both_include_orders() {
    let tmp = Scratch::new("rb06");

    let fixture = tmp.write(
        "demo.vch",
        r#"
pub struct Item {
    active: bool,
    weight: u64,
}

pub enum Cmd {
    Noop,
    Add(u64),
    Pair((Item, Option<u64>)),
}

spec is_pos(x: u64) -> bool {
    x > 0u64
}

pub type PosU64 = Checked<u64, is_pos>

pub struct Res {
    ok: bool,
    score_val: u64,
    checked: Option<PosU64>,
}

contract eval_cmd(cmd: Cmd, limit: u64) -> Res

pub total fn eval_cmd_impl(cmd: Cmd, limit: u64) -> Res implements eval_cmd {
    let score = match cmd {
        Cmd::Noop => 0u64,
        Cmd::Add(n) if n > limit => limit,
        Cmd::Add(n) => n,
        Cmd::Pair((it, None)) if it.active => it.weight,
        Cmd::Pair((it, Some(bonus))) if it.active => {
            if it.weight <= limit && bonus <= limit - it.weight {
                it.weight + bonus
            } else {
                limit
            }
        }
        Cmd::Pair(_) => 0u64,
    };
    let chk = PosU64::check(score);
    match chk {
        None => Res { ok: false, score_val: 0u64, checked: None },
        Some(p) => Res { ok: true, score_val: p.value(), checked: Some(p) },
    }
}

decision DEC_NOOP for eval_cmd@v1 {
    input: (Cmd::Noop, 10u64),
    expect: Res { ok: false, score_val: 0u64, checked: None },
    rationale: "Noop produces zero score and None Checked",
}

decision DEC_ADD_CAPPED for eval_cmd@v1 {
    input: (Cmd::Add(25u64), 10u64),
    expect: Res { ok: true, score_val: 10u64, checked: PosU64::check(10u64) },
    rationale: "Add exceeding limit is capped by guarded match arm",
}

decision DEC_PAIR_ACTIVE_BONUS for eval_cmd@v1 {
    input: (Cmd::Pair((Item { active: true, weight: 4u64 }, Some(3u64))), 10u64),
    expect: Res { ok: true, score_val: 7u64, checked: PosU64::check(7u64) },
    rationale: "Active pair adds bonus within limit",
}

decision DEC_PAIR_INACTIVE for eval_cmd@v1 {
    input: (Cmd::Pair((Item { active: false, weight: 4u64 }, Some(3u64))), 10u64),
    expect: Res { ok: false, score_val: 0u64, checked: None },
    rationale: "Inactive pair falls through guard to wildcard arm",
}
"#,
    );

    let prod_h = tmp.path_str("demo_prod.h");
    let oracle_h = tmp.path_str("demo_oracle.h");

    // 1. Route B: `vouch codegen --target c --prefix demo`
    let (c_prod, j_prod) = run_json(&[
        "codegen", &fixture, "--target", "c", "--prefix", "demo", "-o", &prod_h,
    ]);
    assert_eq!(c_prod, 0, "Route B codegen failed: {j_prod}");
    assert_eq!(j_prod["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_prod["prefix"], "demo");
    assert_eq!(j_prod["non_abi_items"], serde_json::json!([]));

    // 2. Route A: `vouch export-c --prefix demo`
    let (c_ora, j_ora) = run_json(&[
        "export-c",
        &fixture,
        "--target",
        "eval_cmd",
        "--oracle",
        "eval_cmd_impl",
        "--prefix",
        "demo",
        "--max-inputs",
        "24",
        "-o",
        &oracle_h,
    ]);
    assert_eq!(c_ora, 0, "Route A export-c failed: {j_ora}");
    assert_eq!(j_ora["case_counts"]["decision_exact"], 4);
    assert!(j_ora["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    // 3. Test BOTH include orders (`A -> B` and `B -> A`) under strict CartOS flags!
    let make_driver = |includes: &str, tag: &str| {
        format!(
            r#"
{includes}
#include <assert.h>
#include <stdio.h>

int main(void) {{
    assert(DEMO_EVAL_CMD_CASE_COUNT >= 5u);
    size_t checked = 0u;
    for (size_t i = 0u; i < DEMO_EVAL_CMD_CASE_COUNT; ++i) {{
        const demo_eval_cmd_case_t *tc = &demo_eval_cmd_cases[i];
        demo_Res_t actual = demo_eval_cmd_impl(&tc->input.cmd, tc->input.limit);
        assert(demo_eval_cmd_check_output(tc, &actual));
        ++checked;
    }}
    printf("{tag}_OK checked=%zu\n", checked);
    return 0;
}}
"#
        )
    };

    let driver_ab = make_driver(
        "#include \"demo_oracle.h\"\n#include \"demo_prod.h\"",
        "RB06_AB",
    );
    let driver_ba = make_driver(
        "#include \"demo_prod.h\"\n#include \"demo_oracle.h\"",
        "RB06_BA",
    );

    let out_ab = compile_and_run_strict_c11(
        &tmp,
        "rb06_ab.c",
        &["-O2", "-Wframe-larger-than=512"],
        &driver_ab,
    );
    assert!(out_ab.contains("RB06_AB_OK"), "out_ab={out_ab}");

    let out_ba = compile_and_run_strict_c11(
        &tmp,
        "rb06_ba.c",
        &["-O2", "-Wframe-larger-than=512"],
        &driver_ba,
    );
    assert!(out_ba.contains("RB06_BA_OK"), "out_ba={out_ba}");
}

// =============================================================================
// RB-07: Live CartOS `ui_dirty.vch` Route A × Route B full differential test
// =============================================================================

#[test]
fn rb07_live_cartos_ui_dirty_route_a_times_route_b_self_consistency() {
    let cartos_root = std::env::var_os("CARTOS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root().parent().unwrap().join("cartos"));
    let ui_dirty_dir = cartos_root.join("verify/ui_dirty");
    let ui_dirty_vch = ui_dirty_dir.join("specs/ui_dirty.vch");
    let ui_dirty_decisions = ui_dirty_dir.join("decisions");
    let ui_dirty_domain = ui_dirty_dir.join("domain.toml");

    if !ui_dirty_vch.exists() {
        if std::env::var("VOUCH_REQUIRE_CARTOS").as_deref() == Ok("1") {
            panic!(
                "VOUCH_REQUIRE_CARTOS=1 is set, but CartOS ui_dirty.vch was not found at {}",
                ui_dirty_vch.display()
            );
        }
        eprintln!(
            "skipping RB-07 live CartOS ui_dirty.vch test: {} not found (set VOUCH_REQUIRE_CARTOS=1 to require)",
            ui_dirty_vch.display()
        );
        return;
    }

    let tmp = Scratch::new("rb07_ui_dirty");
    let vch_s = ui_dirty_vch.to_string_lossy().into_owned();
    let dec_s = ui_dirty_decisions.to_string_lossy().into_owned();
    let dom_s = ui_dirty_domain.to_string_lossy().into_owned();

    let prod_h = tmp.path_str("ui_dirty_prod.h");
    let clip_h = tmp.path_str("clip_rect_oracle.h");
    let bounds_h = tmp.path_str("dirty_bounds_oracle.h");
    let add_h = tmp.path_str("dirty_add_oracle.h");

    // 1. Generate Route B production header (`--prefix ui_dirty`).
    let (c_prod, j_prod) = run_json(&[
        "codegen", &vch_s, "--target", "c", "--prefix", "ui_dirty", "-o", &prod_h,
    ]);
    assert_eq!(
        c_prod, 0,
        "Route B codegen on ui_dirty.vch failed: {j_prod}"
    );
    assert_eq!(j_prod["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_prod["prefix"], "ui_dirty");
    assert_eq!(j_prod["non_abi_items"], serde_json::json!([]));

    // 2. Export all 3 Route A oracle headers with the exact same `--prefix ui_dirty`.
    // Note: `domain.toml` defines curated rows for `dirty_bounds` & `dirty_add` (`bounds, set, raw, waste_limit`);
    // `clip_rect` (`s, r`) combines all DEC decisions with automatic type-directed sampling.
    let (c_clip, j_clip) = run_json(&[
        "export-c",
        &vch_s,
        "--target",
        "clip_rect",
        "--oracle",
        "clip_rect_impl",
        "--decisions",
        &dec_s,
        "--prefix",
        "ui_dirty",
        "--max-inputs",
        "64",
        "-o",
        &clip_h,
    ]);
    assert_eq!(c_clip, 0, "export-c clip_rect failed: {j_clip}");

    let (c_bounds, j_bounds) = run_json(&[
        "export-c",
        &vch_s,
        "--target",
        "dirty_bounds",
        "--oracle",
        "dirty_bounds_impl",
        "--decisions",
        &dec_s,
        "--domain",
        &dom_s,
        "--prefix",
        "ui_dirty",
        "--max-inputs",
        "64",
        "-o",
        &bounds_h,
    ]);
    assert_eq!(c_bounds, 0, "export-c dirty_bounds failed: {j_bounds}");

    let (c_add, j_add) = run_json(&[
        "export-c",
        &vch_s,
        "--target",
        "dirty_add",
        "--oracle",
        "dirty_add_impl",
        "--decisions",
        &dec_s,
        "--domain",
        &dom_s,
        "--prefix",
        "ui_dirty",
        "--max-inputs",
        "64",
        "-o",
        &add_h,
    ]);
    assert_eq!(c_add, 0, "export-c dirty_add failed: {j_add}");

    // 3. Single C11 driver including ALL 4 headers in BOTH include orders (`A -> B` and `B -> A`)
    //    compiled with `-std=c11 -O2 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic -Wframe-larger-than=512`.
    let make_driver = |includes: &str, tag: &str| {
        format!(
            r#"
{includes}
#include <assert.h>
#include <stdio.h>

int main(void) {{
    size_t clip_checked = 0u;
    size_t bounds_checked = 0u;
    size_t add_checked = 0u;

    assert(UI_DIRTY_CLIP_RECT_CASE_COUNT > 0u);
    for (size_t i = 0u; i < UI_DIRTY_CLIP_RECT_CASE_COUNT; ++i) {{
        const ui_dirty_clip_rect_case_t *tc = &ui_dirty_clip_rect_cases[i];
        ui_dirty_opt_Rect_t actual = ui_dirty_clip_rect_impl(&tc->input.s, &tc->input.r);
        assert(ui_dirty_clip_rect_check_output(tc, &actual));
        ++clip_checked;
    }}

    assert(UI_DIRTY_DIRTY_BOUNDS_CASE_COUNT > 0u);
    for (size_t i = 0u; i < UI_DIRTY_DIRTY_BOUNDS_CASE_COUNT; ++i) {{
        const ui_dirty_dirty_bounds_case_t *tc = &ui_dirty_dirty_bounds_cases[i];
        ui_dirty_opt_Rect_t actual = ui_dirty_dirty_bounds_impl(&tc->input.bounds, &tc->input.set);
        assert(ui_dirty_dirty_bounds_check_output(tc, &actual));
        ++bounds_checked;
    }}

    assert(UI_DIRTY_DIRTY_ADD_CASE_COUNT > 0u);
    for (size_t i = 0u; i < UI_DIRTY_DIRTY_ADD_CASE_COUNT; ++i) {{
        const ui_dirty_dirty_add_case_t *tc = &ui_dirty_dirty_add_cases[i];
        ui_dirty_DirtySet_t actual = ui_dirty_dirty_add_impl(
            &tc->input.bounds,
            &tc->input.set,
            &tc->input.raw,
            tc->input.waste_limit);
        assert(ui_dirty_dirty_add_check_output(tc, &actual));
        ++add_checked;
    }}

    printf("{tag}_OK clip=%zu bounds=%zu add=%zu total=%zu\n",
           clip_checked, bounds_checked, add_checked,
           clip_checked + bounds_checked + add_checked);
    return 0;
}}
"#
        )
    };

    let order_ab = "#include \"clip_rect_oracle.h\"\n#include \"dirty_bounds_oracle.h\"\n#include \"dirty_add_oracle.h\"\n#include \"ui_dirty_prod.h\"";
    let order_ba = "#include \"ui_dirty_prod.h\"\n#include \"clip_rect_oracle.h\"\n#include \"dirty_bounds_oracle.h\"\n#include \"dirty_add_oracle.h\"";

    let out_ab = compile_and_run_strict_c11(
        &tmp,
        "rb07_ab.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_driver(order_ab, "RB07_UI_DIRTY_AB"),
    );
    assert!(out_ab.contains("RB07_UI_DIRTY_AB_OK"), "out_ab={out_ab}");

    let out_ba = compile_and_run_strict_c11(
        &tmp,
        "rb07_ba.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_driver(order_ba, "RB07_UI_DIRTY_BA"),
    );
    assert!(out_ba.contains("RB07_UI_DIRTY_BA_OK"), "out_ba={out_ba}");

    // Also verify `-O0` compilation under strict warning flags.
    let out_o0 = compile_and_run_strict_c11(
        &tmp,
        "rb07_o0.c",
        &[],
        &make_driver(order_ba, "RB07_UI_DIRTY_O0"),
    );
    assert!(out_o0.contains("RB07_UI_DIRTY_O0_OK"), "out_o0={out_o0}");

    println!(
        "RB-07 ui_dirty counts: clip={} bounds={} add={} | {}",
        j_clip["case_counts"],
        j_bounds["case_counts"],
        j_add["case_counts"],
        out_ab.trim()
    );
}

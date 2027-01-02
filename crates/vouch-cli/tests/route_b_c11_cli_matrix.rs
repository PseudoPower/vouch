#![forbid(unsafe_code)]
//! CLI integration tests for Route B v0/v1 (`vouch codegen --target c`):
//! - RB-03: Static `Checked::from_proved` admission gate (fail-closed without writing `-o`,
//!   PathFacts auto-discharge, `.vpf` discharge) + CLI `--prefix` & fail-closed checks.
//! - RB-06: Self-contained Route A × Route B differential harness in BOTH `#include` orders
//!   (`A -> B` and `B -> A`) covering `Struct`, `Enum`, `Tuple`, `Option`, `Checked`
//!   (including `spec` predicate), and guarded `match`.
//! - RB-07: Live CartOS `ui_dirty.vch` Route A × Route B differential self-consistency across
//!   all 3 contracts (`clip_rect`, `dirty_bounds`, `dirty_add`) in BOTH include orders,
//!   under `-std=c11 -O2 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic -Wframe-larger-than=512`.
//! - RB-09 (CLI): Mini `ui_layout` Flex 1D solver (`List<LayoutItem>`, signed `Int` arithmetic,
//!   clamped sizes, summary struct) verified Route A × Route B in BOTH `#include` orders.
//! - RB-11: Real Vouch examples (`examples/abs/strict.vch` and `examples/checked/v1.vch`
//!   with `Checked<List<Int>, is_sorted>`, `clamp_nonneg` + `clamp_nonneg.alethe` proof gate,
//!   `safe_div`, `head_if_sorted` Route A × Route B, and fail-closed rejection on `pair_sorted`).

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
            && stdout_txt.contains("vir=vir-s3-v0")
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

    // 6. Unsupported Route B v1 feature (`Map<u64, Int>`) and `IntOutOfI64Range` rejected
    //    with exit code 2 & no `-o` created.
    let map_vch = tmp.write(
        "map_bad.vch",
        r#"
pub total fn map_size(m: Map<u64, Int>) -> Int {
    m.len()
}
"#,
    );
    let map_out = tmp.path("must_not_exist_map.h");
    let map_out_s = map_out.to_string_lossy().into_owned();
    let (code_map, j_map) = run_json(&["codegen", &map_vch, "--target", "c", "-o", &map_out_s]);
    assert_eq!(code_map, 2, "Map must be rejected in Route B v1: {j_map}");
    assert!(!map_out.exists());

    let oob_vch = tmp.write(
        "oob_int_bad.vch",
        r#"
pub total fn huge_int() -> Int {
    9223372036854775808
}
"#,
    );
    let oob_out = tmp.path("must_not_exist_oob.h");
    let oob_out_s = oob_out.to_string_lossy().into_owned();
    let (code_oob, j_oob) = run_json(&["codegen", &oob_vch, "--target", "c", "-o", &oob_out_s]);
    assert_eq!(
        code_oob, 2,
        "out-of-i64-range Int literal must fail closed: {j_oob}"
    );
    assert!(!oob_out.exists());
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

// =============================================================================
// RB-09 (CLI): Mini `ui_layout` Flex 1D solver Route A × Route B (both orders)
// =============================================================================

#[test]
fn rb09_ui_layout_flex_1d_route_a_times_route_b_both_include_orders() {
    let tmp = Scratch::new("rb09_flex");

    let fixture = tmp.write(
        "ui_layout_mini.vch",
        r#"
pub struct LayoutItem {
    min_w: Int,
    max_w: Int,
    basis: Int,
    grow: Int,
    visible: bool,
}

pub struct FlexOut {
    visible_count: Int,
    used_w: Int,
    remaining_w: Int,
    overflowed: bool,
    end_x: Int,
    first_visible_w: Option<Int>,
}

pub total fn clamp_i(v: Int, lo: Int, hi: Int) -> Int {
    if v < lo {
        lo
    } else if v > hi {
        hi
    } else {
        v
    }
}

pub total fn advance_cursor(inout x: Int, delta: Int) -> () {
    x = x + delta;
    ()
}

contract flex_1d(items: List<LayoutItem>, origin_x: Int, container_w: Int, gap: Int) -> FlexOut

pub total fn flex_1d_impl(
    items: List<LayoutItem>,
    origin_x: Int,
    container_w: Int,
    gap: Int,
) -> FlexOut implements flex_1d {
    let mut visible_count = 0;
    let mut base_sum = 0;
    let mut total_grow = 0;
    for it in items {
        if it.visible {
            let b = clamp_i(it.basis, it.min_w, it.max_w);
            visible_count = visible_count + 1;
            base_sum = base_sum + b;
            if it.grow > 0 {
                total_grow = total_grow + it.grow;
            }
        }
    }

    let gaps = if visible_count > 1 { (visible_count - 1) * gap } else { 0 };
    let free = container_w - base_sum - gaps;
    let extra = if free > 0 && total_grow > 0 { free } else { 0 };

    let mut cur_x = origin_x;
    let mut used = 0;
    let mut seen = 0;
    let mut first_w: Option<Int> = None;

    for it in items {
        if it.visible {
            let b = clamp_i(it.basis, it.min_w, it.max_w);
            let share = if extra > 0 && it.grow > 0 {
                (extra * it.grow) / total_grow
            } else {
                0
            };
            let w = clamp_i(b + share, it.min_w, it.max_w);
            if seen > 0 {
                advance_cursor(inout cur_x, gap);
                used = used + gap;
            }
            advance_cursor(inout cur_x, w);
            used = used + w;
            match first_w {
                None => {
                    first_w = Some(w);
                }
                Some(_) => {}
            }
            seen = seen + 1;
        }
    }

    FlexOut {
        visible_count: visible_count,
        used_w: used,
        remaining_w: container_w - used,
        overflowed: used > container_w,
        end_x: cur_x,
        first_visible_w: first_w,
    }
}

decision DEC_FLEX_EMPTY for flex_1d@v1 {
    input: ([], -10, 320, 8),
    expect: FlexOut {
        visible_count: 0,
        used_w: 0,
        remaining_w: 320,
        overflowed: false,
        end_x: -10,
        first_visible_w: None,
    },
    rationale: "empty item list leaves origin_x unchanged and full container remaining",
}

decision DEC_FLEX_GROW_CLAMP for flex_1d@v1 {
    input: (
        [
            LayoutItem { min_w: 20, max_w: 100, basis: 30, grow: 1, visible: true },
            LayoutItem { min_w: 10, max_w: 80, basis: 50, grow: 0, visible: false },
            LayoutItem { min_w: 40, max_w: 200, basis: 20, grow: 2, visible: true },
            LayoutItem { min_w: 10, max_w: 50, basis: 30, grow: 1, visible: true },
        ],
        12,
        220,
        10,
    ),
    expect: FlexOut {
        visible_count: 3,
        used_w: 215,
        remaining_w: 5,
        overflowed: false,
        end_x: 227,
        first_visible_w: Some(55),
    },
    rationale: "hidden items are skipped, grow distributes free space, max_w clamps item 3",
}

decision DEC_FLEX_OVERFLOW_SIGNED for flex_1d@v1 {
    input: (
        [
            LayoutItem { min_w: 60, max_w: 100, basis: 70, grow: 1, visible: true },
            LayoutItem { min_w: 50, max_w: 100, basis: 60, grow: 1, visible: true },
        ],
        -20,
        100,
        10,
    ),
    expect: FlexOut {
        visible_count: 2,
        used_w: 140,
        remaining_w: -40,
        overflowed: true,
        end_x: 120,
        first_visible_w: Some(70),
    },
    rationale: "when basis+gaps exceed container_w, remaining_w is negative and overflowed is true",
}
"#,
    );

    let prod_h = tmp.path_str("ui_lay_prod.h");
    let oracle_h = tmp.path_str("ui_lay_oracle.h");

    let (c_prod, j_prod) = run_json(&[
        "codegen", &fixture, "--target", "c", "--prefix", "ui_lay", "-o", &prod_h,
    ]);
    assert_eq!(c_prod, 0, "Route B codegen failed: {j_prod}");
    assert_eq!(j_prod["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_prod["prefix"], "ui_lay");
    assert_eq!(j_prod["non_abi_items"], serde_json::json!([]));
    assert!(
        j_prod["execution_dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap_or("").contains("finite-width boundary"))
    );

    let (c_ora, j_ora) = run_json(&[
        "export-c",
        &fixture,
        "--target",
        "flex_1d",
        "--oracle",
        "flex_1d_impl",
        "--prefix",
        "ui_lay",
        "--max-inputs",
        "24",
        "-o",
        &oracle_h,
    ]);
    assert_eq!(c_ora, 0, "Route A export-c failed: {j_ora}");
    assert_eq!(j_ora["case_counts"]["decision_exact"], 3);

    let make_driver = |includes: &str, tag: &str| {
        format!(
            r#"
{includes}
#include <assert.h>
#include <stdio.h>

int main(void) {{
    assert(UI_LAY_FLEX_1D_CASE_COUNT >= 3u);
    size_t checked = 0u;
    for (size_t i = 0u; i < UI_LAY_FLEX_1D_CASE_COUNT; ++i) {{
        const ui_lay_flex_1d_case_t *tc = &ui_lay_flex_1d_cases[i];
        ui_lay_FlexOut_t actual = ui_lay_flex_1d_impl(
            &tc->input.items,
            tc->input.origin_x,
            tc->input.container_w,
            tc->input.gap);
        assert(ui_lay_flex_1d_check_output(tc, &actual));
        ++checked;
    }}
    printf("{tag}_OK checked=%zu\n", checked);
    return 0;
}}
"#
        )
    };

    let out_ab = compile_and_run_strict_c11(
        &tmp,
        "rb09_ab.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_driver(
            "#include \"ui_lay_oracle.h\"\n#include \"ui_lay_prod.h\"",
            "RB09_FLEX_AB",
        ),
    );
    assert!(out_ab.contains("RB09_FLEX_AB_OK"), "out_ab={out_ab}");

    let out_ba = compile_and_run_strict_c11(
        &tmp,
        "rb09_ba.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_driver(
            "#include \"ui_lay_prod.h\"\n#include \"ui_lay_oracle.h\"",
            "RB09_FLEX_BA",
        ),
    );
    assert!(out_ba.contains("RB09_FLEX_BA_OK"), "out_ba={out_ba}");
}

// =============================================================================
// RB-11: Real Vouch examples (`examples/abs/strict.vch` & `examples/checked/v1.vch`)
// =============================================================================

#[test]
fn rb11_real_vouch_examples_abs_and_checked_v1() {
    let root = workspace_root();
    let tmp = Scratch::new("rb11_examples");

    // -------------------------------------------------------------------------
    // Part 1: `examples/abs/strict.vch` compiled directly via `vouch codegen --target c`
    // -------------------------------------------------------------------------
    let abs_vch = root.join("examples/abs/strict.vch");
    let abs_vch_s = abs_vch.to_string_lossy().into_owned();
    let abs_h = tmp.path_str("abs_strict.h");

    let (c_abs, j_abs) = run_json(&[
        "codegen", &abs_vch_s, "--target", "c", "--prefix", "abs_ex", "-o", &abs_h,
    ]);
    assert_eq!(c_abs, 0, "codegen examples/abs/strict.vch failed: {j_abs}");
    assert_eq!(j_abs["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_abs["prefix"], "abs_ex");
    assert_eq!(j_abs["non_abi_items"], serde_json::json!([]));

    let abs_driver = r#"
#include <setjmp.h>
static jmp_buf g_env;
static int g_traps = 0;
#define VOUCH_C11_TRAP() do { ++g_traps; longjmp(g_env, 1); } while (0)

#include "abs_strict.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    assert(abs_ex_abs_ok(INT64_C(0)) == INT64_C(0));
    assert(abs_ex_abs_ok(INT64_C(42)) == INT64_C(42));
    assert(abs_ex_abs_ok(-INT64_C(42)) == INT64_C(42));
    assert(abs_ex_abs_ok(INT64_MAX) == INT64_MAX);
    assert(abs_ex_abs_ok(-INT64_MAX) == INT64_MAX);

    // `-INT64_MIN` must trap cleanly rather than invoking signed overflow UB!
    if (setjmp(g_env) == 0) {
        (void)abs_ex_abs_ok(INT64_MIN);
        assert(0);
    }
    assert(g_traps == 1);
    printf("RB11_ABS_STRICT_OK\n");
    return 0;
}
"#;
    let abs_out = compile_and_run_strict_c11(
        &tmp,
        "rb11_abs.c",
        &["-O2", "-Wframe-larger-than=512"],
        abs_driver,
    );
    assert!(abs_out.contains("RB11_ABS_STRICT_OK"), "abs_out={abs_out}");

    // -------------------------------------------------------------------------
    // Part 2: `examples/checked/v1.vch`
    //   (a) Full file fails closed on `pair_sorted` (non-empty `[a, b]` ListLit).
    //   (b) Read-only functions from `examples/checked/v1.vch` (`head_if_sorted` with
    //       `Checked<List<Int>, is_sorted>`, `nonzero_reciprocal_bound`, `safe_div`,
    //       `add_nonneg_impl`, `clamp_nonneg`) pass kernel Alethe proof gate using the
    //       real `examples/checked/proofs/clamp_nonneg.alethe`, emit strict C11, and
    //       pass Route A × Route B on `head_sorted_contract` in BOTH include orders!
    // -------------------------------------------------------------------------
    let checked_v1_path = root.join("examples/checked/v1.vch");
    let checked_v1_s = checked_v1_path.to_string_lossy().into_owned();
    let sorted_vpf = root
        .join("examples/checked/proofs/checked_sorted.vpf")
        .to_string_lossy()
        .into_owned();
    let clamp_alethe = root
        .join("examples/checked/proofs/clamp_nonneg.alethe")
        .to_string_lossy()
        .into_owned();

    // (a) Full `examples/checked/v1.vch` fails closed because `pair_sorted` allocates `[a, b]`.
    let full_checked_out = tmp.path("must_not_exist_full_checked.h");
    let full_checked_out_s = full_checked_out.to_string_lossy().into_owned();
    let (c_full, j_full) = run_json(&[
        "codegen",
        &checked_v1_s,
        "--target",
        "c",
        "--prefix",
        "chk_v1",
        "--proof",
        &sorted_vpf,
        "--alethe",
        &clamp_alethe,
        "--proof-target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "-o",
        &full_checked_out_s,
    ]);
    assert_eq!(
        c_full, 2,
        "full examples/checked/v1.vch must fail closed on non-empty ListLit in pair_sorted: {j_full}"
    );
    assert!(!full_checked_out.exists());

    // (b) Strip only section 3 (`pair_sorted`) from real `examples/checked/v1.vch`, keeping
    //     every read-only function & decision verbatim from the repository file!
    let v1_raw = fs::read_to_string(&checked_v1_path).expect("read examples/checked/v1.vch");
    let sec3_start = v1_raw
        .find("// 3. Multi-step semantic proof:")
        .expect("section 3 marker in examples/checked/v1.vch");
    let sec4_start = v1_raw
        .find("// 4. Cross-function consumer contract")
        .expect("section 4 marker in examples/checked/v1.vch");
    let v1_readonly_src = format!("{}{}", &v1_raw[..sec3_start], &v1_raw[sec4_start..]);
    let v1_readonly_path = tmp.write("checked_v1_readonly.vch", &v1_readonly_src);

    // Proof gate check: omitting `--alethe` for `clamp_nonneg` MUST fail closed (exit 2, no `-o`).
    let unproved_chk_h = tmp.path("must_not_exist_chk_unproved.h");
    let unproved_chk_s = unproved_chk_h.to_string_lossy().into_owned();
    let (c_unp, j_unp) = run_json(&[
        "codegen",
        &v1_readonly_path,
        "--target",
        "c",
        "--prefix",
        "chk_v1",
        "-o",
        &unproved_chk_s,
    ]);
    assert_eq!(
        c_unp, 2,
        "missing clamp_nonneg proof must fail closed: {j_unp}"
    );
    assert!(!unproved_chk_h.exists());

    // With real `clamp_nonneg.alethe`: succeeds and emits clean Route B v1 C11 header!
    let chk_prod_h = tmp.path_str("chk_v1_prod.h");
    let (c_chk, j_chk) = run_json(&[
        "codegen",
        &v1_readonly_path,
        "--target",
        "c",
        "--prefix",
        "chk_v1",
        "--alethe",
        &clamp_alethe,
        "--proof-target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "-o",
        &chk_prod_h,
    ]);
    assert_eq!(c_chk, 0, "codegen checked v1 readonly failed: {j_chk}");
    assert_eq!(j_chk["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_chk["prefix"], "chk_v1");
    assert_eq!(j_chk["non_abi_items"], serde_json::json!([]));

    // Export Route A oracle header for `head_sorted_contract` (`DEC_HEAD_SORTED_*`).
    let chk_oracle_h = tmp.path_str("chk_v1_head_oracle.h");
    let (c_ora, j_ora) = run_json(&[
        "export-c",
        &v1_readonly_path,
        "--target",
        "head_sorted_contract",
        "--oracle",
        "head_if_sorted",
        "--prefix",
        "chk_v1",
        "--max-inputs",
        "16",
        "-o",
        &chk_oracle_h,
    ]);
    assert_eq!(c_ora, 0, "export-c head_sorted_contract failed: {j_ora}");
    assert_eq!(j_ora["case_counts"]["decision_exact"], 3);

    let make_chk_driver = |includes: &str, tag: &str| {
        format!(
            r#"
{includes}
#include <assert.h>
#include <stdio.h>

int main(void) {{
    // 1. Route A × Route B on `head_if_sorted` (`Checked<List<Int>, is_sorted>`)
    assert(CHK_V1_HEAD_SORTED_CONTRACT_CASE_COUNT >= 3u);
    size_t checked = 0u;
    for (size_t i = 0u; i < CHK_V1_HEAD_SORTED_CONTRACT_CASE_COUNT; ++i) {{
        const chk_v1_head_sorted_contract_case_t *tc = &chk_v1_head_sorted_contract_cases[i];
        chk_v1_opt_int_t actual = chk_v1_head_if_sorted(&tc->input.xs);
        assert(chk_v1_head_sorted_contract_check_output(tc, &actual));
        ++checked;
    }}

    // 2. `clamp_nonneg` (Alethe-proved `Checked::from_proved`) & `add_nonneg_impl`
    chk_v1_checked_is_nonneg_int_t c_neg = chk_v1_clamp_nonneg(-INT64_C(15));
    chk_v1_checked_is_nonneg_int_t c_pos = chk_v1_clamp_nonneg(INT64_C(27));
    assert(c_neg.value == INT64_C(0));
    assert(c_pos.value == INT64_C(27));
    assert(chk_v1_add_nonneg_impl(c_neg, c_pos) == INT64_C(27));

    // 3. `nonzero_reciprocal_bound` (PathFacts auto-proved) & `safe_div`
    chk_v1_opt_checked_is_nonzero_int_t nz0 = chk_v1_nonzero_reciprocal_bound(INT64_C(0));
    chk_v1_opt_checked_is_nonzero_int_t nz3 = chk_v1_nonzero_reciprocal_bound(-INT64_C(3));
    assert(!nz0.is_some);
    assert(nz3.is_some);
    assert(chk_v1_safe_div(INT64_C(21), nz3.value) == -INT64_C(7));

    printf("{tag}_OK checked=%zu\n", checked);
    return 0;
}}
"#
        )
    };

    let out_ab = compile_and_run_strict_c11(
        &tmp,
        "rb11_chk_ab.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_chk_driver(
            "#include \"chk_v1_head_oracle.h\"\n#include \"chk_v1_prod.h\"",
            "RB11_CHK_AB",
        ),
    );
    assert!(out_ab.contains("RB11_CHK_AB_OK"), "out_ab={out_ab}");

    let out_ba = compile_and_run_strict_c11(
        &tmp,
        "rb11_chk_ba.c",
        &["-O2", "-Wframe-larger-than=512"],
        &make_chk_driver(
            "#include \"chk_v1_prod.h\"\n#include \"chk_v1_head_oracle.h\"",
            "RB11_CHK_BA",
        ),
    );
    assert!(out_ba.contains("RB11_CHK_BA_OK"), "out_ba={out_ba}");
}

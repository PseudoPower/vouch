#![forbid(unsafe_code)]
//! Phase 2 (M2.2) acceptance and regression suite:
//! 1. `i64` (including `i64::MIN`), `u32`, `u8` arithmetic, comparisons, literal `match` patterns,
//!    ordered `Map` keys (`Map<i64, _>`, `Map<u32, _>`, `Map<u8, _>`), and sema rejections of
//!    implicit cross-width/cross-sign mixing, unsigned negation, out-of-range literals, and
//!    `Map<Bytes, _>`.
//! 2. Explicit lossless widenings (`9` forms) and checked narrowings/sign casts (`11` forms + `int`
//!    lowercase alias) verified across SIR, Rust codegen, and strict C11 at exact boundaries.
//! 3. `vouch-kernel` fixed-width domain checking (`-i64::MIN`, `i64::MIN / -1`, `u8 +` overflow,
//!    `u32 -` underflow) positive guarded admission + `.vpf` proofs vs negative unguarded rejections.
//! 4. `Bytes` protocol frame parser four-way parity (SIR + `.vpf` + Rust crate + strict C11 Route A
//!    × Route B in BOTH `#include` orders `A -> B` and `B -> A` under `-std=c11 -O2 -Wall -Wextra
//!    -Werror -Wshadow -Wconversion -Wpedantic`), covering `Bytes::empty()`, `b"..."` with `\xHH`/`\0`,
//!    `.len()`, `.is_empty()`, `.get()`, `.slice()` (including `slice(0, 0)` on empty `Bytes`),
//!    `.to_list()`, `Bytes::from_list()`, `==`/`!=`, `.eq()`, `match`, and `for b in payload`.
//! 5. Legacy `"vcl-k2-v2"` certificate and lockfile downgrade rejection under `"vcl-k3-v0"` via
//!    `vouch audit --no-cache` and `vouch gate --no-cache` without silent upgrade.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_c::C11_ABI_VERSION;
use vouch_codegen_rust::compile_and_run_rust_harness;
use vouch_explore::{SirValue, evaluate_function};
use vouch_kernel::admit_env;
use vouch_lower::lower_function_env;
use vouch_sir::compile_single;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vouch_m22_{tag}_{}_{}", std::process::id(), id));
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
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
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

fn compile_and_run_strict_c11(tmp: &Scratch, c_name: &str, src: &str) -> String {
    let cc = find_c_compiler().expect("strict C11 compiler required for M2.2 harness");
    let c_path = tmp.write(c_name, src);
    let bin_path = tmp.path_str(&format!("{c_name}.bin"));
    let compiled = Command::new(cc)
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wshadow",
            "-Wconversion",
            "-Wpedantic",
            "-I",
            &tmp.0.to_string_lossy(),
            &c_path,
            "-o",
            &bin_path,
        ])
        .output()
        .expect("invoke C compiler");
    assert!(
        compiled.status.success(),
        "C11 compilation failed for {c_name}:\nstdout={}\nstderr={}\nsource=\n{src}",
        String::from_utf8_lossy(&compiled.stdout),
        String::from_utf8_lossy(&compiled.stderr),
    );
    let run_out = Command::new(&bin_path).output().expect("run C11 binary");
    assert!(
        run_out.status.success(),
        "C11 binary {c_name} exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr),
    );
    String::from_utf8_lossy(&run_out.stdout).into_owned()
}

// =============================================================================
// Suite 1: i64 / u32 / u8 ops, patterns, maps, and sema rejections
// =============================================================================

#[test]
fn suite1_fixed_ints_ops_patterns_maps_and_sema_rejections() {
    let tmp = Scratch::new("suite1");

    // 1. Positive scalar & pattern program verified across SIR, Rust, and strict C11.
    let scalar_src = r#"
pub total fn i64_classify(x: i64) -> Int {
    match x {
        -9223372036854775808i64 => -1,
        0i64 => 0,
        9223372036854775807i64 => 1,
        _ => 2,
    }
}

pub total fn i64_neg_safe(x: i64) -> Option<i64> {
    if x == -9223372036854775808i64 {
        None
    } else {
        Some(-x)
    }
}

pub total fn i64_div_mod_safe(a: i64, b: i64) -> Option<(i64, i64)> {
    if b == 0i64 || (a == -9223372036854775808i64 && b == -1i64) {
        None
    } else {
        Some((a / b, a % b))
    }
}

pub total fn i64_arith_window(a: i64, b: i64) -> Option<(i64, i64, i64)> {
    if a < -1000i64 || a > 1000i64 || b < -1000i64 || b > 1000i64 {
        None
    } else {
        Some((a + b, a - b, a * b))
    }
}

pub total fn i64_cmps(a: i64, b: i64) -> (bool, bool, bool, bool, bool, bool) {
    (a == b, a != b, a < b, a <= b, a > b, a >= b)
}

pub total fn u32_classify(x: u32) -> Int {
    match x {
        0u32 => 0,
        4294967295u32 => 2,
        _ => 1,
    }
}

pub total fn u32_arith_safe(a: u32, b: u32) -> Option<(u32, u32, u32, u32)> {
    if b == 0u32 || a > 4294967295u32 - b || a < b {
        None
    } else {
        Some((a + b, a - b, a / b, a % b))
    }
}

pub total fn u32_mul_safe(a: u32, b: u32) -> Option<u32> {
    if a > 65535u32 || b > 65535u32 {
        None
    } else {
        Some(a * b)
    }
}

pub total fn u8_classify(x: u8) -> Int {
    match x {
        0u8 => 0,
        255u8 => 2,
        _ => 1,
    }
}

pub total fn u8_arith_safe(a: u8, b: u8) -> Option<(u8, u8, u8, u8)> {
    if b == 0u8 || a > 255u8 - b || a < b {
        None
    } else {
        Some((a + b, a - b, a / b, a % b))
    }
}

pub total fn u8_mul_safe(a: u8, b: u8) -> Option<u8> {
    if a > 15u8 || b > 15u8 {
        None
    } else {
        Some(a * b)
    }
}

pub total fn fixed_lit_checks() -> bool {
    (-7i64 / 2i64 == -3i64)
        && (-7i64 % 2i64 == -1i64)
        && (7i64 / -2i64 == -3i64)
        && (7i64 % -2i64 == 1i64)
        && (200u8 + 55u8 == 255u8)
        && (4294967295u32 - 1u32 == 4294967294u32)
}
"#;
    let scalar_path = tmp.write("fixed_scalars.vch", scalar_src);
    let (_sm, sir_res) = compile_single("fixed_scalars.vch", scalar_src);
    let sir = sir_res.expect("fixed_scalars.vch must compile to SIR");

    let eval1 = |name: &str, v: SirValue| {
        evaluate_function(&sir, sir.find_function(name).unwrap().id, &[v], 5_000)
            .unwrap()
            .0
    };
    let eval2 = |name: &str, a: SirValue, b: SirValue| {
        evaluate_function(&sir, sir.find_function(name).unwrap().id, &[a, b], 5_000)
            .unwrap()
            .0
    };

    assert_eq!(
        eval1("i64_classify", SirValue::I64(i64::MIN)),
        SirValue::Int(BigInt::from(-1))
    );
    assert_eq!(
        eval1("i64_classify", SirValue::I64(0)),
        SirValue::Int(BigInt::from(0))
    );
    assert_eq!(
        eval1("i64_classify", SirValue::I64(i64::MAX)),
        SirValue::Int(BigInt::from(1))
    );
    assert_eq!(
        eval1("i64_classify", SirValue::I64(-42)),
        SirValue::Int(BigInt::from(2))
    );
    assert_eq!(
        eval1("i64_neg_safe", SirValue::I64(i64::MIN)),
        SirValue::Option(None)
    );
    assert_eq!(
        eval1("i64_neg_safe", SirValue::I64(-123)),
        SirValue::Option(Some(Box::new(SirValue::I64(123))))
    );
    assert_eq!(
        eval2(
            "i64_div_mod_safe",
            SirValue::I64(i64::MIN),
            SirValue::I64(-1)
        ),
        SirValue::Option(None)
    );
    assert_eq!(
        eval2("i64_div_mod_safe", SirValue::I64(-7), SirValue::I64(2)),
        SirValue::Option(Some(Box::new(SirValue::Tuple(vec![
            SirValue::I64(-3),
            SirValue::I64(-1),
        ]))))
    );
    assert_eq!(
        eval2("u32_arith_safe", SirValue::U32(u32::MAX), SirValue::U32(1)),
        SirValue::Option(None)
    );
    assert_eq!(
        eval2("u32_arith_safe", SirValue::U32(100), SirValue::U32(30)),
        SirValue::Option(Some(Box::new(SirValue::Tuple(vec![
            SirValue::U32(130),
            SirValue::U32(70),
            SirValue::U32(3),
            SirValue::U32(10),
        ]))))
    );
    assert_eq!(
        eval2("u8_arith_safe", SirValue::U8(200), SirValue::U8(55)),
        SirValue::Option(Some(Box::new(SirValue::Tuple(vec![
            SirValue::U8(255),
            SirValue::U8(145),
            SirValue::U8(3),
            SirValue::U8(35),
        ]))))
    );
    assert_eq!(
        evaluate_function(
            &sir,
            sir.find_function("fixed_lit_checks").unwrap().id,
            &[],
            5_000
        )
        .unwrap()
        .0,
        SirValue::Bool(true)
    );

    // Rust codegen parity
    let rust_out_path = tmp.path_str("fixed_scalars.rs");
    let (c_rs, j_rs) = run_json(&[
        "codegen",
        &scalar_path,
        "--target",
        "rust",
        "--rust-mode",
        "crate",
        "-o",
        &rust_out_path,
    ]);
    assert_eq!(c_rs, 0, "rust codegen failed: {j_rs}");
    let gen_rs = fs::read_to_string(&rust_out_path).unwrap();
    let rust_harness = r#"
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert_eq!(i64_classify(i64::MIN), int(-1));
    assert_eq!(i64_classify(0i64), int(0));
    assert_eq!(i64_classify(i64::MAX), int(1));
    assert_eq!(i64_classify(-42i64), int(2));
    assert_eq!(i64_neg_safe(i64::MIN), None);
    assert_eq!(i64_neg_safe(-123i64), Some(123i64));
    assert_eq!(i64_div_mod_safe(i64::MIN, -1i64), None);
    assert_eq!(i64_div_mod_safe(42i64, 0i64), None);
    assert_eq!(i64_div_mod_safe(-7i64, 2i64), Some((-3i64, -1i64)));
    assert_eq!(i64_arith_window(-500i64, 200i64), Some((-300i64, -700i64, -100000i64)));
    assert_eq!(i64_cmps(-10i64, 10i64), (false, true, true, true, false, false));

    assert_eq!(u32_classify(0u32), int(0));
    assert_eq!(u32_classify(u32::MAX), int(2));
    assert_eq!(u32_classify(99u32), int(1));
    assert_eq!(u32_arith_safe(u32::MAX, 1u32), None);
    assert_eq!(u32_arith_safe(100u32, 30u32), Some((130u32, 70u32, 3u32, 10u32)));
    assert_eq!(u32_mul_safe(65535u32, 65535u32), Some(65535u32 * 65535u32));

    assert_eq!(u8_classify(0u8), int(0));
    assert_eq!(u8_classify(255u8), int(2));
    assert_eq!(u8_classify(12u8), int(1));
    assert_eq!(u8_arith_safe(200u8, 56u8), None);
    assert_eq!(u8_arith_safe(200u8, 55u8), Some((255u8, 145u8, 3u8, 35u8)));
    assert_eq!(u8_mul_safe(15u8, 15u8), Some(225u8));
    assert!(fixed_lit_checks());
    println!("SUITE1_RUST_OK");
}
"#;
    let rrun = compile_and_run_rust_harness(&gen_rs, rust_harness).expect("rust harness runs");
    assert!(rrun.stdout.contains("SUITE1_RUST_OK"), "{}", rrun.stdout);

    // Strict C11 parity
    let c_hdr = tmp.path_str("fx_scalars.h");
    let (c_c, j_c) = run_json(&[
        "codegen",
        &scalar_path,
        "--target",
        "c",
        "--prefix",
        "fx",
        "-o",
        &c_hdr,
    ]);
    assert_eq!(c_c, 0, "C11 codegen failed: {j_c}");
    assert_eq!(j_c["non_abi_items"], serde_json::json!([]));

    let c_driver = r#"
#include "fx_scalars.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>

int main(void) {
    assert(fx_i64_classify(INT64_MIN) == -1);
    assert(fx_i64_classify(0LL) == 0);
    assert(fx_i64_classify(INT64_MAX) == 1);
    assert(fx_i64_classify(-42LL) == 2);

    assert(!fx_i64_neg_safe(INT64_MIN).is_some);
    fx_opt_i64_t n1 = fx_i64_neg_safe(-123LL);
    assert(n1.is_some && n1.value == 123LL);

    assert(!fx_i64_div_mod_safe(INT64_MIN, -1LL).is_some);
    assert(!fx_i64_div_mod_safe(42LL, 0LL).is_some);
    fx_opt_tuple_i64_i64_t dm = fx_i64_div_mod_safe(-7LL, 2LL);
    assert(dm.is_some && dm.value.f0 == -3LL && dm.value.f1 == -1LL);

    fx_opt_tuple_i64_i64_i64_t aw = fx_i64_arith_window(-500LL, 200LL);
    assert(aw.is_some && aw.value.f0 == -300LL && aw.value.f1 == -700LL && aw.value.f2 == -100000LL);

    fx_tuple_bool_bool_bool_bool_bool_bool_t cm = fx_i64_cmps(-10LL, 10LL);
    assert(!cm.f0 && cm.f1 && cm.f2 && cm.f3 && !cm.f4 && !cm.f5);

    assert(fx_u32_classify(UINT32_C(0)) == 0);
    assert(fx_u32_classify(UINT32_MAX) == 2);
    assert(fx_u32_classify(UINT32_C(99)) == 1);
    assert(!fx_u32_arith_safe(UINT32_MAX, UINT32_C(1)).is_some);
    fx_opt_tuple_u32_u32_u32_u32_t u32a = fx_u32_arith_safe(UINT32_C(100), UINT32_C(30));
    assert(u32a.is_some && u32a.value.f0 == UINT32_C(130) && u32a.value.f1 == UINT32_C(70) && u32a.value.f2 == UINT32_C(3) && u32a.value.f3 == UINT32_C(10));
    fx_opt_u32_t u32m = fx_u32_mul_safe(UINT32_C(65535), UINT32_C(65535));
    assert(u32m.is_some && u32m.value == UINT32_C(4294836225));

    assert(fx_u8_classify((uint8_t)0u) == 0);
    assert(fx_u8_classify((uint8_t)255u) == 2);
    assert(fx_u8_classify((uint8_t)12u) == 1);
    assert(!fx_u8_arith_safe((uint8_t)200u, (uint8_t)56u).is_some);
    fx_opt_tuple_u8_u8_u8_u8_t u8a = fx_u8_arith_safe((uint8_t)200u, (uint8_t)55u);
    assert(u8a.is_some && u8a.value.f0 == (uint8_t)255u && u8a.value.f1 == (uint8_t)145u && u8a.value.f2 == (uint8_t)3u && u8a.value.f3 == (uint8_t)35u);
    fx_opt_u8_t u8m = fx_u8_mul_safe((uint8_t)15u, (uint8_t)15u);
    assert(u8m.is_some && u8m.value == (uint8_t)225u);
    assert(fx_fixed_lit_checks());
    printf("SUITE1_C11_OK\n");
    return 0;
}
"#;
    let crun = compile_and_run_strict_c11(&tmp, "fx_scalars.c", c_driver);
    assert!(crun.contains("SUITE1_C11_OK"), "{crun}");

    // 2. Map with i64 / u32 / u8 keys across SIR and Rust.
    let map_src = r#"
pub total fn exercise_maps(
    mi: Map<i64, u32>,
    mu32: Map<u32, u8>,
    mu8: Map<u8, i64>,
) -> (Option<u32>, bool, Int, Option<u8>, Option<i64>) {
    let mi2 = mi.insert(-9223372036854775808i64, 77u32).insert(5i64, 99u32);
    let mi3 = mi2.remove(5i64);
    let mu32_2 = mu32.insert(4294967295u32, 250u8);
    let mu8_2 = mu8.insert(255u8, -123456i64);
    (
        mi3.get(-9223372036854775808i64),
        mi3.contains(5i64),
        mi3.len(),
        mu32_2.get(4294967295u32),
        mu8_2.get(255u8),
    )
}
"#;
    let map_path = tmp.write("fixed_maps.vch", map_src);
    let (_sm2, map_sir_res) = compile_single("fixed_maps.vch", map_src);
    let map_sir = map_sir_res.expect("fixed_maps.vch must compile");
    let fn_maps = map_sir.find_function("exercise_maps").unwrap();
    let base_mi = SirValue::Map(BTreeMap::from([(SirValue::I64(1), SirValue::U32(10))]));
    let base_u32 = SirValue::Map(BTreeMap::new());
    let base_u8 = SirValue::Map(BTreeMap::new());
    let (map_sir_val, _) =
        evaluate_function(&map_sir, fn_maps.id, &[base_mi, base_u32, base_u8], 5_000)
            .expect("eval exercise_maps");
    assert_eq!(
        map_sir_val,
        SirValue::Tuple(vec![
            SirValue::Option(Some(Box::new(SirValue::U32(77)))),
            SirValue::Bool(false),
            SirValue::Int(BigInt::from(2)),
            SirValue::Option(Some(Box::new(SirValue::U8(250)))),
            SirValue::Option(Some(Box::new(SirValue::I64(-123456)))),
        ])
    );

    let map_rs_path = tmp.path_str("fixed_maps.rs");
    let (c_mrs, j_mrs) = run_json(&[
        "codegen",
        &map_path,
        "--target",
        "rust",
        "--rust-mode",
        "crate",
        "-o",
        &map_rs_path,
    ]);
    assert_eq!(c_mrs, 0, "map rust codegen failed: {j_mrs}");
    let gen_map_rs = fs::read_to_string(&map_rs_path).unwrap();
    let map_harness = r#"
use std::collections::BTreeMap;
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut mi = BTreeMap::new();
    mi.insert(1i64, 10u32);
    let mu32 = BTreeMap::new();
    let mu8 = BTreeMap::new();
    assert_eq!(
        exercise_maps(&mi, &mu32, &mu8),
        (Some(77u32), false, int(2), Some(250u8), Some(-123456i64))
    );
    println!("SUITE1_MAPS_OK");
}
"#;
    let mrun = compile_and_run_rust_harness(&gen_map_rs, map_harness).expect("map rust harness");
    assert!(mrun.stdout.contains("SUITE1_MAPS_OK"), "{}", mrun.stdout);

    // 3. Negative sema checks.
    let bad_snippets = [
        ("mix_u8_u32", "pub fn bad(a: u8, b: u32) -> u32 { a + b }"),
        ("mix_i64_int", "pub fn bad(a: i64, b: Int) -> Int { a + b }"),
        (
            "eq_u32_u64",
            "pub fn bad(a: u32, b: u64) -> bool { a == b }",
        ),
        ("lt_i64_u64", "pub fn bad(a: i64, b: u64) -> bool { a < b }"),
        ("neg_u32_lit", "pub fn bad() -> u32 { -1u32 }"),
        ("neg_u8_lit", "pub fn bad() -> u8 { -1u8 }"),
        ("neg_u64_lit", "pub fn bad() -> u64 { -1u64 }"),
        ("neg_u32_var", "pub fn bad(x: u32) -> u32 { -x }"),
        ("oob_u8", "pub fn bad() -> u8 { 256u8 }"),
        ("oob_u32", "pub fn bad() -> u32 { 4294967296u32 }"),
        (
            "oob_i64_pos",
            "pub fn bad() -> i64 { 9223372036854775808i64 }",
        ),
        (
            "oob_i64_neg",
            "pub fn bad() -> i64 { -9223372036854775809i64 }",
        ),
        (
            "map_bytes_key",
            "pub fn bad(m: Map<Bytes, Int>) -> Int { m.len() }",
        ),
        ("unknown_cast", "pub fn bad(x: u8) -> Int { u8::to_i8(x) }"),
        (
            "cast_arity",
            "pub fn bad(x: u8, y: u8) -> u32 { u8::to_u32(x, y) }",
        ),
    ];
    for (label, code) in bad_snippets {
        let (_sm, res) = compile_single(format!("{label}.vch"), code);
        let diags = res.expect_err(&format!("expected sema error for '{label}'"));
        assert!(
            !diags.is_empty(),
            "expected non-empty diagnostics for '{label}'"
        );
    }
}

// =============================================================================
// Suite 2: Lossless widenings (9) & checked narrowing/sign casts (11 + `int`)
// =============================================================================

#[test]
fn suite2_explicit_widening_and_checked_narrowing_casts_three_way() {
    let tmp = Scratch::new("suite2");
    let src = r#"
pub total fn widen_u8(x: u8) -> (u32, u64, i64, Int) {
    (u8::to_u32(x), u8::to_u64(x), u8::to_i64(x), u8::to_int(x))
}

pub total fn widen_u32(x: u32) -> (u64, i64, Int) {
    (u32::to_u64(x), u32::to_i64(x), u32::to_int(x))
}

pub total fn widen_u64_int(x: u64) -> Int {
    u64::to_int(x)
}

pub total fn widen_i64_int(x: i64) -> Int {
    i64::to_int(x)
}

pub total fn try_from_int(n: Int) -> (Option<i64>, Option<u64>, Option<u32>, Option<u8>, Option<u8>) {
    (
        Int::try_to_i64(n),
        Int::try_to_u64(n),
        Int::try_to_u32(n),
        Int::try_to_u8(n),
        int::try_to_u8(n),
    )
}

pub total fn try_from_i64(x: i64) -> (Option<u64>, Option<u32>, Option<u8>) {
    (i64::try_to_u64(x), i64::try_to_u32(x), i64::try_to_u8(x))
}

pub total fn try_from_u64(x: u64) -> (Option<i64>, Option<u32>, Option<u8>) {
    (u64::try_to_i64(x), u64::try_to_u32(x), u64::try_to_u8(x))
}

pub total fn try_u32_to_u8(x: u32) -> Option<u8> {
    u32::try_to_u8(x)
}
"#;
    let vch_path = tmp.write("casts.vch", src);
    let (_sm, sir_res) = compile_single("casts.vch", src);
    let sir = sir_res.expect("casts.vch must compile to SIR");

    let eval = |name: &str, v: SirValue| {
        evaluate_function(&sir, sir.find_function(name).unwrap().id, &[v], 5_000)
            .unwrap()
            .0
    };

    assert_eq!(
        eval("widen_u8", SirValue::U8(255)),
        SirValue::Tuple(vec![
            SirValue::U32(255),
            SirValue::U64(255),
            SirValue::I64(255),
            SirValue::Int(BigInt::from(255)),
        ])
    );
    assert_eq!(
        eval("widen_u32", SirValue::U32(u32::MAX)),
        SirValue::Tuple(vec![
            SirValue::U64(u64::from(u32::MAX)),
            SirValue::I64(i64::from(u32::MAX)),
            SirValue::Int(BigInt::from(u32::MAX)),
        ])
    );
    assert_eq!(
        eval("widen_u64_int", SirValue::U64(u64::MAX)),
        SirValue::Int(BigInt::from(u64::MAX))
    );
    assert_eq!(
        eval("widen_i64_int", SirValue::I64(i64::MIN)),
        SirValue::Int(BigInt::from(i64::MIN))
    );

    let big_i64_min_minus_1 = BigInt::from(i64::MIN) - BigInt::from(1);
    let big_u64_max_plus_1 = BigInt::from(u64::MAX) + BigInt::from(1);
    assert_eq!(
        eval("try_from_int", SirValue::Int(big_i64_min_minus_1)),
        SirValue::Tuple(vec![
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
        ])
    );
    assert_eq!(
        eval("try_from_int", SirValue::Int(BigInt::from(255))),
        SirValue::Tuple(vec![
            SirValue::Option(Some(Box::new(SirValue::I64(255)))),
            SirValue::Option(Some(Box::new(SirValue::U64(255)))),
            SirValue::Option(Some(Box::new(SirValue::U32(255)))),
            SirValue::Option(Some(Box::new(SirValue::U8(255)))),
            SirValue::Option(Some(Box::new(SirValue::U8(255)))),
        ])
    );
    assert_eq!(
        eval("try_from_int", SirValue::Int(big_u64_max_plus_1)),
        SirValue::Tuple(vec![
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
        ])
    );
    assert_eq!(
        eval("try_from_i64", SirValue::I64(-1)),
        SirValue::Tuple(vec![
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
        ])
    );
    assert_eq!(
        eval("try_from_u64", SirValue::U64(i64::MAX as u64 + 1)),
        SirValue::Tuple(vec![
            SirValue::Option(None),
            SirValue::Option(None),
            SirValue::Option(None),
        ])
    );
    assert_eq!(
        eval("try_u32_to_u8", SirValue::U32(256)),
        SirValue::Option(None)
    );
    assert_eq!(
        eval("try_u32_to_u8", SirValue::U32(255)),
        SirValue::Option(Some(Box::new(SirValue::U8(255))))
    );

    // Rust codegen parity
    let rs_path = tmp.path_str("casts.rs");
    let (c_rs, j_rs) = run_json(&[
        "codegen",
        &vch_path,
        "--target",
        "rust",
        "--rust-mode",
        "crate",
        "-o",
        &rs_path,
    ]);
    assert_eq!(c_rs, 0, "rust codegen failed: {j_rs}");
    let gen_rs = fs::read_to_string(&rs_path).unwrap();
    let rs_harness = r#"
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert_eq!(widen_u8(0u8), (0u32, 0u64, 0i64, int(0)));
    assert_eq!(widen_u8(255u8), (255u32, 255u64, 255i64, int(255)));
    assert_eq!(
        widen_u32(u32::MAX),
        (u64::from(u32::MAX), i64::from(u32::MAX), Int::from(u32::MAX))
    );
    assert_eq!(widen_u64_int(u64::MAX), Int::from(u64::MAX));
    assert_eq!(widen_i64_int(i64::MIN), Int::from(i64::MIN));

    assert_eq!(try_from_int(&(Int::from(i64::MIN) - int(1))), (None, None, None, None, None));
    assert_eq!(try_from_int(&Int::from(i64::MIN)), (Some(i64::MIN), None, None, None, None));
    assert_eq!(try_from_int(&int(-1)), (Some(-1i64), None, None, None, None));
    assert_eq!(try_from_int(&int(255)), (Some(255i64), Some(255u64), Some(255u32), Some(255u8), Some(255u8)));
    assert_eq!(try_from_int(&int(256)), (Some(256i64), Some(256u64), Some(256u32), None, None));
    assert_eq!(
        try_from_int(&Int::from(u32::MAX)),
        (Some(i64::from(u32::MAX)), Some(u64::from(u32::MAX)), Some(u32::MAX), None, None)
    );
    assert_eq!(
        try_from_int(&(Int::from(u32::MAX) + int(1))),
        (Some(i64::from(u32::MAX) + 1), Some(u64::from(u32::MAX) + 1), None, None, None)
    );
    assert_eq!(
        try_from_int(&(Int::from(i64::MAX) + int(1))),
        (None, Some(i64::MAX as u64 + 1), None, None, None)
    );
    assert_eq!(try_from_int(&Int::from(u64::MAX)), (None, Some(u64::MAX), None, None, None));
    assert_eq!(try_from_int(&(Int::from(u64::MAX) + int(1))), (None, None, None, None, None));

    assert_eq!(try_from_i64(i64::MIN), (None, None, None));
    assert_eq!(try_from_i64(-1i64), (None, None, None));
    assert_eq!(try_from_i64(0i64), (Some(0u64), Some(0u32), Some(0u8)));
    assert_eq!(try_from_i64(255i64), (Some(255u64), Some(255u32), Some(255u8)));
    assert_eq!(try_from_i64(256i64), (Some(256u64), Some(256u32), None));
    assert_eq!(try_from_i64(i64::from(u32::MAX) + 1), (Some(u64::from(u32::MAX) + 1), None, None));
    assert_eq!(try_from_i64(i64::MAX), (Some(i64::MAX as u64), None, None));

    assert_eq!(try_from_u64(255u64), (Some(255i64), Some(255u32), Some(255u8)));
    assert_eq!(try_from_u64(256u64), (Some(256i64), Some(256u32), None));
    assert_eq!(try_from_u64(u64::from(u32::MAX)), (Some(i64::from(u32::MAX)), Some(u32::MAX), None));
    assert_eq!(try_from_u64(u64::from(u32::MAX) + 1), (Some(i64::from(u32::MAX) + 1), None, None));
    assert_eq!(try_from_u64(i64::MAX as u64), (Some(i64::MAX), None, None));
    assert_eq!(try_from_u64(i64::MAX as u64 + 1), (None, None, None));
    assert_eq!(try_from_u64(u64::MAX), (None, None, None));

    assert_eq!(try_u32_to_u8(255u32), Some(255u8));
    assert_eq!(try_u32_to_u8(256u32), None);
    println!("SUITE2_RUST_OK");
}
"#;
    let rrun = compile_and_run_rust_harness(&gen_rs, rs_harness).expect("suite2 rust runs");
    assert!(rrun.stdout.contains("SUITE2_RUST_OK"), "{}", rrun.stdout);

    // Strict C11 parity on C11-representable values (`u64::to_int` tested up to INT64_MAX)
    let c_hdr = tmp.path_str("c2_casts.h");
    let (c_c, j_c) = run_json(&[
        "codegen", &vch_path, "--target", "c", "--prefix", "c2", "-o", &c_hdr,
    ]);
    assert_eq!(c_c, 0, "C11 codegen failed: {j_c}");
    assert_eq!(j_c["non_abi_items"], serde_json::json!([]));

    let c_driver = r#"
#include "c2_casts.h"
#include <assert.h>
#include <limits.h>
#include <stdio.h>

int main(void) {
    c2_tuple_u32_u64_i64_int_t w8 = c2_widen_u8((uint8_t)255u);
    assert(w8.f0 == UINT32_C(255) && w8.f1 == UINT64_C(255) && w8.f2 == 255LL && w8.f3 == 255LL);

    c2_tuple_u64_i64_int_t w32 = c2_widen_u32(UINT32_MAX);
    assert(w32.f0 == UINT64_C(4294967295) && w32.f1 == 4294967295LL && w32.f2 == 4294967295LL);

    assert(c2_widen_u64_int(UINT64_C(0)) == 0LL);
    assert(c2_widen_u64_int((uint64_t)INT64_MAX) == INT64_MAX);
    assert(c2_widen_i64_int(INT64_MIN) == INT64_MIN);
    assert(c2_widen_i64_int(INT64_MAX) == INT64_MAX);

    c2_tuple_opt_i64_opt_u64_opt_u32_opt_u8_opt_u8_t ti_min = c2_try_from_int(INT64_MIN);
    assert(ti_min.f0.is_some && ti_min.f0.value == INT64_MIN);
    assert(!ti_min.f1.is_some && !ti_min.f2.is_some && !ti_min.f3.is_some && !ti_min.f4.is_some);

    c2_tuple_opt_i64_opt_u64_opt_u32_opt_u8_opt_u8_t ti_255 = c2_try_from_int(255LL);
    assert(ti_255.f0.is_some && ti_255.f0.value == 255LL);
    assert(ti_255.f1.is_some && ti_255.f1.value == UINT64_C(255));
    assert(ti_255.f2.is_some && ti_255.f2.value == UINT32_C(255));
    assert(ti_255.f3.is_some && ti_255.f3.value == (uint8_t)255u);
    assert(ti_255.f4.is_some && ti_255.f4.value == (uint8_t)255u);

    c2_tuple_opt_i64_opt_u64_opt_u32_opt_u8_opt_u8_t ti_256 = c2_try_from_int(256LL);
    assert(ti_256.f0.is_some && ti_256.f1.is_some && ti_256.f2.is_some && !ti_256.f3.is_some && !ti_256.f4.is_some);

    c2_tuple_opt_u64_opt_u32_opt_u8_t from_i_neg = c2_try_from_i64(-1LL);
    assert(!from_i_neg.f0.is_some && !from_i_neg.f1.is_some && !from_i_neg.f2.is_some);

    c2_tuple_opt_u64_opt_u32_opt_u8_t from_i_max = c2_try_from_i64(INT64_MAX);
    assert(from_i_max.f0.is_some && from_i_max.f0.value == (uint64_t)INT64_MAX && !from_i_max.f1.is_some && !from_i_max.f2.is_some);

    c2_tuple_opt_i64_opt_u32_opt_u8_t from_u_over = c2_try_from_u64((uint64_t)INT64_MAX + UINT64_C(1));
    assert(!from_u_over.f0.is_some && !from_u_over.f1.is_some && !from_u_over.f2.is_some);

    c2_tuple_opt_i64_opt_u32_opt_u8_t from_u_max32 = c2_try_from_u64((uint64_t)UINT32_MAX);
    assert(from_u_max32.f0.is_some && from_u_max32.f0.value == (int64_t)UINT32_MAX);
    assert(from_u_max32.f1.is_some && from_u_max32.f1.value == UINT32_MAX);
    assert(!from_u_max32.f2.is_some);

    assert(c2_try_u32_to_u8(UINT32_C(255)).is_some && c2_try_u32_to_u8(UINT32_C(255)).value == (uint8_t)255u);
    assert(!c2_try_u32_to_u8(UINT32_C(256)).is_some);

    printf("SUITE2_C11_OK\n");
    return 0;
}
"#;
    let crun = compile_and_run_strict_c11(&tmp, "c2_casts.c", c_driver);
    assert!(crun.contains("SUITE2_C11_OK"), "{crun}");
}

// =============================================================================
// Suite 3: Kernel admit fixed-width domain checking + VPF proofs
// =============================================================================

#[test]
fn suite3_kernel_admit_fixed_width_domain_and_vpf_proofs() {
    let tmp = Scratch::new("suite3");

    let safe_src = r#"
pub total fn safe_i64_neg(x: i64) -> Option<i64> {
    if x == -9223372036854775808i64 {
        None
    } else {
        Some(-x)
    }
}

pub total fn safe_i64_div(a: i64, b: i64) -> Option<i64> {
    if b == 0i64 || (a == -9223372036854775808i64 && b == -1i64) {
        None
    } else {
        Some(a / b)
    }
}

pub total fn safe_u8_add(a: u8, b: u8) -> Option<u8> {
    if a > 255u8 - b {
        None
    } else {
        Some(a + b)
    }
}

pub total fn safe_u32_sub(a: u32, b: u32) -> Option<u32> {
    if a < b {
        None
    } else {
        Some(a - b)
    }
}

contract safe_u32_sub_spec(a: u32, b: u32) -> Option<u32>

pub total fn safe_u32_sub_checked(a: u32, b: u32) -> Option<u32> implements safe_u32_sub_spec {
    if a < b {
        None
    } else {
        Some(a - b)
    }
}

law sub_lt_is_none(a: u32, b: u32) for safe_u32_sub_spec
    requires a < b
{
    safe_u32_sub_spec(a, b) == None
}

contract fixed_ops_bundle(x: i64, y: i64, u: u8, v: u8, p: u32, q: u32) -> (Option<i64>, Option<i64>, Option<u8>, Option<u32>)

pub total fn run_safe_ops(x: i64, y: i64, u: u8, v: u8, p: u32, q: u32) -> (Option<i64>, Option<i64>, Option<u8>, Option<u32>)
    implements fixed_ops_bundle
{
    (safe_i64_neg(x), safe_i64_div(x, y), safe_u8_add(u, v), safe_u32_sub(p, q))
}

law neg_min_is_none() for fixed_ops_bundle {
    fixed_ops_bundle(-9223372036854775808i64, -1i64, 200u8, 56u8, 10u32, 20u32) == (None, None, None, None)
}

decision DEC_SAFE_DIV_MIN for fixed_ops_bundle {
    input: (-9223372036854775808i64, -1i64, 200u8, 56u8, 10u32, 20u32),
    expect: (None, None, None, None),
}

decision DEC_SAFE_ALL_OK for fixed_ops_bundle {
    input: (-42i64, -7i64, 200u8, 55u8, 30u32, 12u32),
    expect: (Some(42i64), Some(6i64), Some(255u8), Some(18u32)),
}
"#;
    let safe_path = tmp.write("safe_fixed.vch", safe_src);
    let (sm, safe_sir_res) = compile_single("safe_fixed.vch", safe_src);
    let safe_sir = safe_sir_res.expect("safe_fixed.vch compiles to SIR");
    for fname in [
        "safe_i64_neg",
        "safe_i64_div",
        "safe_u8_add",
        "safe_u32_sub",
        "safe_u32_sub_checked",
        "run_safe_ops",
    ] {
        let fid = safe_sir.find_function(fname).unwrap().id;
        let lowered = lower_function_env(&safe_sir, &sm, fid)
            .unwrap_or_else(|e| panic!("lower '{fname}' failed: {e}"));
        admit_env(&lowered.env)
            .unwrap_or_else(|e| panic!("admit_env '{fname}' failed unexpectedly: {e}"));
    }

    let safe_vpf = r#"
proof_module fixed_safe_proofs for run_safe_ops {
    theorem neg_min for run_safe_ops::neg_min_is_none():
        run_safe_ops(-9223372036854775808i64, -1i64, 200u8, 56u8, 10u32, 20u32)
            == ((None : Option<i64>), (None : Option<i64>), (None : Option<u8>), (None : Option<u32>))
    by {
        eval_eq;
    }

    theorem dec_min for run_safe_ops::DEC_SAFE_DIV_MIN():
        run_safe_ops(-9223372036854775808i64, -1i64, 200u8, 56u8, 10u32, 20u32)
            == ((None : Option<i64>), (None : Option<i64>), (None : Option<u8>), (None : Option<u32>))
    by {
        eval_eq;
    }

    theorem dec_ok for run_safe_ops::DEC_SAFE_ALL_OK():
        run_safe_ops(-42i64, -7i64, 200u8, 55u8, 30u32, 12u32)
            == (Some(42i64), Some(6i64), Some(255u8), Some(18u32))
    by {
        eval_eq;
    }
}
"#;
    let vpf_path = tmp.write("safe_fixed.vpf", safe_vpf);
    let cert_path = tmp.path_str("safe_fixed.vcert");
    let (cp, jp) = run_json(&[
        "prove",
        &safe_path,
        "--proof",
        &vpf_path,
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "prove safe_fixed failed: {jp}");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k3-v0");

    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        &safe_path,
        "--proof",
        &vpf_path,
        "--cert",
        &cert_path,
    ]);
    assert_eq!(ca, 0, "audit safe_fixed failed: {ja}");
    assert_eq!(ja["admitted"], true);
    assert_eq!(ja["vcl_version"], "vcl-k3-v0");
    assert_eq!(ja["universal_certificates"][0]["scope"], "UniversalProved");
    assert_eq!(ja["unproved_universal_obligations"], serde_json::json!([]));

    // Also verify a universally quantified `u32` law proved via `.vpf`!
    let u32_vpf = r#"
proof_module u32_sub_proofs for safe_u32_sub_checked {
    theorem sub_lt_none for safe_u32_sub_checked::sub_lt_is_none(a: u32, b: u32):
        (a < b) ==> (safe_u32_sub_checked(a, b) == (None : Option<u32>))
    by {
        intro h_lt;
        unfold safe_u32_sub_checked(a, b);
        case_split (a < b) as (h_t, h_f) {
            true => {
                rewrite h_t;
                reduce;
                refl;
            }
            false => {
                rewrite h_f in h_lt;
                contradiction h_lt;
            }
        }
    }
}
"#;
    let u32_vpf_path = tmp.write("u32_sub.vpf", u32_vpf);
    let u32_cert_path = tmp.path_str("u32_sub.vcert");
    let (cp_u, jp_u) = run_json(&[
        "prove",
        &safe_path,
        "--proof",
        &u32_vpf_path,
        "--cert-out",
        &u32_cert_path,
    ]);
    assert_eq!(cp_u, 0, "prove u32_sub failed: {jp_u}");
    let (ca_u, ja_u) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "safe_u32_sub_checked",
        &safe_path,
        "--proof",
        &u32_vpf_path,
        "--cert",
        &u32_cert_path,
    ]);
    assert_eq!(ca_u, 0, "audit u32_sub failed: {ja_u}");
    assert_eq!(ja_u["admitted"], true);
    assert_eq!(
        ja_u["universal_certificates"][0]["scope"],
        "UniversalProved"
    );
    assert_eq!(
        ja_u["unproved_universal_obligations"],
        serde_json::json!([])
    );

    // Negative: unguarded fixed-width operations MUST fail kernel admission!
    let unguarded = [
        (
            "unguarded_i64_neg",
            "bad_neg",
            "pub total fn bad_neg(x: i64) -> i64 { -x }",
        ),
        (
            "unguarded_i64_div_min",
            "bad_div",
            "pub total fn bad_div(a: i64, b: i64) -> Option<i64> { if b == 0i64 { None } else { Some(a / b) } }",
        ),
        (
            "unguarded_u8_add",
            "bad_u8_add",
            "pub total fn bad_u8_add(a: u8, b: u8) -> u8 { a + b }",
        ),
        (
            "unguarded_u32_sub",
            "bad_u32_sub",
            "pub total fn bad_u32_sub(a: u32, b: u32) -> u32 { a - b }",
        ),
    ];
    for (label, fname, code) in unguarded {
        let (usm, res) = compile_single(format!("{label}.vch"), code);
        let sir = res.unwrap_or_else(|d| panic!("{label} should pass sema/SIR: {d:?}"));
        let fid = sir.find_function(fname).unwrap().id;
        let lowered = lower_function_env(&sir, &usm, fid).expect("lower succeeds");
        let err = admit_env(&lowered.env)
            .expect_err(&format!("{label} MUST be rejected by kernel admit_env"));
        let msg = err.to_string();
        assert!(
            msg.contains("domain") || msg.contains("check") || msg.contains("Unresolved"),
            "unexpected kernel error for {label}: {msg}"
        );
    }
}

// =============================================================================
// Suite 4: Bytes protocol parser 4-way & dual-include C11 Route A × Route B
// =============================================================================

#[test]
fn suite4_bytes_protocol_parser_four_way_and_dual_include_c11() {
    let tmp = Scratch::new("suite4");

    let proto_src = r#"
pub enum FrameVerdict {
    BadHeader,
    EmptyPayload,
    Ack(u32),
    Data(u32),
}

contract parse_frame_spec(frame: Bytes) -> FrameVerdict

pub total fn parse_frame(frame: Bytes) -> FrameVerdict implements parse_frame_spec {
    if frame.is_empty() {
        return FrameVerdict::BadHeader;
    }
    let header_ok = match frame.slice(0, 5) {
        Some(hdr) => hdr == b"VCH\x01\0" && hdr.eq(b"VCH\x01\0") && hdr != Bytes::empty(),
        None => false,
    };
    if !header_ok {
        return FrameVerdict::BadHeader;
    }
    let kind_byte = match frame.get(5) {
        Some(k) => k,
        None => return FrameVerdict::BadHeader,
    };
    let kind_tag = match frame.slice(5, 6) {
        Some(t) => t,
        None => return FrameVerdict::BadHeader,
    };
    let payload = match frame.slice(6, frame.len()) {
        Some(p) => p,
        None => return FrameVerdict::BadHeader,
    };
    // Exercise zero-length slice on empty Bytes (must return Some(Bytes::empty()) safely)
    // and empty list conversion `Bytes::from_list([]) == Bytes::empty()`.
    let empty_slice_ok = match Bytes::empty().slice(0, 0) {
        Some(e) => e.is_empty() && e.len() == 0 && e == Bytes::from_list([]),
        None => false,
    };
    if !empty_slice_ok {
        return FrameVerdict::BadHeader;
    }
    if payload.is_empty() {
        return FrameVerdict::EmptyPayload;
    }
    let mut sum = 0u32;
    for b in payload {
        let bv = u8::to_u32(b);
        if sum <= 4294967295u32 - bv {
            sum = sum + bv;
        }
    }
    // Exercise `.to_list()` + `Bytes::from_list(...)` roundtrip and `.get(0)` consistency
    let rt_ok = Bytes::from_list(kind_tag.to_list()) == kind_tag
        && kind_tag.get(0) == Some(kind_byte);
    if !rt_ok {
        return FrameVerdict::BadHeader;
    }
    match kind_tag {
        b"\x01" => FrameVerdict::Ack(sum),
        b"\xff" => FrameVerdict::Data(sum),
        _ => FrameVerdict::BadHeader,
    }
}

pub total fn classify_short_bytes(bs: Bytes) -> Int {
    match bs {
        b"OK" => 1,
        b"\x00\xff" => 2,
        _ => {
            match bs.slice(0, 0) {
                Some(e) if e.len() == 0 => 3,
                _ => -1,
            }
        }
    }
}

law empty_frame_is_bad() for parse_frame_spec {
    parse_frame_spec(Bytes::empty()) == FrameVerdict::BadHeader
}

decision DEC_PROTO_ACK for parse_frame_spec {
    input: (b"VCH\x01\0\x01AB"),
    expect: FrameVerdict::Ack(131u32),
}

decision DEC_PROTO_EMPTY_PAYLOAD for parse_frame_spec {
    input: (b"VCH\x01\0\x01"),
    expect: FrameVerdict::EmptyPayload,
}
"#;
    let proto_path = tmp.write("proto.vch", proto_src);

    // 1. Leg 1: SIR interpreter
    let (_sm, sir_res) = compile_single("proto.vch", proto_src);
    let sir = sir_res.expect("proto.vch must compile to SIR");
    let fn_parse = sir.find_function("parse_frame").unwrap().id;
    let fn_short = sir.find_function("classify_short_bytes").unwrap().id;

    let eval_parse = |bytes: &[u8]| {
        evaluate_function(&sir, fn_parse, &[SirValue::Bytes(bytes.to_vec())], 20_000)
            .expect("eval parse_frame")
            .0
    };
    let mut ack_ab = b"VCH\x01\0\x01AB".to_vec();
    let v_ack = eval_parse(&ack_ab);
    assert!(
        matches!(&v_ack, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Ack" && **p == SirValue::U32(131)),
        "got {v_ack}"
    );
    ack_ab[5] = 0xff;
    let v_data = eval_parse(&ack_ab);
    assert!(
        matches!(&v_data, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Data" && **p == SirValue::U32(131)),
        "got {v_data}"
    );
    let v_empty_payload = eval_parse(b"VCH\x01\0\x01");
    assert!(
        matches!(&v_empty_payload, SirValue::Enum { variant_name, payload: None, .. } if variant_name == "EmptyPayload")
    );
    let v_bad = eval_parse(b"");
    assert!(
        matches!(&v_bad, SirValue::Enum { variant_name, payload: None, .. } if variant_name == "BadHeader")
    );
    assert_eq!(
        evaluate_function(&sir, fn_short, &[SirValue::Bytes(b"OK".to_vec())], 5_000)
            .unwrap()
            .0,
        SirValue::Int(BigInt::from(1))
    );
    assert_eq!(
        evaluate_function(&sir, fn_short, &[SirValue::Bytes(vec![0x00, 0xff])], 5_000)
            .unwrap()
            .0,
        SirValue::Int(BigInt::from(2))
    );

    // 2. Leg 2: VPF proof + audit (`vcl-k3-v0`)
    let vpf_src = r#"
proof_module proto_proofs for parse_frame {
    theorem empty_is_bad for parse_frame::empty_frame_is_bad():
        parse_frame(Bytes::empty()) == FrameVerdict::BadHeader
    by {
        eval_eq;
    }

    theorem dec_ack for parse_frame::DEC_PROTO_ACK():
        parse_frame(b"VCH\x01\0\x01AB") == FrameVerdict::Ack(131u32)
    by {
        eval_eq;
    }

    theorem dec_empty for parse_frame::DEC_PROTO_EMPTY_PAYLOAD():
        parse_frame(b"VCH\x01\0\x01") == FrameVerdict::EmptyPayload
    by {
        eval_eq;
    }
}
"#;
    let vpf_path = tmp.write("proto.vpf", vpf_src);
    let cert_path = tmp.path_str("proto.vcert");
    let (cp, jp) = run_json(&[
        "prove",
        &proto_path,
        "--proof",
        &vpf_path,
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "prove proto failed: {jp}");
    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        &proto_path,
        "--proof",
        &vpf_path,
        "--cert",
        &cert_path,
    ]);
    assert_eq!(ca, 0, "audit proto failed: {ja}");
    assert_eq!(ja["vcl_version"], "vcl-k3-v0");

    // 3. Leg 3: Rust codegen parity
    let rs_path = tmp.path_str("proto.rs");
    let (c_rs, j_rs) = run_json(&[
        "codegen",
        &proto_path,
        "--target",
        "rust",
        "--rust-mode",
        "crate",
        "-o",
        &rs_path,
    ]);
    assert_eq!(c_rs, 0, "proto rust codegen failed: {j_rs}");
    let gen_rs = fs::read_to_string(&rs_path).unwrap();
    let rs_harness = r#"
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert_eq!(parse_frame(&bytes_empty()), FrameVerdict::BadHeader);
    assert_eq!(parse_frame(&Bytes(b"VCH\x01\0\x01AB".to_vec())), FrameVerdict::Ack(131u32));
    assert_eq!(parse_frame(&Bytes(b"VCH\x01\0\xffAB".to_vec())), FrameVerdict::Data(131u32));
    assert_eq!(parse_frame(&Bytes(b"VCH\x01\0\x01".to_vec())), FrameVerdict::EmptyPayload);
    assert_eq!(parse_frame(&Bytes(b"BAD".to_vec())), FrameVerdict::BadHeader);
    assert_eq!(classify_short_bytes(&Bytes(b"OK".to_vec())), int(1));
    assert_eq!(classify_short_bytes(&Bytes(vec![0x00u8, 0xffu8])), int(2));
    assert_eq!(classify_short_bytes(&bytes_empty()), int(3));
    println!("SUITE4_RUST_OK");
}
"#;
    let rrun = compile_and_run_rust_harness(&gen_rs, rs_harness).expect("proto rust harness runs");
    assert!(rrun.stdout.contains("SUITE4_RUST_OK"), "{}", rrun.stdout);

    // 4. Leg 4: Strict C11 Route A × Route B in BOTH `#include` orders
    let domain_toml = tmp.write(
        "proto_domain.toml",
        r#"
[[inputs]]
frame = []

[[inputs]]
frame = [86, 67, 72, 1, 0, 1, 65, 66]

[[inputs]]
frame = [86, 67, 72, 1, 0, 255, 10, 20, 30]

[[inputs]]
frame = [86, 67, 72, 1, 0, 1]

[[inputs]]
frame = [86, 67, 72, 1, 0, 99, 1]

[[inputs]]
frame = "SHORT"
"#,
    );
    let prod_h = tmp.path_str("proto_prod.h");
    let oracle_h = tmp.path_str("proto_oracle.h");

    let (c_prod, j_prod) = run_json(&[
        "codegen",
        &proto_path,
        "--target",
        "c",
        "--prefix",
        "pr",
        "-o",
        &prod_h,
    ]);
    assert_eq!(c_prod, 0, "C11 Route B failed: {j_prod}");
    assert_eq!(j_prod["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_prod["non_abi_items"], serde_json::json!([]));

    let (c_ora, j_ora) = run_json(&[
        "export-c",
        &proto_path,
        "--target",
        "parse_frame_spec",
        "--oracle",
        "parse_frame",
        "--domain",
        &domain_toml,
        "--prefix",
        "pr",
        "-o",
        &oracle_h,
    ]);
    assert_eq!(c_ora, 0, "C11 Route A export-c failed: {j_ora}");
    assert_eq!(j_ora["case_counts"]["decision_exact"], 2);
    assert_eq!(j_ora["case_counts"]["sampled_oracle"], 6);

    let make_driver = |includes: &str, tag: &str| {
        format!(
            r#"
{includes}
#include <assert.h>
#include <stdio.h>

int main(void) {{
    size_t checked = 0u;
    for (size_t i = 0u; i < PR_PARSE_FRAME_SPEC_CASE_COUNT; ++i) {{
        const pr_parse_frame_spec_case_t *tc = &pr_parse_frame_spec_cases[i];
        pr_FrameVerdict_t actual = pr_parse_frame(&tc->input.frame);
        assert(pr_parse_frame_spec_check_output(tc, &actual));
        ++checked;
    }}
    pr_bytes_t null_empty = {{ .data = NULL, .len = (size_t)0u }};
    assert(pr_classify_short_bytes(&null_empty) == 3);

    const uint8_t ok_arr[2] = {{ (uint8_t)'O', (uint8_t)'K' }};
    pr_bytes_t ok_b = {{ .data = ok_arr, .len = (size_t)2u }};
    assert(pr_classify_short_bytes(&ok_b) == 1);

    const uint8_t mag_arr[2] = {{ (uint8_t)0x00u, (uint8_t)0xffu }};
    pr_bytes_t mag_b = {{ .data = mag_arr, .len = (size_t)2u }};
    assert(pr_classify_short_bytes(&mag_b) == 2);

    printf("{tag}_OK checked=%zu\n", checked);
    return 0;
}}
"#
        )
    };

    let out_ab = compile_and_run_strict_c11(
        &tmp,
        "proto_ab.c",
        &make_driver(
            "#include \"proto_oracle.h\"\n#include \"proto_prod.h\"",
            "SUITE4_AB",
        ),
    );
    assert!(out_ab.contains("SUITE4_AB_OK checked=8"), "{out_ab}");

    let out_ba = compile_and_run_strict_c11(
        &tmp,
        "proto_ba.c",
        &make_driver(
            "#include \"proto_prod.h\"\n#include \"proto_oracle.h\"",
            "SUITE4_BA",
        ),
    );
    assert!(out_ba.contains("SUITE4_BA_OK checked=8"), "{out_ba}");
}

// =============================================================================
// Suite 5: Legacy `vcl-k2-v2` certificate and lockfile downgrade rejection
// =============================================================================

#[test]
fn suite5_legacy_vcl_k2_v2_cert_and_lockfile_rejected_no_silent_upgrade() {
    let tmp = Scratch::new("suite5");

    let spec_src = r#"
contract clamp_u8(x: u32) -> u8

pub total fn clamp_u8_impl(x: u32) -> u8 implements clamp_u8 {
    match u32::try_to_u8(x) {
        Some(b) => b,
        None => 255u8,
    }
}

law clamp_overflow_saturates() for clamp_u8 {
    clamp_u8(300u32) == 255u8
}

decision DEC_CLAMP_OK for clamp_u8 {
    input: (42u32),
    expect: 42u8,
}
"#;
    let vch_path = tmp.write("specs/clamp.vch", spec_src);

    let vpf_src = r#"
proof_module clamp_u8_proofs for clamp_u8_impl {
    theorem clamp_ovf for clamp_u8_impl::clamp_overflow_saturates():
        clamp_u8_impl(300u32) == 255u8
    by {
        eval_eq;
    }

    theorem dec_ok for clamp_u8_impl::DEC_CLAMP_OK():
        clamp_u8_impl(42u32) == 42u8
    by {
        eval_eq;
    }
}
"#;
    let vpf_path = tmp.write("proofs/clamp.vpf", vpf_src);

    let cfg_src = r#"
[project]
name = "m22-legacy-reject-test"
files = ["specs/clamp.vch"]
certs_lock = "vouch.certs.lock"

[layout]
specs = ["specs/"]
proofs = ["proofs/"]

[assumptions]
allowed = []

[[proofs]]
kind = "vpf"
path = "proofs/clamp.vpf"
target = "clamp_u8_impl"

[[gates]]
target = "clamp_u8_impl"
property = "law:clamp_overflow_saturates"
allow_evidence = ["Proved"]

[[gates]]
target = "clamp_u8_impl"
property = "decisions"
allow_evidence = ["ProvedClosed"]
"#;
    let cfg_path = tmp.write("vouch.toml", cfg_src);
    let cert_path = tmp.path_str("clamp.vcert");
    let lock_path = tmp.path("vouch.certs.lock");

    // 1. Fresh prove emits `vcl-k3-v0` and passes `audit --no-cache`.
    let (cp, jp) = run_json(&[
        "prove",
        &vch_path,
        "--proof",
        &vpf_path,
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "prove failed: {jp}");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k3-v0");

    // Write valid `vcl-k3-v0` lockfile via `gate --write-lock --no-cache`.
    let (cg, jg) = run_json(&["gate", "--config", &cfg_path, "--write-lock", "--no-cache"]);
    assert_eq!(cg, 0, "gate --write-lock failed: {jg}");
    assert_eq!(jg["vcl_version"], "vcl-k3-v0");
    assert!(lock_path.exists());

    // 2. Downgrade `.vcert` to legacy `"vcl-k2-v2"` -> `audit --no-cache` exits 4!
    let orig_cert = fs::read_to_string(&cert_path).unwrap();
    let legacy_cert = orig_cert.replace("vcl-k3-v0", "vcl-k2-v2");
    assert_ne!(legacy_cert, orig_cert);
    fs::write(&cert_path, &legacy_cert).unwrap();

    let (ca_bad, ja_bad) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        &vpf_path,
        "--cert",
        &cert_path,
        &vch_path,
    ]);
    assert_eq!(ca_bad, 4, "legacy vcl-k2-v2 cert must exit 4: {ja_bad}");
    let cert_reason = ja_bad["reason"].as_str().unwrap_or("");
    assert!(
        cert_reason.contains("vcl-k2-v2") && cert_reason.contains("vcl-k3-v0"),
        "expected version mismatch in reason, got: {cert_reason}"
    );
    // No silent upgrade of `.vcert`
    assert!(
        fs::read_to_string(&cert_path)
            .unwrap()
            .contains("vcl-k2-v2")
    );

    // Restore valid cert.
    fs::write(&cert_path, &orig_cert).unwrap();

    // 3. Downgrade `vouch.certs.lock` to legacy `"vcl-k2-v2"` -> `gate --no-cache` exits 4!
    let orig_lock = fs::read_to_string(&lock_path).unwrap();
    let legacy_lock = orig_lock.replace("vcl-k3-v0", "vcl-k2-v2");
    assert_ne!(legacy_lock, orig_lock);
    fs::write(&lock_path, &legacy_lock).unwrap();

    let (cg_bad, jg_bad) = run_json(&["gate", "--config", &cfg_path, "--no-cache"]);
    assert_eq!(cg_bad, 4, "legacy vcl-k2-v2 lockfile must exit 4: {jg_bad}");
    let lock_msg = jg_bad["diagnostics"]
        .as_array()
        .and_then(|arr| arr.first())
        .and_then(|d| d["message"].as_str())
        .or_else(|| jg_bad["reason"].as_str())
        .unwrap_or("");
    assert!(
        lock_msg.contains("vcl-k2-v2") && lock_msg.contains("vcl-k3-v0"),
        "expected lockfile version mismatch message, got: {jg_bad}"
    );
    // Lockfile on disk must remain untouched (no silent upgrade!).
    assert_eq!(fs::read_to_string(&lock_path).unwrap(), legacy_lock);
}

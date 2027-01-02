#![forbid(unsafe_code)]
//! Phase 2 (M2.1) acceptance and regression suite:
//! 1. Modular positive features: inline `mod`, out-of-line `mod <name>;` (`<name>.vch` and
//!    `<name>/mod.vch`), nested submodules, `pub` visibility, `use` / `pub use` / grouped & aliased
//!    imports, `self::` / `super::` / `crate::`, cross-module `implements`/`law`/`decision`/`@verify`,
//!    `Checked<T, m::pred>`, and canonical `__` symbol isolation across sibling modules.
//! 2. Modular fail-closed diagnostics (`E0218`, `E0219`, `E0103`, `E0202`, `E0201`).
//! 3. `vouch gate` `[layout]` enforcement with explicit `use` dependencies and shared `Result<T, E>`.
//! 4. `Result<T, E>` and `?` four-way verification across SIR + `vouch-explore`, VCL `.vpf` proof
//!    verified by `vouch-kernel`, Rust codegen (`rustc --edition 2024 -D warnings`), and strict C11
//!    (`-std=c11 -O2 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic`).
//! 5. All 8 `?` operator fail-closed negative cases (`E0203` / `E0103`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::compile_and_run_rust_harness;
use vouch_explore::{SirValue, evaluate_function};
use vouch_front::check_sources;
use vouch_sir::{compile, compile_single};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("vouch_m21_{tag}_{}_{}", std::process::id(), id));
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
    let cc = find_c_compiler().expect("strict C11 compiler required for M2.1 harness");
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
    let ran = Command::new(&bin_path)
        .output()
        .expect("execute compiled C11 binary");
    assert!(
        ran.status.success(),
        "C11 binary failed for {c_name}:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ran.stdout),
        String::from_utf8_lossy(&ran.stderr),
    );
    String::from_utf8_lossy(&ran.stdout).into_owned()
}

fn assert_front_error(sources: &[(&str, &str)], expected_code: &str, msg_substr: &str) {
    let owned: Vec<(String, String)> = sources
        .iter()
        .map(|(n, s)| ((*n).to_string(), (*s).to_string()))
        .collect();
    let (_sm, res) = check_sources(&owned);
    let diags = res.expect_err("expected front-end failure, but check_sources succeeded");
    assert!(
        diags
            .iter()
            .any(|d| d.code.to_string() == expected_code && d.message.contains(msg_substr)),
        "expected {expected_code} containing `{msg_substr}`, got diagnostics: {diags:?}"
    );
}

fn assert_single_front_error(src: &str, expected_code: &str, msg_substr: &str) {
    assert_front_error(&[("test.vch", src)], expected_code, msg_substr);
}

// =============================================================================
// Suite 1: Modular positive features & canonical symbol isolation
// =============================================================================

#[test]
fn suite1_modular_positive_features_and_canon_isolation() {
    let tmp = Scratch::new("suite1");

    let main_src = r#"
pub mod math;
mod pkg;

pub use pkg::{SecretErr as ApiErr, compute as pkg_compute};
use math::sub::bump as inc_one;

pub mod checks {
    pub total fn is_pos(x: Int) -> Bool { x > 0 }
    pub spec nonneg(x: Int) -> Bool { x >= 0 }
}

pub mod same_a {
    pub struct Entry { pub x: Int }
    pub enum Mode { Fast, Slow }
    pub total fn val(e: Entry, m: Mode) -> Int {
        match m {
            Mode::Fast => e.x + 1,
            Slow => e.x + 2,
        }
    }
}

pub mod same_b {
    pub struct Entry { pub x: Int }
    pub enum Mode { Fast, Slow }
    pub total fn val(e: Entry, m: Mode) -> Int {
        match m {
            Mode::Fast => e.x + 100,
            Slow => e.x + 200,
        }
    }
}

pub mod facade {
    use super::ApiErr;
    pub type PosInt = Checked<Int, crate::checks::is_pos>;
    pub type NonNegInt = Checked<Int, super::checks::nonneg>;

    pub total fn helper(x: Int) -> Int { x + 10 }

    pub total fn combined(p: PosInt, n: NonNegInt) -> Int {
        let b = super::math::add(p.value(), n.value());
        let ea = crate::same_a::Entry { x: b };
        let eb = crate::same_b::Entry { x: b };
        self::helper(
            crate::same_a::val(ea, crate::same_a::Mode::Fast)
            + crate::same_b::val(eb, crate::same_b::Mode::Slow)
        )
    }

    pub total fn use_api(flag: Bool) -> ApiErr {
        let _ = crate::pkg_compute(3);
        if flag { ApiErr::NegInput } else { ApiErr::ZeroInput }
    }
}

pub mod spec_layer {
    pub contract Calc(x: Int) -> Int
        ensures |r| r == x + 1
}

mod impl_layer {
    use super::spec_layer::Calc;

    pub total fn w(x: Int, r: Int) -> Bool { r == x + 1 }

    pub total fn fb(x: Int) -> Int implements Calc {
        x + 1
    }

    @verify(witness = self::w, fallback = self::fb)
    pub total fn cand(x: Int) -> Int implements Calc {
        super::inc_one(x)
    }
}

law law_calc(x: Int) for spec_layer::Calc {
    spec_layer::Calc(x) == x + 1
}

decision dec_calc for spec_layer::Calc {
    input: (5),
    expect: 6,
}
"#;

    let math_src = r#"
pub mod sub;
pub total fn add(x: Int, y: Int) -> Int {
    self::sub::bump(x) + y
}
"#;

    let math_sub_src = r#"
pub total fn bump(x: Int) -> Int { x + 1 }
"#;

    let pkg_mod_src = r#"
pub mod nested;
pub enum SecretErr { NegInput, ZeroInput }
pub total fn compute(x: Int) -> Int { nested::double(x) }
"#;

    let pkg_nested_src = r#"
pub total fn double(x: Int) -> Int { x * 2 }
"#;

    let main_p = tmp.write("main.vch", main_src);
    let math_p = tmp.write("math.vch", math_src);
    let math_sub_p = tmp.write("math/sub.vch", math_sub_src);
    let pkg_mod_p = tmp.write("pkg/mod.vch", pkg_mod_src);
    let pkg_nested_p = tmp.write("pkg/nested.vch", pkg_nested_src);

    // 1. CLI single-entry `vouch check --target ... main.vch` automatically discovers all out-of-line modules!
    let (code, j) = run_json(&["check", "--target", "impl_layer__cand", &main_p]);
    assert_eq!(code, 0, "vouch check main.vch failed: {j}");

    // 2. Compile to SIR and verify canonical names + semantics across isolated sibling modules.
    let sources = vec![
        (main_p, main_src.to_string()),
        (math_p, math_src.to_string()),
        (math_sub_p, math_sub_src.to_string()),
        (pkg_mod_p, pkg_mod_src.to_string()),
        (pkg_nested_p, pkg_nested_src.to_string()),
    ];
    let (_sm, sir_res) = compile(&sources);
    let sir = sir_res.expect("multi-file modular project must compile to SIR");

    for expected_fn in [
        "math__add",
        "math__sub__bump",
        "pkg__compute",
        "pkg__nested__double",
        "same_a__val",
        "same_b__val",
        "facade__combined",
        "impl_layer__cand",
    ] {
        assert!(
            sir.find_function(expected_fn).is_some(),
            "missing canonical SIR function '{expected_fn}'"
        );
    }

    let fn_combined = sir.find_function("facade__combined").unwrap();
    let fn_is_pos = sir.find_function("checks__is_pos").unwrap();
    let fn_nonneg_body = sir.find_function("checks__nonneg$body").unwrap();
    let p_checked = SirValue::Checked {
        pred_id: fn_is_pos.id,
        pred_name: "checks__is_pos".to_string(),
        value: Box::new(SirValue::Int(BigInt::from(4))),
    };
    let n_checked = SirValue::Checked {
        pred_id: fn_nonneg_body.id,
        pred_name: "checks__nonneg".to_string(),
        value: Box::new(SirValue::Int(BigInt::from(5))),
    };
    let (val, _) = evaluate_function(&sir, fn_combined.id, &[p_checked, n_checked], 10_000)
        .expect("evaluate facade__combined");
    // math::add(4, 5) = (4 + 1) + 5 = 10; same_a::Fast(10) = 11; same_b::Slow(10) = 210; + 10 = 231.
    assert_eq!(val, SirValue::Int(BigInt::from(231)));

    let fn_pkg = sir.find_function("pkg__compute").unwrap();
    let (val_pkg, _) =
        evaluate_function(&sir, fn_pkg.id, &[SirValue::Int(BigInt::from(7))], 10_000)
            .expect("evaluate pkg__compute");
    assert_eq!(val_pkg, SirValue::Int(BigInt::from(14)));
}

// =============================================================================
// Suite 2: Modular fail-closed diagnostics
// =============================================================================

#[test]
fn suite2_modular_fail_closed_diagnostics() {
    // 1. E0218 on private fn, struct, enum, type, contract, and nested private mod.
    assert_single_front_error(
        "mod m { total fn secret() -> Int { 1 } } total fn f() -> Int { m::secret() }",
        "E0218",
        "private",
    );
    assert_single_front_error(
        "mod m { struct Hidden { pub x: Int } } total fn f() -> m::Hidden { m::Hidden { x: 1 } }",
        "E0218",
        "private",
    );
    assert_single_front_error(
        "mod m { enum HiddenE { A } } total fn f() -> m::HiddenE { m::HiddenE::A }",
        "E0218",
        "private",
    );
    assert_single_front_error(
        "mod m { type HiddenAlias = Int } total fn f(x: m::HiddenAlias) -> Int { x }",
        "E0218",
        "private",
    );
    assert_single_front_error(
        "mod m { contract HiddenC(x: Int) -> Int } total fn f(x: Int) -> Int implements m::HiddenC { x }",
        "E0218",
        "private",
    );
    assert_single_front_error(
        r#"
        mod outer {
            mod inner { pub total fn f() -> Int { 1 } }
        }
        mod caller {
            use crate::outer::inner::f;
            pub total fn g() -> Int { f() }
        }
        "#,
        "E0218",
        "private",
    );

    // 2. E0218 on `pub use` re-exporting a private item from parent module.
    assert_single_front_error(
        r#"
        mod outer {
            total fn priv_helper() -> Int { 1 }
            pub mod api {
                pub use super::priv_helper;
            }
        }
        "#,
        "E0218",
        "re-export",
    );

    // 3. E0219 on `use` cycle between sibling modules.
    assert_single_front_error(
        r#"
        mod a {
            use super::b::fb;
            pub total fn fa(x: Int) -> Int { x }
            pub total fn ca(x: Int) -> Int { fb(x) }
        }
        mod b {
            use super::a::fa;
            pub total fn fb(x: Int) -> Int { x }
            pub total fn cb(x: Int) -> Int { fa(x) }
        }
        "#,
        "E0219",
        "cyclic module dependency",
    );

    // 4. E0219 on out-of-line `mod` file cycle in BOTH file orders.
    let tmp = Scratch::new("mod_cycle");
    #[cfg(unix)]
    {
        let cyc_dir = tmp.path("file_cyc");
        fs::create_dir_all(cyc_dir.join("m/n")).unwrap();
        let f_a = cyc_dir.join("m/mod.vch");
        let f_b = cyc_dir.join("m/n/mod.vch");
        fs::write(&f_a, "pub mod n;\n").unwrap();
        fs::write(&f_b, "pub mod back;\n").unwrap();
        std::os::unix::fs::symlink(f_a.parent().unwrap(), cyc_dir.join("m/n/back")).unwrap();
        let root_file = cyc_dir.join("main.vch");
        fs::write(&root_file, "pub mod m;\n").unwrap();
        let root_s = root_file.to_string_lossy().into_owned();
        let a_s = f_a.to_string_lossy().into_owned();
        let b_s = f_b.to_string_lossy().into_owned();
        assert_front_error(
            &[
                (&root_s, "pub mod m;\n"),
                (&a_s, "pub mod n;\n"),
                (&b_s, "pub mod back;\n"),
            ],
            "E0219",
            "cyclic",
        );
        // Reverse order (mounted files before root) must ALSO catch the cycle!
        assert_front_error(
            &[
                (&b_s, "pub mod back;\n"),
                (&a_s, "pub mod n;\n"),
                (&root_s, "pub mod m;\n"),
            ],
            "E0219",
            "cyclic",
        );
    }

    // 5. E0103 on glob `use` and nested `use` groups.
    assert_single_front_error(
        "mod m { pub total fn f() -> Int { 1 } } use m::*;",
        "E0103",
        "wildcard",
    );
    assert_single_front_error(
        "mod m { pub mod s { pub total fn f() -> Int { 1 } } } use m::{s::{f}};",
        "E0103",
        "nested",
    );

    // 6. E0202 on missing out-of-line `mod`.
    let miss_p = tmp.write("miss/main.vch", "pub mod missing;\n");
    let (code_miss, j_miss) = run_json(&["check", "--target", "main", &miss_p]);
    assert_ne!(code_miss, 0);
    assert!(
        j_miss["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E0202"),
        "expected E0202 for missing out-of-line mod, got {j_miss}"
    );

    // 7. E0201 on ambiguous `dup.vch` + `dup/mod.vch`.
    let amb_main = tmp.write("amb/main.vch", "pub mod dup;\n");
    tmp.write("amb/dup.vch", "pub total fn a() -> Int { 1 }\n");
    tmp.write("amb/dup/mod.vch", "pub total fn b() -> Int { 2 }\n");
    let (code_amb, j_amb) = run_json(&["check", "--target", "main", &amb_main]);
    assert_ne!(code_amb, 0);
    assert!(
        j_amb["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E0201"),
        "expected E0201 for ambiguous dup.vch + dup/mod.vch, got {j_amb}"
    );
}

// =============================================================================
// Suite 3: `vouch gate` `[layout]` with `use_edges` & shared `Result<T, E>`
// =============================================================================

#[test]
fn suite3_gate_layout_enforcement_with_modules_and_result() {
    // Case A: unused `use` from specs -> src must fail `[layout]`.
    {
        let tmp = Scratch::new("gate_unused_use");
        tmp.write(
            "src/impl_mod.vch",
            "pub total fn helper(x: Int) -> Int { x + 1 }\n",
        );
        tmp.write(
            "specs/spec_mod.vch",
            r#"
use impl_mod::helper;
pub contract IdC(x: Int) -> Int
    ensures |r| r == x
"#,
        );
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "unused-use-layout"
files = ["specs/spec_mod.vch", "src/impl_mod.vch"]

[layout]
specs = ["specs/"]
src = ["src/"]

[assumptions]
allowed = []
"#,
        );
        let (code, j) = run_json(&["gate", "--config", &cfg, "--no-cache"]);
        assert_ne!(
            code, 0,
            "expected layout failure for unused cross-layer `use`: {j}"
        );
        let text = j.to_string();
        assert!(
            text.contains("helper") || text.contains("specs") || text.contains("one-way"),
            "unexpected layout error payload: {j}"
        );
    }

    // Case B: valid `src -> specs` with shared `Result<SpecOut, SpecErr>` passes regardless of file order
    // (including when `src/a_impl.vch` appears before `specs/z_spec.vch`).
    {
        let tmp = Scratch::new("gate_result_shared");
        tmp.write(
            "src/a_impl.vch",
            r#"
pub total fn parse_impl(x: Int) -> Result<SpecOut, SpecErr> implements parse_val {
    if x < 0 {
        Result::Err(SpecErr::Neg)
    } else {
        Result::Ok(SpecOut { val: x })
    }
}
"#,
        );
        tmp.write(
            "specs/z_spec.vch",
            r#"
pub struct SpecOut { pub val: Int }
pub enum SpecErr { Neg }

pub spec parse_val(x: Int) -> Result<SpecOut, SpecErr> {
    if x < 0 {
        Err(SpecErr::Neg)
    } else {
        Ok(SpecOut { val: x })
    }
}

decision DEC_OK for parse_val {
    input: (7),
    expect: Result::Ok(SpecOut { val: 7 }),
}
"#,
        );
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "shared-result-layout"
files = ["src/a_impl.vch", "specs/z_spec.vch"]

[layout]
specs = ["specs/"]
src = ["src/"]

[assumptions]
allowed = []

[[gates]]
target = "parse_val"
property = "decisions"
allow_evidence = ["ProvedClosed"]
"#,
        );
        let (code, j) = run_json(&["gate", "--config", &cfg, "--no-cache"]);
        assert_eq!(
            code, 0,
            "valid shared Result<SpecOut, SpecErr> must pass gate: {j}"
        );
    }

    // Case C: `specs` mentioning `Result<SrcSecret, SpecErr>` fails `[layout]`.
    {
        let tmp = Scratch::new("gate_result_leak");
        tmp.write("src/a_impl.vch", "pub struct SrcSecret { pub s: Int }\n");
        tmp.write(
            "specs/z_spec.vch",
            r#"
pub enum SpecErr { Neg }
pub contract BadSpec(x: Int) -> Result<SrcSecret, SpecErr>
    ensures |_r| true
"#,
        );
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "leaked-result-layout"
files = ["src/a_impl.vch", "specs/z_spec.vch"]

[layout]
specs = ["specs/"]
src = ["src/"]

[assumptions]
allowed = []
"#,
        );
        let (code, j) = run_json(&["gate", "--config", &cfg, "--no-cache"]);
        assert_ne!(
            code, 0,
            "specs returning Result<SrcSecret, _> must fail layout: {j}"
        );
    }
}

// =============================================================================
// Suite 4: `Result<T, E>` + `?` four-way verification
// =============================================================================

#[test]
fn suite4_result_and_try_four_way_verification() {
    let tmp = Scratch::new("suite4");
    let src = r#"
pub enum MathErr {
    Negative(Int),
    TooLarge(Int),
}

pub total fn check_nonneg(x: Int) -> Result<Int, MathErr> {
    if x < 0 {
        Result::Err(MathErr::Negative(x))
    } else {
        Result::Ok(x)
    }
}

pub contract BoundedSpec(x: Int) -> Result<Int, MathErr>

pub total fn check_bounded(x: Int) -> Result<Int, MathErr> implements BoundedSpec {
    let v: Int = check_nonneg(x)?;
    if v > 100 {
        Err(MathErr::TooLarge(v))
    } else {
        Ok(v)
    }
}

pub total fn chain_add(a: Int, b: Int) -> Result<Int, MathErr> {
    Ok(check_bounded(a)? + check_bounded(b)?)
}

pub total fn sum_valid(xs: List<Int>) -> Result<Int, MathErr> {
    let mut acc = 0;
    for x in xs {
        let v: Int = check_bounded(x)?;
        acc = acc + v;
    }
    Ok(acc)
}

law bounded_neg_fails(x: Int) for BoundedSpec
    requires x < 0
{
    BoundedSpec(x) == Result::Err(MathErr::Negative(x))
}

decision DEC_BOUNDED_OK for BoundedSpec {
    input: (42),
    expect: Result::Ok(42),
}

decision DEC_BOUNDED_ERR for BoundedSpec {
    input: (-3),
    expect: Result::Err(MathErr::Negative(-3)),
}
"#;

    let vch_path = tmp.write("result_flow.vch", src);

    // Leg 1: SIR + `vouch-explore`
    let (_sm, sir_res) = compile_single("result_flow.vch", src);
    let sir = sir_res.expect("result_flow.vch must compile to SIR");
    let fn_bounded = sir.find_function("check_bounded").unwrap();
    let fn_chain = sir.find_function("chain_add").unwrap();
    let fn_sum = sir.find_function("sum_valid").unwrap();

    let eval_b = |x: i64| {
        evaluate_function(
            &sir,
            fn_bounded.id,
            &[SirValue::Int(BigInt::from(x))],
            10_000,
        )
        .expect("eval check_bounded")
        .0
    };
    let eval_c = |a: i64, b: i64| {
        evaluate_function(
            &sir,
            fn_chain.id,
            &[
                SirValue::Int(BigInt::from(a)),
                SirValue::Int(BigInt::from(b)),
            ],
            10_000,
        )
        .expect("eval chain_add")
        .0
    };
    let eval_s = |xs: &[i64]| {
        let list = SirValue::List(xs.iter().map(|&n| SirValue::Int(BigInt::from(n))).collect());
        evaluate_function(&sir, fn_sum.id, &[list], 20_000)
            .expect("eval sum_valid")
            .0
    };

    let sir_ok_42 = eval_b(42);
    let sir_err_neg = eval_b(-3);
    let sir_err_big = eval_b(150);
    assert!(
        matches!(&sir_ok_42, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Ok" && **p == SirValue::Int(BigInt::from(42)))
    );
    assert!(matches!(&sir_err_neg, SirValue::Enum { variant_name, .. } if variant_name == "Err"));
    assert!(matches!(&sir_err_big, SirValue::Enum { variant_name, .. } if variant_name == "Err"));

    let sir_chain_ok = eval_c(10, 20);
    let sir_chain_err1 = eval_c(-1, 20);
    let sir_chain_err2 = eval_c(10, 200);
    assert!(
        matches!(&sir_chain_ok, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Ok" && **p == SirValue::Int(BigInt::from(30)))
    );
    assert!(
        matches!(&sir_chain_err1, SirValue::Enum { variant_name, .. } if variant_name == "Err")
    );
    assert!(
        matches!(&sir_chain_err2, SirValue::Enum { variant_name, .. } if variant_name == "Err")
    );

    let sir_sum_empty = eval_s(&[]);
    let sir_sum_ok = eval_s(&[1, 2, 3]);
    let sir_sum_err = eval_s(&[5, -9, 1000]);
    assert!(
        matches!(&sir_sum_empty, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Ok" && **p == SirValue::Int(BigInt::from(0)))
    );
    assert!(
        matches!(&sir_sum_ok, SirValue::Enum { variant_name, payload: Some(p), .. } if variant_name == "Ok" && **p == SirValue::Int(BigInt::from(6)))
    );
    assert!(matches!(&sir_sum_err, SirValue::Enum { variant_name, .. } if variant_name == "Err"));

    // Leg 2: VCL `.vpf` universal law + closed decision proofs verified by `vouch-kernel`
    let vpf_src = r#"
proof_module result_flow_proofs for check_bounded {
    theorem bounded_neg_fails for check_bounded::bounded_neg_fails(x: Int):
        (x < 0) ==> (check_bounded(x) == Result__Int__MathErr::Err(MathErr::Negative(x)))
    by {
        intro h_neg;
        unfold check_bounded(x);
        unfold check_nonneg(x);
        case_split (x < 0) as (h_lt, h_ge) {
            true => {
                rewrite h_lt;
                reduce;
                refl;
            }
            false => {
                rewrite h_ge in h_neg;
                contradiction h_neg;
            }
        }
    }

    theorem dec_ok for check_bounded::DEC_BOUNDED_OK():
        check_bounded(42) == Result__Int__MathErr::Ok(42)
    by {
        eval_eq;
    }

    theorem dec_err for check_bounded::DEC_BOUNDED_ERR():
        check_bounded(-3) == Result__Int__MathErr::Err(MathErr::Negative(-3))
    by {
        eval_eq;
    }
}
"#;
    let vpf_path = tmp.write("result_flow.vpf", vpf_src);
    let cert_path = tmp.path_str("result_flow.certs.json");
    let (code_prove, j_prove) = run_json(&[
        "prove",
        &vch_path,
        "--proof",
        &vpf_path,
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(code_prove, 0, "vouch prove failed: {j_prove}");
    let (code_audit, j_audit) = run_json(&[
        "audit",
        "--no-cache",
        &vch_path,
        "--proof",
        &vpf_path,
        "--cert",
        &cert_path,
    ]);
    assert_eq!(code_audit, 0, "vouch audit failed: {j_audit}");

    // Leg 3: Rust codegen (`vouch codegen --target rust --rust-mode crate` + `rustc --edition 2024 -D warnings`)
    let rust_mod_path = tmp.path_str("result_flow_gen.rs");
    let (code_rs, j_rs) = run_json(&[
        "codegen",
        &vch_path,
        "--target",
        "rust",
        "--rust-mode",
        "crate",
        "-o",
        &rust_mod_path,
    ]);
    assert_eq!(code_rs, 0, "codegen --target rust failed: {j_rs}");
    let gen_rs = fs::read_to_string(&rust_mod_path).unwrap();
    let harness_rs = r#"
use vouch_gen::*;
use vouch_rt::Int;

fn main() {
    assert_eq!(check_bounded(&Int::from(42)), Result__Int__MathErr::Ok(Int::from(42)));
    assert_eq!(check_bounded(&Int::from(-3)), Result__Int__MathErr::Err(MathErr::Negative(Int::from(-3))));
    assert_eq!(check_bounded(&Int::from(150)), Result__Int__MathErr::Err(MathErr::TooLarge(Int::from(150))));

    assert_eq!(chain_add(&Int::from(10), &Int::from(20)), Result__Int__MathErr::Ok(Int::from(30)));
    assert_eq!(chain_add(&Int::from(-1), &Int::from(20)), Result__Int__MathErr::Err(MathErr::Negative(Int::from(-1))));
    assert_eq!(chain_add(&Int::from(10), &Int::from(200)), Result__Int__MathErr::Err(MathErr::TooLarge(Int::from(200))));

    assert_eq!(sum_valid(&vec![]), Result__Int__MathErr::Ok(Int::from(0)));
    assert_eq!(sum_valid(&vec![Int::from(1), Int::from(2), Int::from(3)]), Result__Int__MathErr::Ok(Int::from(6)));
    assert_eq!(sum_valid(&vec![Int::from(5), Int::from(-9), Int::from(1000)]), Result__Int__MathErr::Err(MathErr::Negative(Int::from(-9))));
    println!("RUST_M21_OK");
}
"#;
    let rust_out = compile_and_run_rust_harness(&gen_rs, harness_rs)
        .expect("compile_and_run_rust_harness must succeed for Result + ? generated code");
    assert!(
        rust_out.stdout.contains("RUST_M21_OK"),
        "unexpected rust harness output: {}",
        rust_out.stdout
    );

    // Leg 4: Strict C11 codegen (`vouch codegen --target c`)
    let c_hdr_path = tmp.path_str("m21_res.h");
    let (code_c, j_c) = run_json(&[
        "codegen",
        &vch_path,
        "--target",
        "c",
        "--prefix",
        "m21_res",
        "-o",
        &c_hdr_path,
    ]);
    assert_eq!(code_c, 0, "codegen --target c failed: {j_c}");
    assert_eq!(j_c["non_abi_items"], serde_json::json!([]));

    let c_driver = r#"
#include "m21_res.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    m21_res_Result_Int_MathErr_t r1 = m21_res_check_bounded(42);
    assert(r1.tag == M21_RES_RESULT_INT_MATHERR_OK);
    assert(r1.data.Ok == 42);

    m21_res_Result_Int_MathErr_t r2 = m21_res_check_bounded(-3);
    assert(r2.tag == M21_RES_RESULT_INT_MATHERR_ERR);
    assert(r2.data.Err.tag == M21_RES_MATHERR_NEGATIVE);
    assert(r2.data.Err.data.Negative == -3);

    m21_res_Result_Int_MathErr_t r3 = m21_res_check_bounded(150);
    assert(r3.tag == M21_RES_RESULT_INT_MATHERR_ERR);
    assert(r3.data.Err.tag == M21_RES_MATHERR_TOOLARGE);
    assert(r3.data.Err.data.TooLarge == 150);

    m21_res_Result_Int_MathErr_t c1 = m21_res_chain_add(10, 20);
    assert(c1.tag == M21_RES_RESULT_INT_MATHERR_OK);
    assert(c1.data.Ok == 30);

    m21_res_Result_Int_MathErr_t c2 = m21_res_chain_add(-1, 20);
    assert(c2.tag == M21_RES_RESULT_INT_MATHERR_ERR);
    assert(c2.data.Err.tag == M21_RES_MATHERR_NEGATIVE);
    assert(c2.data.Err.data.Negative == -1);

    m21_res_Result_Int_MathErr_t c3 = m21_res_chain_add(10, 200);
    assert(c3.tag == M21_RES_RESULT_INT_MATHERR_ERR);
    assert(c3.data.Err.tag == M21_RES_MATHERR_TOOLARGE);
    assert(c3.data.Err.data.TooLarge == 200);

    m21_res_slice_int_t empty_xs = { .data = NULL, .len = 0u };
    m21_res_Result_Int_MathErr_t s0 = m21_res_sum_valid(&empty_xs);
    assert(s0.tag == M21_RES_RESULT_INT_MATHERR_OK);
    assert(s0.data.Ok == 0);

    int64_t ok_arr[3] = { 1, 2, 3 };
    m21_res_slice_int_t ok_xs = { .data = ok_arr, .len = 3u };
    m21_res_Result_Int_MathErr_t s1 = m21_res_sum_valid(&ok_xs);
    assert(s1.tag == M21_RES_RESULT_INT_MATHERR_OK);
    assert(s1.data.Ok == 6);

    int64_t err_arr[3] = { 5, -9, 1000 };
    m21_res_slice_int_t err_xs = { .data = err_arr, .len = 3u };
    m21_res_Result_Int_MathErr_t s2 = m21_res_sum_valid(&err_xs);
    assert(s2.tag == M21_RES_RESULT_INT_MATHERR_ERR);
    assert(s2.data.Err.tag == M21_RES_MATHERR_NEGATIVE);
    assert(s2.data.Err.data.Negative == -9);

    printf("C11_M21_OK\n");
    return 0;
}
"#;
    let c_out = compile_and_run_strict_c11(&tmp, "m21_driver.c", c_driver);
    assert!(
        c_out.contains("C11_M21_OK"),
        "unexpected C11 output: {c_out}"
    );
}

// =============================================================================
// Suite 5: All 8 `?` fail-closed negative cases
// =============================================================================

#[test]
fn suite5_try_operator_eight_negative_cases() {
    // 1. `?` inside non-`Result` fn -> E0203
    assert_single_front_error(
        r#"
        total fn ok_or_err(x: Int) -> Result<Int, Bool> { Result::Ok(x) }
        total fn caller(x: Int) -> Int { ok_or_err(x)? }
        "#,
        "E0203",
        "Result",
    );

    // 2. Error type mismatch `E1 != E2` -> E0203
    assert_single_front_error(
        r#"
        enum ErrA { A }
        enum ErrB { B }
        total fn make_a(x: Int) -> Result<Int, ErrA> { Ok(x) }
        total fn caller(x: Int) -> Result<Int, ErrB> {
            let v: Int = make_a(x)?;
            Ok(v)
        }
        "#,
        "E0203",
        "error type",
    );

    // 3. `?` on non-`Result` operand (`Int` and `Option<Int>`) -> E0203
    assert_single_front_error(
        "total fn caller(x: Int) -> Result<Int, Bool> { let v: Int = x?; Ok(v) }",
        "E0203",
        "operand",
    );
    assert_single_front_error(
        "total fn caller(x: Option<Int>) -> Result<Int, Bool> { let v: Int = x?; Ok(v) }",
        "E0203",
        "operand",
    );

    // 4. `?` inside `match` guard -> E0103
    assert_single_front_error(
        r#"
        total fn check_flag(x: Int) -> Result<Bool, Int> { Ok(x > 0) }
        total fn caller(x: Int) -> Result<Int, Int> {
            match x {
                n if check_flag(n)? => Ok(n),
                _ => Ok(0),
            }
        }
        "#,
        "E0103",
        "guard",
    );

    // 5. `?` inside `via` guard -> E0103
    assert_single_front_error(
        r#"
        contract C(x: Int) -> Int
            ensures |r| r == x
        total fn check_flag(x: Int) -> Result<Bool, Int> { Ok(x > 0) }
        total fn helper(x: Int) -> Result<Int, Int> { Ok(x) }
        total fn cand(x: Int) -> Result<Int, Int> implements C(x) via |r| {
            _ if check_flag(x)? => 0,
            Result::Ok(v) => v,
            Result::Err(_) => 0,
        } {
            helper(x)
        }
        "#,
        "E0103",
        "guard",
    );

    // 6. `?` inside closure -> E0103
    assert_single_front_error(
        r#"
        total fn step(x: Int) -> Result<Int, Int> { Ok(x + 1) }
        total fn caller(xs: List<Int>) -> Result<List<Int>, Int> {
            Ok(xs.map(|x| step(x)?))
        }
        "#,
        "E0103",
        "closure",
    );

    // 7. `?` inside quantifier -> E0103
    assert_single_front_error(
        r#"
        total fn step(x: Int) -> Result<Bool, Int> { Ok(x > 0) }
        total fn caller(xs: List<Int>) -> Result<Bool, Int> {
            Ok(forall x in xs: step(x)?)
        }
        "#,
        "E0103",
        "closure or quantifier",
    );

    // 8. `?` inside `requires`, `ensures`, and `law` -> E0103
    assert_single_front_error(
        r#"
        total fn step(x: Int) -> Result<Bool, Int> { Ok(x > 0) }
        total fn caller(x: Int) -> Result<Int, Int>
            requires step(x)?
        { Ok(x) }
        "#,
        "E0103",
        "`?` is only allowed",
    );
    assert_single_front_error(
        r#"
        total fn step(x: Int) -> Result<Bool, Int> { Ok(x > 0) }
        contract C(x: Int) -> Int
            ensures |_r| step(x)?
        "#,
        "E0103",
        "`?` is only allowed",
    );
    assert_single_front_error(
        r#"
        total fn step(x: Int) -> Result<Int, Int> { Ok(x) }
        contract C(x: Int) -> Result<Int, Int>
        law l_try(x: Int) for C {
            C(x) == Result::Ok(step(x)?)
        }
        "#,
        "E0103",
        "`?` is only allowed",
    );
}

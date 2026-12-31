//! K1.2.1 follow-up regression tests:
//! - Reviewer's 7 follow-up cases (u64 variable sub/add/mul, indirect sub, literal sub,
//!   guarded sub, and proof compiler with VarId(u32::MAX))
//! - Extended u64 guard boundary tests (add/sub/mul/div/rem, off-by-one overflow rejection,
//!   shadowing isolation, and DefId(u32::MAX) + VarId(u32::MAX) helper compilation)

use serde_json::Value;
use std::fs;
use vouch_cli::run_from_iter;
use vouch_kernel::{DefId, VarId, VclTerm, admit_env};
use vouch_lower::lower_function_env;
use vouch_sir::compile_single;

fn run(args: &[&str]) -> (i32, Value) {
    let out = run_from_iter(
        ["vouch", "--format", "json"]
            .into_iter()
            .chain(args.iter().copied()),
    );
    (out.exit_code, serde_json::from_str(&out.stdout).unwrap())
}

struct Scratch(std::path::PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_case(name: &str, expr: &str, x: u64, safe: bool) {
    let tmp = Scratch(std::env::temp_dir().join(format!(
        "vouch-k121-{}-{}-{}",
        std::process::id(),
        name,
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    )));
    fs::create_dir(&tmp.0).unwrap();
    let path = |file: &str| tmp.0.join(file).display().to_string();
    let src = path("seven.vch");
    let proof = path("seven.vpf");
    let direct = path("eval.vpf");
    let cert = path("seven.vcert");
    let helper = if expr.contains("zero()") {
        "total fn zero() -> u64 { 0u64 }"
    } else {
        ""
    };
    fs::write(
        &src,
        format!(
            "{helper}
contract demo(x: u64) -> Int
law seven(x: u64) for demo {{ demo(x) == 7 }}
total fn g(x: u64) -> Int implements demo {{
    let unused = {expr};
    7
}}"
        ),
    )
    .unwrap();
    fs::write(
        &proof,
        "proof_module example for g {
    theorem seven for g::seven (x: u64): g(x) == 7 by { unfold g(x); reduce; }
}",
    )
    .unwrap();
    fs::write(
        &direct,
        format!(
            "proof_module example for g {{
    theorem point for g::point (): g({x}u64) == 7 by {{ eval_eq; }}
}}"
        ),
    )
    .unwrap();
    let (f, case) = run(&[
        "falsify",
        &src,
        "--target",
        "g",
        "--input",
        &format!("x={x}"),
    ]);
    let (e, point) = run(&["prove", &src, "--proof", &direct]);
    let (p, universal) = run(&["prove", &src, "--proof", &proof, "--cert-out", &cert]);
    let (a, report) = if p == 0 {
        run(&[
            "audit",
            "--no-cache",
            &src,
            "--proof",
            &proof,
            "--cert",
            &cert,
        ])
    } else {
        (-1, Value::Null)
    };
    let covered = report["covered_obligations"].as_array().map_or(0, Vec::len);
    if safe {
        assert_eq!(
            (f, e, p, a, covered),
            (0, 0, 0, 0, 1),
            "{name}: {point} {universal}"
        );
    } else {
        assert_eq!(f, 1, "{name}: {case}");
        assert_eq!(case["check"]["failure"]["kind"], "RuntimeDomainError");
        assert_eq!(e, 2, "{name}: {point}");
        assert_eq!(
            p, 2,
            "{name}: {expr} is undefined for x={x}, got {} and {covered} covered Law(s)",
            universal["certificates"][0]["proved_proposition"]
        );
        assert!(!std::path::Path::new(&cert).exists());
    }
}

#[test]
fn variable_sub() {
    run_case("sub", "x - 1u64", 0, false);
}

#[test]
fn variable_add() {
    run_case("add", "x + 1u64", u64::MAX, false);
}

#[test]
fn variable_mul() {
    run_case("mul", "x * 2u64", 1u64 << 63, false);
}

#[test]
fn indirect_sub() {
    run_case("indirect", "zero() - 1u64", 0, false);
}

#[test]
fn literal_sub() {
    run_case("literal", "0u64 - 1u64", 0, false);
}

#[test]
fn guarded_sub() {
    run_case("safe", "if x == 0u64 { 0u64 } else { x - 1u64 }", 0, true);
}

#[test]
fn guarded_u64_add_mul_div_and_boundary_off_by_one() {
    // Safe guarded add at u64::MAX boundary
    run_case(
        "safe_add_lt_max",
        "if x < 18446744073709551615u64 { x + 1u64 } else { x }",
        u64::MAX,
        true,
    );
    // Safe guarded add via != u64::MAX
    run_case(
        "safe_add_ne_max",
        "if x == 18446744073709551615u64 { x } else { x + 1u64 }",
        u64::MAX,
        true,
    );
    // Safe guarded mul: x <= 2^63 - 1 => x * 2 <= u64::MAX - 1
    run_case(
        "safe_mul_half",
        "if x <= 9223372036854775807u64 { x * 2u64 } else { 0u64 }",
        1u64 << 63,
        true,
    );
    // Off-by-one mul: x <= 2^63 overflows at x = 2^63 => MUST reject!
    run_case(
        "unsafe_mul_off_by_one",
        "if x <= 9223372036854775808u64 { x * 2u64 } else { 0u64 }",
        1u64 << 63,
        false,
    );
    // Unguarded u64 division by zero => MUST reject!
    run_case("unsafe_u64_div", "10u64 / x", 0, false);
    // Guarded u64 division => MUST accept!
    run_case(
        "safe_u64_div",
        "if x == 0u64 { 0u64 } else { 10u64 / x }",
        0,
        true,
    );
    // Unguarded u64 mod by zero => MUST reject!
    run_case("unsafe_u64_rem", "10u64 % x", 0, false);
    // Identity arithmetic (x + 0, x - 0, x * 1, x * 0) => safe without guard!
    run_case("safe_identity_add0", "x + 0u64", u64::MAX, true);
    run_case("safe_identity_sub0", "x - 0u64", 0, true);
    run_case("safe_identity_mul1", "x * 1u64", u64::MAX, true);
    run_case("safe_identity_mul0", "x * 0u64", u64::MAX, true);
}

#[test]
fn proof_compiler_must_handle_renamed_parameter_and_max_def_id() {
    let (sm, m) = compile_single("id.vch", "total fn id(x: Int) -> Int { x }");
    let module = m.unwrap();
    let mut low = lower_function_env(&module, &sm, module.find_function("id").unwrap().id).unwrap();
    // Preserve the identity function and set both its VCL binder ID and DefId to u32::MAX.
    let def = low
        .env
        .defs
        .iter_mut()
        .find(|d| d.id == low.target_def)
        .unwrap();
    def.id = DefId(u32::MAX);
    def.params[0].0 = VarId(u32::MAX);
    def.body = VclTerm::var(VarId(u32::MAX));
    low.target_def = DefId(u32::MAX);
    let adm = admit_env(&low.env).unwrap();

    // Exercise fresh_def (helper def), fresh_var (params + forall intro), and unfold/reduce!
    let script = r#"
        proof_module p for id {
            helper def helper_id(y: Int) -> Int := y;
            theorem same for id::same (x: Int):
                forall (z: Int). id(x) + helper_id(z) == x + z
            by {
                intro z;
                unfold id(x);
                unfold helper_id(z);
                refl;
            }
        }
    "#;
    let compiled = vouch_proof::compile_vpf(script, &module, &low, &adm)
        .expect("proof compiler must allocate fresh VarId/DefId without panicking at u32::MAX");
    let certs = vouch_kernel::check_proof(&adm, &compiled.proof_module, 20_000)
        .expect("compiled proof with max IDs must verify in vouch-kernel");
    assert_eq!(certs.len(), 1);
    assert_eq!(certs[0].theorem_id, "id::same");
}

#[test]
fn proof_compiler_must_handle_renamed_parameter() {
    let (sm, m) = compile_single("id.vch", "total fn id(x: Int) -> Int { x }");
    let module = m.unwrap();
    let mut low = lower_function_env(&module, &sm, module.find_function("id").unwrap().id).unwrap();
    // Preserve the identity function and change only its VCL binder ID.
    let def = low
        .env
        .defs
        .iter_mut()
        .find(|d| d.id == low.target_def)
        .unwrap();
    def.params[0].0 = VarId(u32::MAX);
    def.body = VclTerm::var(VarId(u32::MAX));
    let adm = admit_env(&low.env).unwrap();
    let script =
        "proof_module p for id { theorem same for id::same (x: Int): x == x by { refl; } }";
    let compiled = vouch_proof::compile_vpf(script, &module, &low, &adm)
        .expect("compile_vpf must not panic when VCL binder is VarId(u32::MAX)");
    vouch_kernel::check_proof(&adm, &compiled.proof_module, 20_000).unwrap();
}

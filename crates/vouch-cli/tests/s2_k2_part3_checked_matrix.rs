#![forbid(unsafe_code)]
//! End-to-end acceptance matrix for S2.3 / K2.2 (T84–T95):
//! Cross-function value-level Witness `Checked<T, P>`, `vcl-k3-v0` two-stage admission,
//! `vouch codegen` fail-closed gate, Rust private-field encapsulation, and complete 4-law
//! universal proof of `examples/settlement/v1.vch` (`all_laws.vpf`).
//! See `docs/s2-k2-part3-implementation-plan.md`.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_rust::{RustCompileError, compile_and_run_rust_harness};
use vouch_explore::{SirValue, evaluate_function};
use vouch_kernel::{
    DefId, KernelError, ProofModule, ProofStep, TheoremDecl, VCL_VERSION, VclDef, VclEnv, VclProp,
    VclTerm, VclType, VclValue, admit_env, check_proof,
};
use vouch_lower::lower_function_env_with_obligations;
use vouch_sir::compile_single;
use vouch_smt::check_balanced_parens;
use vouch_vir::VIR_VERSION;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_s2_k2_p3_{tag}_{}_{}",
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

    fn write(&self, name: &str, content: &str) -> String {
        let p = self.0.join(name);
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

#[test]
fn t84_checked_invalid_definitions_rejected_e0217() {
    let tmp = Scratch::new("t84");
    let cases: &[(&str, &str)] = &[
        (
            "non_total_plain_predicate",
            r#"
            fn p(x: Int) -> bool { x >= 0 }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "non_total_pure_predicate",
            r#"
            pure fn p(x: Int) -> bool { x >= 0 }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_with_direct_requires",
            r#"
            pub total fn p(x: Int) -> bool
                requires x > 0
            {
                x >= 1
            }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_with_inherited_contract_requires",
            r#"
            contract c(x: Int) -> bool
                requires x >= 0
            pub total fn p(x: Int) -> bool implements c { true }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_with_inout_param",
            r#"
            pub total fn p(inout x: Int) -> bool { x >= 0 }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Int) -> Int { x }
            "#,
        ),
        (
            "predicate_zero_params",
            r#"
            pub total fn p() -> bool { true }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_two_params",
            r#"
            pub total fn p(x: Int, y: Int) -> bool { x <= y }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_param_type_mismatch",
            r#"
            pub total fn p(x: bool) -> bool { x }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_return_type_mismatch",
            r#"
            pub total fn p(x: Int) -> Int { x }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "predicate_with_verify_policy",
            r#"
            contract c(x: Int) -> bool
            pub total fn w(x: Int, r: bool) -> bool { r == (x >= 0) }
            pub total fn fb(x: Int) -> bool implements c { x >= 0 }
            @verify(witness = w, fallback = fb)
            pub total fn p(x: Int) -> bool implements c { x >= 0 }
            pub type Bad = Checked<Int, p>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
        (
            "cyclic_checked_predicate_in_body",
            r#"
            pub total fn cyc(x: Int) -> bool {
                match Checked::<Int, cyc>::check(x) {
                    Some(_) => true,
                    None => false,
                }
            }
            pub total fn f(x: Int) -> bool { cyc(x) }
            "#,
        ),
        (
            "cyclic_checked_predicate_via_struct",
            r#"
            pub struct Boxed { item: Option<Checked<Boxed, cyc_box>> }
            pub total fn cyc_box(x: Boxed) -> bool { true }
            pub total fn f(x: Boxed) -> bool { cyc_box(x) }
            "#,
        ),
        (
            "direct_push_on_checked_list",
            r#"
            pub total fn is_nonempty(xs: List<Int>) -> bool { xs.len() > 0 }
            pub type NonEmpty = Checked<List<Int>, is_nonempty>
            pub total fn f(xs: NonEmpty) -> Int {
                let mut y = xs;
                y.push(1);
                y.value().len()
            }
            "#,
        ),
        (
            "direct_set_on_checked_map",
            r#"
            pub total fn ok_map(m: Map<u64, Int>) -> bool { m.len() >= 0 }
            pub type OkMap = Checked<Map<u64, Int>, ok_map>
            pub total fn f(m: OkMap) -> Int {
                let mut y = m;
                y.set(1u64, 42);
                0
            }
            "#,
        ),
        (
            "contract_used_as_checked_predicate",
            r#"
            contract abstract_pred(x: Int) -> bool
            pub type Bad = Checked<Int, abstract_pred>
            pub total fn f(x: Bad) -> Int { x.value() }
            "#,
        ),
    ];

    for (name, src) in cases {
        let p = tmp.write(&format!("{name}.vch"), src);
        let (code, j) = run_json(&["check", &p, "--target", "f"]);
        assert_eq!(code, 2, "{name}: expected exit 2, got {j}");
        let diags = j["diagnostics"].as_array().expect("diagnostics array");
        let e0217 = diags
            .iter()
            .find(|d| d["code"] == "E0217")
            .unwrap_or_else(|| panic!("{name}: expected E0217 diagnostic, got {j}"));
        assert!(
            e0217["location"]["line"].as_u64().unwrap_or(0) >= 1
                && e0217["location"]["column"].as_u64().unwrap_or(0) >= 1,
            "{name}: expected non-empty source Span on E0217, got {e0217}"
        );
    }
}

#[test]
fn t85_runtime_checked_check_and_downstream_path_facts() {
    let tmp = Scratch::new("t85");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");

    // 1. `head_if_sorted` passes `check --kernel` with all 3 closed DEC dual-verifications.
    let (c_head, j_head) = run_json(&[
        "check",
        checked_v1.to_str().unwrap(),
        "--target",
        "head_if_sorted",
        "--kernel",
    ]);
    assert_eq!(c_head, 0, "head_if_sorted check --kernel failed: {j_head}");
    assert_eq!(
        j_head["decision_verifications"].as_array().unwrap().len(),
        3
    );
    assert_eq!(j_head["kernel_certificates"].as_array().unwrap().len(), 3);

    // 2. `safe_div(a, nz)` passes `admit_env` and `check --kernel` with explicit TOML `Checked` inputs
    //    because `PathFacts` unfolds `is_nonzero(nz.value())` -> `nz.value() != 0` directly!
    let valid_dom = tmp.write(
        "safe_div_ok.toml",
        r#"
        [[inputs]]
        a = 100
        nz = 5

        [[inputs]]
        a = -21
        nz = -7
        "#,
    );
    let (c_div, j_div) = run_json(&[
        "check",
        checked_v1.to_str().unwrap(),
        "--target",
        "safe_div",
        "--domain",
        &valid_dom,
        "--kernel",
    ]);
    assert_eq!(c_div, 0, "safe_div check --kernel failed: {j_div}");
    assert!(
        !j_div["kernel_certificates"].as_array().unwrap().is_empty(),
        "expected closed point kernel certificate for safe_div: {j_div}"
    );

    // Passing `nz = 0` in TOML domain MUST be rejected up-front (`E0002`) rather than forging `NonZeroInt(0)`.
    let invalid_dom = tmp.write(
        "safe_div_zero.toml",
        r#"
        [[inputs]]
        a = 10
        nz = 0
        "#,
    );
    let (c_bad_dom, j_bad_dom) = run_json(&[
        "check",
        checked_v1.to_str().unwrap(),
        "--target",
        "safe_div",
        "--domain",
        &invalid_dom,
        "--kernel",
    ]);
    assert_eq!(
        c_bad_dom, 2,
        "nz=0 must fail TOML predicate validation: {j_bad_dom}"
    );
    assert_eq!(j_bad_dom["diagnostics"][0]["code"], "E0002");

    // 3. Turbofish, alias, and target-inferred `Checked::check` compile to Rust and agree with SIR!
    let check_only_src = r#"
        pub type SortedInts = Checked<List<Int>, is_sorted>
        pub type NonZeroInt = Checked<Int, is_nonzero>

        pub total fn is_nonzero(x: Int) -> bool { x != 0 }
        pub total fn is_sorted(xs: List<Int>) -> bool {
            let mut prev_opt: Option<Int> = None;
            for x in xs {
                match prev_opt {
                    None => { prev_opt = Some(x); }
                    Some(prev) => {
                        if prev <= x { prev_opt = Some(x); } else { return false; }
                    }
                }
            }
            true
        }

        pub total fn check_alias(xs: List<Int>) -> Option<SortedInts> {
            SortedInts::check(xs)
        }
        pub total fn check_turbofish(xs: List<Int>) -> Option<SortedInts> {
            Checked::<List<Int>, is_sorted>::check(xs)
        }
        pub total fn check_inferred(x: Int) -> Option<NonZeroInt> {
            Checked::check(x)
        }
        pub total fn safe_div(a: Int, nz: NonZeroInt) -> Int {
            a / nz.value()
        }
    "#;
    let check_only_path = tmp.write("check_forms.vch", check_only_src);
    let (c_cg, j_cg) = run_json(&["codegen", &check_only_path, "--target", "rust"]);
    assert_eq!(
        c_cg, 0,
        "check-only codegen must succeed without --proof: {j_cg}"
    );
    assert_eq!(j_cg["vir_version"], VIR_VERSION);
    let rust_src = j_cg["source"].as_str().unwrap();

    let (_, sir_res) = compile_single("check_forms.vch", check_only_src);
    let sir_mod = sir_res.unwrap();
    let fn_alias = sir_mod.find_function("check_alias").unwrap().id;
    let fn_inferred = sir_mod.find_function("check_inferred").unwrap().id;
    assert_eq!(
        evaluate_function(
            &sir_mod,
            fn_alias,
            &[SirValue::List(vec![
                SirValue::Int(BigInt::from(3)),
                SirValue::Int(BigInt::from(1)),
            ])],
            5_000,
        )
        .unwrap()
        .0,
        SirValue::Option(None)
    );
    assert_eq!(
        evaluate_function(
            &sir_mod,
            fn_inferred,
            &[SirValue::Int(BigInt::from(0))],
            5_000
        )
        .unwrap()
        .0,
        SirValue::Option(None)
    );

    let harness = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert!(check_alias(&vec![int(1), int(2), int(3)]).is_some());
    assert!(check_alias(&vec![int(3), int(1)]).is_none());
    assert_eq!(
        check_alias(&vec![int(2), int(5)]),
        check_turbofish(&vec![int(2), int(5)])
    );
    assert!(check_inferred(&int(0)).is_none());
    let nz = check_inferred(&int(7)).expect("7 != 0");
    assert_eq!(safe_div(&int(84), &nz), int(12));
    println!("T85_OK");
}
"#;
    let out = compile_and_run_rust_harness(rust_src, harness)
        .unwrap_or_else(|e| panic!("T85 harness failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T85_OK"));
}

#[test]
fn t86_path_facts_auto_discharges_checked_from_proved() {
    let tmp = Scratch::new("t86");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");

    // 1. `nonzero_reciprocal_bound` in `examples/checked/v1.vch` is auto-discharged by PathFacts:
    //    0 external `CheckedConstruct` obligations and `"admitted": true` in `audit --no-cache`!
    let (c_aud, j_aud) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "nonzero_reciprocal_bound",
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(c_aud, 0, "{j_aud}");
    assert_eq!(j_aud["admitted"], true);
    assert!(
        j_aud["source_obligations"].as_array().unwrap().is_empty(),
        "PathFacts-discharged from_proved must emit 0 external CheckedConstruct obligations: {j_aud}"
    );
    assert!(
        j_aud["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty()
    );

    // 2. Standalone module with PathFacts-guarded `from_proved` passes `admit_env`, `check --kernel`, and `codegen`!
    let guarded_src = r#"
        pub total fn is_nonzero(x: Int) -> bool { x != 0 }
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub type NonZeroInt = Checked<Int, is_nonzero>
        pub type NonNegInt = Checked<Int, is_nonneg>

        pub total fn nonzero_reciprocal_bound(x: Int) -> Option<NonZeroInt> {
            if x == 0 {
                None
            } else {
                Some(Checked::<Int, is_nonzero>::from_proved(x))
            }
        }

        pub total fn from_precond(x: Int) -> NonNegInt
            requires is_nonneg(x)
        {
            NonNegInt::from_proved(x)
        }
    "#;
    let guarded_path = tmp.write("guarded.vch", guarded_src);
    let (c_chk, j_chk) = run_json(&[
        "check",
        &guarded_path,
        "--target",
        "nonzero_reciprocal_bound",
        "--input",
        "x=-2..=2",
        "--kernel",
    ]);
    assert_eq!(c_chk, 0, "PathFacts-guarded check --kernel failed: {j_chk}");

    let guarded_rs = tmp.path("guarded.rs");
    let (c_cg, j_cg) = run_json(&[
        "codegen",
        &guarded_path,
        "--target",
        "rust",
        "-o",
        &guarded_rs,
    ]);
    assert_eq!(
        c_cg, 0,
        "PathFacts-guarded codegen must pass without --proof: {j_cg}"
    );
    assert!(PathBuf::from(&guarded_rs).exists());

    // 3. Removing the `if x == 0` guard MUST be rejected by `admit_env` (`UnresolvedCheckedConstruct`),
    //    `check --kernel` (exit 2), and `codegen` (exit 2, no `.rs` written)!
    let unguarded_src = r#"
        pub total fn is_nonzero(x: Int) -> bool { x != 0 }
        pub type NonZeroInt = Checked<Int, is_nonzero>

        pub total fn unguarded_nonzero(x: Int) -> Option<NonZeroInt> {
            Some(Checked::<Int, is_nonzero>::from_proved(x))
        }
    "#;
    let (sm_u, res_u) = compile_single("unguarded.vch", unguarded_src);
    let mod_u = res_u.unwrap();
    let fn_u = mod_u.find_function("unguarded_nonzero").unwrap();
    let low_u = lower_function_env_with_obligations(&mod_u, &sm_u, fn_u.id).unwrap();
    assert!(
        matches!(
            admit_env(&low_u.lowered.env),
            Err(KernelError::UnresolvedCheckedConstruct { site_id: 0, .. })
        ),
        "unguarded from_proved must fail admit_env with UnresolvedCheckedConstruct"
    );

    let unguarded_path = tmp.write("unguarded.vch", unguarded_src);
    let (c_u_chk, _) = run_json(&[
        "check",
        &unguarded_path,
        "--target",
        "unguarded_nonzero",
        "--input",
        "x=1..=2",
        "--kernel",
    ]);
    assert_eq!(c_u_chk, 2, "unguarded from_proved must fail check --kernel");

    let (c_u_aud, j_u_aud) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "unguarded_nonzero",
        &unguarded_path,
    ]);
    assert_eq!(c_u_aud, 0, "{j_u_aud}");
    assert_eq!(j_u_aud["admitted"], false);
    assert_eq!(
        j_u_aud["unproved_universal_obligations"][0]["property_kind"],
        "CheckedConstruct"
    );

    let unguarded_rs = tmp.path("should_not_exist.rs");
    let (c_u_cg, j_u_cg) = run_json(&[
        "codegen",
        &unguarded_path,
        "--target",
        "rust",
        "-o",
        &unguarded_rs,
    ]);
    assert_eq!(
        c_u_cg, 2,
        "unguarded from_proved must fail codegen: {j_u_cg}"
    );
    assert_eq!(j_u_cg["diagnostics"][0]["code"], "E0301");
    assert!(!PathBuf::from(&unguarded_rs).exists());
}

#[test]
fn t87_vpf_discharges_checked_construct_and_checked_pred() {
    let tmp = Scratch::new("t87");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");
    let sorted_vpf = root.join("examples/checked/proofs/checked_sorted.vpf");
    let add_vpf = root.join("examples/checked/proofs/add_nonneg.vpf");
    let sorted_cert = tmp.path("checked_sorted.vcert");
    let add_cert = tmp.path("add_nonneg.vcert");

    // 1. Before proof: `audit --no-cache --show pair_sorted` shows `"admitted": false` and
    //    `checked:pair_sorted/checked_0@pair_sorted` pending.
    let (ca0, ja0) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "pair_sorted",
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(ca0, 0, "{ja0}");
    assert_eq!(ja0["admitted"], false);
    assert!(
        ja0["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| o["property_kind"] == "CheckedConstruct")
    );

    // 2. Prove `pair_sorted` via `checked_sorted.vpf`: discharges `CheckedConstruct` AND both `ContractEnsures`!
    let (cp1, jp1) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--cert-out",
        &sorted_cert,
    ]);
    assert_eq!(cp1, 0, "checked_sorted.vpf prove failed: {jp1}");
    assert_eq!(jp1["vcl_version"], VCL_VERSION);
    let certs1 = jp1["certificates"].as_array().unwrap();
    assert_eq!(certs1.len(), 3);
    assert_eq!(certs1[0]["vcl_version"], "vcl-k3-v0");
    assert_eq!(certs1[0]["property_kind"], "CheckedConstruct");
    assert_eq!(certs1[1]["property_kind"], "ContractEnsures");
    assert_eq!(certs1[2]["property_kind"], "ContractEnsures");
    assert!(
        certs1[1]["rules_used"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r == "CheckedPred")
    );
    assert!(
        certs1[2]["rules_used"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r == "StepReduce::CheckedValueFromProved")
    );

    // 3. No-cache audit replays `checked_sorted.vpf` and verifies certificate binding; 0 unproved obligations!
    let (ca1, ja1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "pair_sorted",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--cert",
        &sorted_cert,
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(ca1, 0, "pair_sorted audit failed: {ja1}");
    assert_eq!(ja1["admitted"], true);
    assert_eq!(ja1["verified_cert_file"], sorted_cert);
    assert_eq!(ja1["covered_obligations"].as_array().unwrap().len(), 3);
    assert!(
        ja1["covered_obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|o| {
                o["obligation_id"] == "checked:pair_sorted/checked_0@pair_sorted"
                    && o["status"] == "UniversalProved"
            })
    );
    assert!(
        ja1["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty()
    );

    // 4. Prove & audit `add_nonneg_impl` consumer contract via `checked_pred a; checked_pred b; lia;`.
    let (cp2, jp2) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--proof",
        add_vpf.to_str().unwrap(),
        "--cert-out",
        &add_cert,
    ]);
    assert_eq!(cp2, 0, "add_nonneg.vpf prove failed: {jp2}");
    let (ca2, ja2) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "add_nonneg_impl",
        "--proof",
        add_vpf.to_str().unwrap(),
        "--cert",
        &add_cert,
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(ca2, 0, "add_nonneg_impl audit failed: {ja2}");
    assert_eq!(ja2["admitted"], true);
    assert!(
        ja2["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty()
    );
}

#[test]
fn t88_alethe_discharges_checked_construct_and_rejects_assume_smuggling() {
    let tmp = Scratch::new("t88");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");
    let clamp_alethe = root.join("examples/checked/proofs/clamp_nonneg.alethe");
    let clamp_cert = tmp.path("clamp_nonneg.vcert");
    let clamp_smt2 = tmp.path("clamp_nonneg.smt2");

    // 1. Prove `clamp_nonneg::checked::checked_0` via Alethe 2.0 reconstruction + SMT2 export.
    let (cp, jp) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--emit-smt2",
        &clamp_smt2,
        "--cert-out",
        &clamp_cert,
    ]);
    assert_eq!(cp, 0, "clamp_nonneg Alethe prove failed: {jp}");
    assert_eq!(jp["certificates"][0]["vcl_version"], "vcl-k3-v0");
    assert_eq!(jp["certificates"][0]["property_kind"], "CheckedConstruct");
    assert_eq!(
        jp["certificates"][0]["proof_source"],
        "alethe-reconstructed"
    );
    let smt2_raw = fs::read_to_string(&clamp_smt2).unwrap();
    assert!(check_balanced_parens(&smt2_raw), "{smt2_raw}");
    let trusted_p: Vec<&str> = jp["trusted_dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        !trusted_p
            .iter()
            .any(|d| d.contains("alethe") || d.contains("cvc5")),
        "trusted_dependencies must exclude vouch-alethe and cvc5: {trusted_p:?}"
    );

    // 2. No-cache audit replays `clamp_nonneg.alethe` and upgrades `clamp_nonneg` to `UniversalProved`.
    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "clamp_nonneg",
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--cert",
        &clamp_cert,
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "clamp_nonneg Alethe audit failed: {ja}");
    assert_eq!(ja["admitted"], true);
    assert_eq!(ja["verified_cert_file"], clamp_cert);
    assert_eq!(
        ja["covered_obligations"][0]["obligation_id"],
        "checked:clamp_nonneg/checked_0@clamp_nonneg"
    );

    // 3. Valid consumer Alethe proof assuming `(is_nonneg (checked_value a))` reconstructs via `CheckedPred`.
    let consumer_alethe = tmp.write(
        "add_consumer.alethe",
        r#"
        unsat
        (
          (assume ha (is_nonneg (checked_value a)))
          (assume hb (is_nonneg (checked_value b)))
          (assume hneg (not (>= (add_nonneg_impl a b) 0)))
          (step t_da (cl (= (is_nonneg (checked_value a)) (>= (checked_value a) 0))) :rule def_unfold)
          (step t_db (cl (= (is_nonneg (checked_value b)) (>= (checked_value b) 0))) :rule def_unfold)
          (step t_ea (cl (not (is_nonneg (checked_value a))) (>= (checked_value a) 0)) :rule equiv1 :premises (t_da))
          (step t_eb (cl (not (is_nonneg (checked_value b))) (>= (checked_value b) 0)) :rule equiv1 :premises (t_db))
          (step t_ga (cl (>= (checked_value a) 0)) :rule resolution :premises (t_ea ha))
          (step t_gb (cl (>= (checked_value b) 0)) :rule resolution :premises (t_eb hb))
          (step t_f (cl (= (add_nonneg_impl a b) (+ (checked_value a) (checked_value b)))) :rule def_unfold)
          (step t_la (cl (not (= (add_nonneg_impl a b) (+ (checked_value a) (checked_value b)))) (not (>= (checked_value a) 0)) (not (>= (checked_value b) 0)) (>= (add_nonneg_impl a b) 0)) :rule la_generic :args (1 1 1 1))
          (step t_end (cl) :rule resolution :premises (t_la t_f t_ga t_gb hneg))
        )
        "#,
    );
    let (cc_ok, jc_ok) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--alethe",
        &consumer_alethe,
        "--target",
        "add_nonneg_impl",
        "--obligation",
        "ensures:add_nonneg_contract/ensures_0@add_nonneg_impl",
    ]);
    assert_eq!(cc_ok, 0, "valid consumer Alethe proof failed: {jc_ok}");
    assert!(
        jc_ok["certificates"][0]["rules_used"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r == "CheckedPred")
    );

    // 4. Anti-smuggling: smuggling `(assume h_bad (is_nonzero (checked_value a)))` on `a: NonNegInt`
    //    MUST be rejected with exit code `2` (`UntrustedAssume`)!
    let smuggled_alethe = tmp.write(
        "smuggled_pred.alethe",
        r#"
        unsat
        (
          (assume h_bad (is_nonzero (checked_value a)))
          (assume hneg (not (>= (add_nonneg_impl a b) 0)))
          (step t1 (cl) :rule resolution :premises (h_bad hneg))
        )
        "#,
    );
    let smuggled_cert = tmp.path("must_not_exist.vcert");
    let (cc_bad, jc_bad) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--alethe",
        &smuggled_alethe,
        "--target",
        "add_nonneg_impl",
        "--obligation",
        "ensures:add_nonneg_contract/ensures_0@add_nonneg_impl",
        "--cert-out",
        &smuggled_cert,
    ]);
    assert_eq!(
        cc_bad, 2,
        "smuggling foreign predicate on checked_value must exit 2: {jc_bad}"
    );
    assert!(!PathBuf::from(&smuggled_cert).exists());
}

#[test]
fn t89_no_circular_self_unfolding_and_forged_vcl_value_checked_rejected() {
    let tmp = Scratch::new("t89");

    // 1. Two-stage topological anti-circularity: `bad_self` cannot unfold or invoke itself
    //    (directly, via lemma, or via Alethe `def_unfold`) while proving its own `CheckedConstruct`!
    let bad_src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub type NonNegInt = Checked<Int, is_nonneg>

        pub total fn bad_self(x: Int) -> NonNegInt {
            NonNegInt::from_proved(x)
        }
    "#;
    let bad_vch = tmp.write("bad_self.vch", bad_src);

    let circ_direct_vpf = tmp.write(
        "circ_direct.vpf",
        r#"
        proof_module circ_direct for bad_self {
            theorem site_0 for bad_self::checked::checked_0(x: Int):
                is_nonneg(x)
            by {
                checked_pred bad_self(x) as hc;
                unfold bad_self(x) in hc;
                reduce_hyp hc;
                assume hc;
            }
        }
        "#,
    );
    let (c_d, j_d) = run_json(&["prove", &bad_vch, "--proof", &circ_direct_vpf]);
    assert_eq!(
        c_d, 2,
        "direct circular self-unfolding in .vpf must exit 2: {j_d}"
    );

    let circ_lemma_vpf = tmp.write(
        "circ_lemma.vpf",
        r#"
        proof_module circ_lemma for bad_self {
            lemma boot(x: Int):
                is_nonneg(x)
            by {
                checked_pred bad_self(x) as hc;
                unfold bad_self(x) in hc;
                reduce_hyp hc;
                assume hc;
            }
            theorem site_0 for bad_self::checked::checked_0(x: Int):
                is_nonneg(x)
            by {
                apply_lemma boot(x);
            }
        }
        "#,
    );
    let (c_l, j_l) = run_json(&["prove", &bad_vch, "--proof", &circ_lemma_vpf]);
    assert_eq!(
        c_l, 2,
        "lemma circular self-unfolding in .vpf must exit 2: {j_l}"
    );

    let circ_alethe = tmp.write(
        "circ.alethe",
        r#"
        unsat
        (
          (assume a0 (not (is_nonneg x)))
          (step t1 (cl (= (bad_self x) (bad_self x))) :rule def_unfold)
          (step t2 (cl) :rule resolution :premises (a0))
        )
        "#,
    );
    let (c_a, j_a) = run_json(&[
        "prove",
        &bad_vch,
        "--alethe",
        &circ_alethe,
        "--target",
        "bad_self",
    ]);
    assert_eq!(c_a, 2, "circular def_unfold in .alethe must exit 2: {j_a}");

    // 2. Forged `VclValue::Checked` violating `is_nonneg` MUST be rejected directly by `vouch-kernel`
    //    (`TypeRegistry::check_value` re-evaluates `pred(value) == true` via `eval_closed`).
    let is_nonneg_def = VclDef {
        id: DefId(0),
        name: "is_nonneg".to_string(),
        version: None,
        params: vec![(vouch_kernel::VarId(0), "x".to_string(), VclType::Int)],
        ret_ty: VclType::Bool,
        requires: None,
        body: VclTerm::Binary {
            op: vouch_kernel::VclBinOp::Ge,
            lhs: Box::new(VclTerm::var(vouch_kernel::VarId(0))),
            rhs: Box::new(VclTerm::int_lit(0)),
            origin: None,
        },
        origin: None,
    };

    let forged_val = VclValue::Checked {
        inner_ty: VclType::Int,
        pred: DefId(0),
        value: Box::new(VclValue::Int(BigInt::from(-42))),
    };

    // 2a. Forged `VclValue::Checked` literal inside a definition body is rejected by `admit_env`.
    let bad_lit_def = VclDef {
        id: DefId(1),
        name: "forged_const".to_string(),
        version: None,
        params: vec![],
        ret_ty: VclType::Checked {
            inner: Box::new(VclType::Int),
            pred: DefId(0),
        },
        requires: None,
        body: VclTerm::Lit {
            value: forged_val.clone(),
            origin: None,
        },
        origin: None,
    };
    let bad_env = VclEnv {
        defs: vec![is_nonneg_def.clone(), bad_lit_def],
        ..Default::default()
    };
    assert!(
        admit_env(&bad_env).is_err(),
        "forged VclValue::Checked(-42) in VclDef literal must be rejected by admit_env"
    );

    // 2b. Forged `VclValue::Checked` literal smuggled inside a `ProofModule` is rejected by `check_proof`.
    let clean_admitted = admit_env(&VclEnv {
        defs: vec![is_nonneg_def],
        ..Default::default()
    })
    .unwrap();
    let forged_lit_term = VclTerm::Lit {
        value: forged_val,
        origin: None,
    };
    let forged_pm = ProofModule {
        module_name: "forged_checked_lit".to_string(),
        helper_defs: vec![],
        lemmas: vec![],
        theorems: vec![TheoremDecl {
            theorem_id: "forged_refl".to_string(),
            target_def: DefId(0),
            expected_target_digest: None,
            params: vec![],
            statement: VclProp::Eq(forged_lit_term.clone(), forged_lit_term.clone()),
            proof: ProofStep::Refl(forged_lit_term),
        }],
    };
    assert!(
        check_proof(&clean_admitted, &forged_pm, 1_000).is_err(),
        "forged VclValue::Checked(-42) in ProofModule must be rejected by check_proof"
    );
}

#[test]
fn t90_codegen_static_from_proved_fail_closed_gate() {
    let tmp = Scratch::new("t90");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");
    let sorted_vpf = root.join("examples/checked/proofs/checked_sorted.vpf");
    let clamp_alethe = root.join("examples/checked/proofs/clamp_nonneg.alethe");

    // 1. Bare `vouch codegen` on `examples/checked/v1.vch` (without proofs) MUST exit 2 and write no file.
    let out_bare = tmp.path("bare_unproved.rs");
    let (c_bare, j_bare) = run_json(&[
        "codegen",
        checked_v1.to_str().unwrap(),
        "--target",
        "rust",
        "-o",
        &out_bare,
    ]);
    assert_eq!(
        c_bare, 2,
        "bare codegen on unproved from_proved must exit 2: {j_bare}"
    );
    assert_eq!(j_bare["diagnostics"][0]["code"], "E0301");
    assert!(!PathBuf::from(&out_bare).exists());

    // 2. Partial proof (`checked_sorted.vpf` covers `pair_sorted`, leaving `clamp_nonneg` unproved!)
    //    MUST ALSO fail closed with exit 2 and write no file!
    let out_partial = tmp.path("partial_unproved.rs");
    let (c_part, j_part) = run_json(&[
        "codegen",
        checked_v1.to_str().unwrap(),
        "--target",
        "rust",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "-o",
        &out_partial,
    ]);
    assert_eq!(
        c_part, 2,
        "partial proof leaving clamp_nonneg unproved must exit 2: {j_part}"
    );
    assert_eq!(j_part["diagnostics"][0]["code"], "E0301");
    assert!(!PathBuf::from(&out_partial).exists());

    // 3. Tampered `.alethe` proof passed to `codegen` MUST exit 2 and write no file.
    let bad_alethe = tmp.write(
        "bad_clamp.alethe",
        "(assume a0 (not (is_nonneg (ite (>= x 0) x 0))))\n(step t1 (cl) :rule refl)\n",
    );
    let out_tampered = tmp.path("tampered_unproved.rs");
    let (c_tamp, j_tamp) = run_json(&[
        "codegen",
        checked_v1.to_str().unwrap(),
        "--target",
        "rust",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--alethe",
        &bad_alethe,
        "--proof-target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "-o",
        &out_tampered,
    ]);
    assert_eq!(
        c_tamp, 2,
        "tampered Alethe proof must fail codegen: {j_tamp}"
    );
    assert!(!PathBuf::from(&out_tampered).exists());

    // 4. Supplying valid `--proof` + `--alethe` discharging every static `from_proved` site
    //    succeeds (exit 0) and writes safe `#![forbid(unsafe_code)]` Rust!
    let out_ok = tmp.path("checked_verified.rs");
    let (c_ok, j_ok) = run_json(&[
        "codegen",
        checked_v1.to_str().unwrap(),
        "--target",
        "rust",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--proof-target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "-o",
        &out_ok,
    ]);
    assert_eq!(c_ok, 0, "verified codegen failed: {j_ok}");
    assert_eq!(j_ok["vir_version"], "vir-s3-v0");
    let rust_src = fs::read_to_string(&out_ok).expect("verified Rust output must be written");
    assert!(rust_src.contains("#![forbid(unsafe_code)]"));
    assert!(rust_src.contains("pub mod __vouch_checked"));

    // Verify `clamp_nonneg` and `pair_sorted` emit zero-cost `__from_proved` without runtime predicate calls!
    let clamp_start = rust_src.find("pub fn clamp_nonneg").unwrap();
    let clamp_slice = &rust_src[clamp_start..];
    let clamp_body = &clamp_slice[..clamp_slice.find("\n}\n").unwrap()];
    assert!(clamp_body.contains("__from_proved"), "{clamp_body}");
    assert!(
        !clamp_body.contains("is_nonneg("),
        "from_proved must not emit runtime call to is_nonneg:\n{clamp_body}"
    );
}

#[test]
fn t91_rust_private_field_encapsulation_anti_forgery() {
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");
    let sorted_vpf = root.join("examples/checked/proofs/checked_sorted.vpf");
    let clamp_alethe = root.join("examples/checked/proofs/clamp_nonneg.alethe");

    let (c_cg, j_cg) = run_json(&[
        "codegen",
        checked_v1.to_str().unwrap(),
        "--target",
        "rust",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--proof-target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
    ]);
    assert_eq!(c_cg, 0, "{j_cg}");
    let rust_src = j_cg["source"].as_str().unwrap();

    // 1. Direct struct literal forgery `__vouch_checked::Checked { value: ... }` MUST fail `rustc`!
    let forge_literal = r#"
#![forbid(unsafe_code)]
use core::marker::PhantomData;
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let bad: __vouch_checked::Checked<Int, __VouchPred_is_nonneg> =
        __vouch_checked::Checked { value: int(-9), _pred: PhantomData };
    let _ = bad.value();
}
"#;
    match compile_and_run_rust_harness(rust_src, forge_literal) {
        Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
            assert_eq!(stage, "harness compilation");
            assert!(
                stderr.contains("private"),
                "expected privacy error:\n{stderr}"
            );
        }
        other => panic!("expected rustc compile error for struct literal forgery, got {other:?}"),
    }

    // 2. External call to `pub(super) __from_proved(...)` MUST fail `rustc`!
    let forge_from_proved = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let bad = __vouch_checked::Checked::<Int, __VouchPred_is_nonneg>::__from_proved(int(-9));
    let _ = bad.value();
}
"#;
    match compile_and_run_rust_harness(rust_src, forge_from_proved) {
        Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
            assert_eq!(stage, "harness compilation");
            assert!(
                stderr.contains("private"),
                "expected privacy error:\n{stderr}"
            );
        }
        other => panic!("expected rustc compile error for __from_proved forgery, got {other:?}"),
    }

    // 3. Mutating `.value` directly on a valid `Checked` instance MUST fail `rustc`!
    let mutate_private = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut c = clamp_nonneg(&int(5));
    c.value = int(-5);
    let _ = c;
}
"#;
    match compile_and_run_rust_harness(rust_src, mutate_private) {
        Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
            assert_eq!(stage, "harness compilation");
            assert!(
                stderr.contains("private"),
                "expected privacy error:\n{stderr}"
            );
        }
        other => panic!("expected rustc compile error for private field mutation, got {other:?}"),
    }

    // 4. Legitimate API execution matches SIR evaluation across all 5 functions!
    let v1_src = fs::read_to_string(&checked_v1).unwrap();
    let (_, sir_res) = compile_single("v1.vch", &v1_src);
    let sir_mod = sir_res.unwrap();
    let sir_pair = evaluate_function(
        &sir_mod,
        sir_mod.find_function("pair_sorted").unwrap().id,
        &[
            SirValue::Int(BigInt::from(9)),
            SirValue::Int(BigInt::from(3)),
        ],
        5_000,
    )
    .unwrap()
    .0;
    assert_eq!(sir_pair.to_string(), "Checked<is_sorted>([3, 9])");

    let valid_harness = r#"
#![forbid(unsafe_code)]
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert_eq!(head_if_sorted(&vec![int(4), int(7), int(9)]), Some(int(4)));
    assert_eq!(head_if_sorted(&vec![int(9), int(4), int(7)]), None);
    assert_eq!(head_if_sorted(&vec![]), None);

    assert!(nonzero_reciprocal_bound(&int(0)).is_none());
    let nz = nonzero_reciprocal_bound(&int(-6)).expect("-6 != 0");
    assert_eq!(safe_div(&int(42), &nz), int(-7));

    let ps = pair_sorted(&int(9), &int(3));
    assert_eq!(ps.value(), &vec![int(3), int(9)]);

    let c_hi = clamp_nonneg(&int(12));
    let c_lo = clamp_nonneg(&int(-50));
    assert_eq!(c_hi.value(), &int(12));
    assert_eq!(c_lo.value(), &int(0));
    assert_eq!(add_nonneg_impl(&c_hi, &c_lo), int(12));
    println!("T91_OK");
}
"#;
    let out = compile_and_run_rust_harness(rust_src, valid_harness)
        .unwrap_or_else(|e| panic!("T91 legitimate harness failed: {e}"));
    assert_eq!(out.exit_code, 0, "stderr={}", out.stderr);
    assert!(out.stdout.contains("T91_OK"));
}

#[test]
fn t92_from_proved_bug_caught_at_sir_runtime_and_checked_shrinking() {
    let tmp = Scratch::new("t92");

    // 1. Buggy `Checked::from_proved` implementation evaluated via `check` / `falsify` (bypassing kernel)
    //    MUST be caught immediately at SIR runtime because `CheckedFromProved` re-checks `P(v)`!
    let buggy_from_proved_src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub type NonNegInt = Checked<Int, is_nonneg>

        contract nonneg_id(x: Int) -> Int
            ensures |r| r >= 0

        pub total fn bad_from_proved(x: Int) -> Int implements nonneg_id {
            let bogus = NonNegInt::from_proved(x - 3);
            bogus.value()
        }
    "#;
    let buggy_path = tmp.write("buggy_from_proved.vch", buggy_from_proved_src);
    let (c_chk, j_chk) = run_json(&[
        "check",
        &buggy_path,
        "--target",
        "bad_from_proved",
        "--input",
        "x=-2..=5",
    ]);
    assert_eq!(
        c_chk, 1,
        "SIR runtime dual-check must catch invalid Checked::from_proved: {j_chk}"
    );
    assert_eq!(j_chk["finding"], "Falsified");

    let (c_fal, j_fal) = run_json(&[
        "falsify",
        &buggy_path,
        "--target",
        "bad_from_proved",
        "--input",
        "x=-5..=5",
    ]);
    assert_eq!(
        c_fal, 1,
        "falsify must catch invalid Checked::from_proved: {j_fal}"
    );
    assert_eq!(j_fal["finding"], "Falsified");

    // 2. Shrinking over `Checked<T, P>` inputs (`NonNegInt` and `SortedInts`) MUST strictly preserve
    //    every predicate invariant across all shrink steps and corpus round-tripping!
    let shrink_checked_src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub total fn is_sorted(xs: List<Int>) -> bool {
            let mut prev_opt: Option<Int> = None;
            for x in xs {
                match prev_opt {
                    None => { prev_opt = Some(x); }
                    Some(prev) => {
                        if prev <= x { prev_opt = Some(x); } else { return false; }
                    }
                }
            }
            true
        }
        pub type NonNegInt = Checked<Int, is_nonneg>
        pub type SortedInts = Checked<List<Int>, is_sorted>

        contract bounded_sum(a: NonNegInt, xs: SortedInts) -> Int
            ensures |r| r < 2

        pub total fn sum_checked(a: NonNegInt, xs: SortedInts) -> Int implements bounded_sum {
            a.value() + xs.value().len()
        }
    "#;
    let shrink_path = tmp.write("shrink_checked.vch", shrink_checked_src);
    let shrink_dom = tmp.write(
        "shrink_dom.toml",
        r#"
        [[inputs]]
        a = 10
        xs = [1, 5, 9]
        "#,
    );
    let corpus_path = tmp.path("checked_shrunk.vcases.json");
    let (c_sh, j_sh) = run_json(&[
        "falsify",
        &shrink_path,
        "--target",
        "sum_checked",
        "--domain",
        &shrink_dom,
        "--corpus",
        &corpus_path,
    ]);
    assert_eq!(c_sh, 1, "expected counterexample on Checked inputs: {j_sh}");
    assert!(
        j_sh["shrink"]["shrink_steps"].as_u64().unwrap() >= 1,
        "{j_sh}"
    );

    let shrunk_a: i64 = j_sh["shrink"]["shrunk_input"]["a"]["Checked"]
        .as_i64()
        .unwrap_or_else(|| panic!("expected Checked Int in shrunk_input, got: {j_sh}"));
    assert!(
        shrunk_a >= 0,
        "shrunk NonNegInt must preserve is_nonneg (>= 0), got {shrunk_a}"
    );
    let parsed_xs: Vec<i64> = j_sh["shrink"]["shrunk_input"]["xs"]["Checked"]
        .as_array()
        .unwrap_or_else(|| panic!("expected Checked List in shrunk_input, got: {j_sh}"))
        .iter()
        .map(|v| v.as_i64().unwrap())
        .collect();
    assert!(
        parsed_xs.windows(2).all(|w| w[0] <= w[1]),
        "shrunk SortedInts must preserve is_sorted, got {parsed_xs:?}"
    );
    assert_eq!(
        shrunk_a + (parsed_xs.len() as i64),
        2,
        "shrunk Checked counterexample should reach minimal violating sum 2, got a={shrunk_a}, xs={parsed_xs:?}"
    );

    // Corpus reload on `Checked` parameters must replay the saved counterexample immediately.
    let (c_rep, j_rep) = run_json(&[
        "check",
        &shrink_path,
        "--target",
        "sum_checked",
        "--corpus",
        &corpus_path,
    ]);
    assert_eq!(
        c_rep, 1,
        "replaying saved Checked corpus must falsify: {j_rep}"
    );
}

#[test]
fn t93_version_migration_and_predicate_or_source_tampering_rejected() {
    let tmp = Scratch::new("t93");
    let root = workspace_root();
    let checked_v1 = root.join("examples/checked/v1.vch");
    let sorted_vpf = root.join("examples/checked/proofs/checked_sorted.vpf");
    let clamp_alethe = root.join("examples/checked/proofs/clamp_nonneg.alethe");

    let vpf_cert = tmp.path("sorted.vcert");
    let alethe_cert = tmp.path("clamp.vcert");

    let (cp_v, _) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--cert-out",
        &vpf_cert,
    ]);
    assert_eq!(cp_v, 0);

    let (cp_a, _) = run_json(&[
        "prove",
        checked_v1.to_str().unwrap(),
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--target",
        "clamp_nonneg",
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--cert-out",
        &alethe_cert,
    ]);
    assert_eq!(cp_a, 0);

    // 1. Legacy `vcl-k2-v2`, `vcl-k2-v1`, and `vcl-k1-v2` certificates MUST exit 4 without silent upgrade!
    let raw_alethe_cert = fs::read_to_string(&alethe_cert).unwrap();
    for legacy_ver in ["vcl-k2-v2", "vcl-k2-v1", "vcl-k1-v2"] {
        let downgraded = raw_alethe_cert.replace("vcl-k3-v0", legacy_ver);
        assert_ne!(downgraded, raw_alethe_cert);
        let p = tmp.write(&format!("downgraded_{legacy_ver}.vcert"), &downgraded);
        let (code, j) = run_json(&[
            "audit",
            "--no-cache",
            "--show",
            "clamp_nonneg",
            "--alethe",
            clamp_alethe.to_str().unwrap(),
            "--obligation",
            "checked:clamp_nonneg/checked_0@clamp_nonneg",
            "--cert",
            &p,
            checked_v1.to_str().unwrap(),
        ]);
        assert_eq!(code, 4, "legacy {legacy_ver} cert must exit 4: {j}");
        let reason = j["reason"].as_str().unwrap_or("");
        assert!(reason.contains(legacy_ver) && reason.contains("vcl-k3-v0"));
    }

    // 2. Modifying predicate `is_nonneg` body (`x >= 0` -> `x >= -1`) while keeping `clamp_nonneg`
    //    source untouched MUST invalidate `clamp.vcert` with exit code `4`!
    let orig_v1 = fs::read_to_string(&checked_v1).unwrap();
    let mutated_pred_v1 = orig_v1.replacen(
        "pub total fn is_nonneg(x: Int) -> bool {\n    x >= 0\n}",
        "pub total fn is_nonneg(x: Int) -> bool {\n    x >= -1\n}",
        1,
    );
    assert_ne!(mutated_pred_v1, orig_v1);
    let mutated_pred_path = tmp.write("v1_mutated_pred.vch", &mutated_pred_v1);
    let (c_mut_a, j_mut_a) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "clamp_nonneg",
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--cert",
        &alethe_cert,
        &mutated_pred_path,
    ]);
    assert_eq!(
        c_mut_a, 4,
        "mutating Checked predicate is_nonneg must invalidate cert (exit 4): {j_mut_a}"
    );

    // Modifying `is_sorted` body MUST also invalidate `checked_sorted.vcert` with exit code `4`!
    let mutated_sorted_v1 = orig_v1.replacen("if prev <= x {", "if prev < x {", 1);
    assert_ne!(mutated_sorted_v1, orig_v1);
    let mutated_sorted_path = tmp.write("v1_mutated_sorted.vch", &mutated_sorted_v1);
    let (c_mut_v, j_mut_v) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "pair_sorted",
        "--proof",
        sorted_vpf.to_str().unwrap(),
        "--cert",
        &vpf_cert,
        &mutated_sorted_path,
    ]);
    assert_eq!(
        c_mut_v, 4,
        "mutating Checked predicate is_sorted must invalidate cert (exit 4): {j_mut_v}"
    );

    // 3. Cross-source certificate replay / `proof_source` tampering MUST exit 4!
    let (c_swap1, j_swap1) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "clamp_nonneg",
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--cert",
        &vpf_cert,
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(c_swap1, 4, "vpf cert under --alethe must exit 4: {j_swap1}");

    let forged_source_cert = raw_alethe_cert.replace("alethe-reconstructed", "vpf");
    assert_ne!(forged_source_cert, raw_alethe_cert);
    let forged_source_path = tmp.write("forged_source.vcert", &forged_source_cert);
    let (c_swap2, j_swap2) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "clamp_nonneg",
        "--alethe",
        clamp_alethe.to_str().unwrap(),
        "--obligation",
        "checked:clamp_nonneg/checked_0@clamp_nonneg",
        "--cert",
        &forged_source_path,
        checked_v1.to_str().unwrap(),
    ]);
    assert_eq!(
        c_swap2, 4,
        "tampered proof_source on CheckedConstruct cert must exit 4: {j_swap2}"
    );
}

#[test]
fn t94_settlement_all_four_laws_universally_proved() {
    let tmp = Scratch::new("t94");
    let root = workspace_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let decisions = root.join("examples/settlement/decisions");
    let all_laws_vpf = root.join("examples/settlement/proofs/all_laws.vpf");
    let cert_path = tmp.path("settlement_all_laws.vcert");

    // 1. `prove` verifies all 4 settlement laws from first principles and issues 4 `vcl-k3-v0` certs.
    let (cp, jp) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        "--proof",
        all_laws_vpf.to_str().unwrap(),
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "all_laws.vpf prove failed: {jp}");
    let certs = jp["certificates"].as_array().unwrap();
    assert_eq!(
        certs.len(),
        4,
        "expected 4 universal ContractLaw certificates: {jp}"
    );
    for c in certs {
        assert_eq!(c["vcl_version"], "vcl-k3-v0");
        assert_eq!(c["property_kind"], "ContractLaw");
        assert_eq!(c["scope"], "UniversalProved");
    }

    // 2. `audit --no-cache` verifies all 4 certificates, reports 0 unproved universal obligations,
    //    and verifies all 3 closed DEC goals!
    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "settle_model",
        "--decisions",
        decisions.to_str().unwrap(),
        "--proof",
        all_laws_vpf.to_str().unwrap(),
        "--cert",
        &cert_path,
        v1.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "all_laws.vpf no-cache audit failed: {ja}");
    assert_eq!(ja["admitted"], true);
    assert_eq!(ja["verified_cert_file"], cert_path);
    let covered: Vec<&str> = ja["covered_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| o["property"].as_str().unwrap())
        .collect();
    assert_eq!(covered.len(), 4, "expected 4 covered laws: {covered:?}");
    assert!(covered.contains(&"law conservation"));
    assert!(covered.contains(&"law empty_batch"));
    assert!(covered.contains(&"law split_two"));
    assert!(covered.contains(&"law swap_neighbors"));
    assert!(
        ja["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty(),
        "settle_model must have 0 unproved obligations under all_laws.vpf: {ja}"
    );
    assert_eq!(ja["closed_goals"].as_array().unwrap().len(), 3);
}

#[test]
fn t95_settlement_conservation_vpf_partial_coverage_regression() {
    let tmp = Scratch::new("t95");
    let root = workspace_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let cons_vpf = root.join("examples/settlement/proofs/conservation.vpf");
    let cert_path = tmp.path("settlement_conservation_only.vcert");

    let (cp, jp) = run_json(&[
        "prove",
        v1.to_str().unwrap(),
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(cp, 0, "conservation.vpf prove failed: {jp}");
    let certs = jp["certificates"].as_array().unwrap();
    assert_eq!(certs.len(), 1);
    assert_eq!(certs[0]["vcl_version"], "vcl-k3-v0");
    assert_eq!(certs[0]["property_kind"], "ContractLaw");

    let (ca, ja) = run_json(&[
        "audit",
        "--no-cache",
        "--show",
        "settle_model",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        &cert_path,
        v1.to_str().unwrap(),
    ]);
    assert_eq!(ca, 0, "conservation.vpf audit failed: {ja}");
    assert_eq!(ja["covered_obligations"].as_array().unwrap().len(), 1);
    assert_eq!(ja["covered_obligations"][0]["property"], "law conservation");

    let unproved = ja["unproved_universal_obligations"].as_array().unwrap();
    assert_eq!(
        unproved.len(),
        3,
        "conservation.vpf must leave remaining 3 laws explicitly unproved: {unproved:?}"
    );
    let unproved_props: Vec<&str> = unproved
        .iter()
        .map(|u| {
            assert_eq!(u["status"], "UnprovedUniversalObligation");
            u["property"].as_str().unwrap()
        })
        .collect();
    assert!(unproved_props.contains(&"law empty_batch"));
    assert!(unproved_props.contains(&"law swap_neighbors"));
    assert!(unproved_props.contains(&"law split_two"));
}

//! K1.2.2 regressions T35–T39 against 95dee61. Assertions describe the required behavior.
//! Run all five with `cargo test --locked -p vouch-cli --test k121_review -- --include-ignored`.
//! Remove each ignore with the corresponding fix. See docs/k1.2.2-implementation-plan.md.

use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use vouch_cli::run_from_iter;
use vouch_kernel::{
    AdmittedEnv, DefId, KernelError, VarId, VclBinOp, VclDef, VclEnv, VclTerm, VclType, VclValue,
    admit_env, check_proof, eval_closed,
};
use vouch_lower::lower_function_env;
use vouch_sir::{SirFnId, compile_single};

fn cli(args: &[&str]) -> (i32, Value) {
    let result = run_from_iter(
        ["vouch", "--format", "json"]
            .into_iter()
            .chain(args.iter().copied()),
    );
    (
        result.exit_code,
        serde_json::from_str(&result.stdout).unwrap(),
    )
}

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// Change only the initializer at the same path. Prove and replay the original first,
// so refusal to compile all blocks or the proof script cannot satisfy these cases.
fn check_source_change(name: &str, before: &str, after: &str, expected_failure: &str) {
    let dir = std::env::temp_dir().join(format!(
        "vouch-review-{name}-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&dir).unwrap();
    let scratch = Scratch(dir);
    let path = |file: &str| scratch.0.join(file).display().to_string();
    let src = path("seven.vch");
    let script = path("seven.vpf");
    let point = path("point.vpf");
    let old_cert = path("old.vcert");
    let new_cert = path("new.vcert");
    let change = |init: &str| {
        fs::write(
            &src,
            format!(
                r#"
        contract demo(x: u64) -> Int
        law seven(x: u64) for demo {{ demo(x) == 7 }}
        total fn g(x: u64) -> Int implements demo {{
            let unused = {init};
            7
        }}"#
            ),
        )
        .unwrap()
    };
    fs::write(
        &script,
        r#"proof_module example for g {
        theorem seven for g::seven (x: u64): g(x) == 7 by { unfold g(x); reduce; }
    }"#,
    )
    .unwrap();
    fs::write(
        &point,
        r#"proof_module example for g {
        theorem point for g::point (): g(0u64) == 7 by { eval_eq; }
    }"#,
    )
    .unwrap();

    change(before);
    let prove = |file: &str| cli(&["prove", &src, "--proof", &script, "--cert-out", file]);
    let audit = |file: &str| {
        cli(&[
            "audit",
            "--no-cache",
            &src,
            "--proof",
            &script,
            "--cert",
            file,
        ])
    };
    let prove_point = || cli(&["prove", &src, "--proof", &point]);
    let (ok, baseline_point) = prove_point();
    assert_eq!(ok, 0, "baseline eval_eq {baseline_point}");
    let (ok, base) = prove(&old_cert);
    assert_eq!(ok, 0, "baseline prove {base}");
    let (ok, base_audit) = audit(&old_cert);
    assert_eq!(ok, 0, "baseline audit {base_audit}");
    let original = &base_audit["covered_obligations"][0];
    assert_eq!(original["law"], "seven");
    assert_eq!(original["property_kind"], "ContractLaw");
    assert_eq!(original["status"], "UniversalProved");

    change(after);
    let (f, report) = cli(&["falsify", &src, "--target", "g", "--input", "x=0"]);
    assert_eq!(f, 1, "{report}");
    let failure = &report["check"]["failure"];
    assert_eq!(failure["kind"], expected_failure);
    assert_eq!(failure["input"]["x"], 0);
    if expected_failure == "LawViolated" {
        assert_eq!(failure["actual_output"], 8);
    } else {
        assert_eq!(failure["condition"], "u64 subtraction underflow");
    }

    // Exercise every path before asserting, including an independent audit with no
    // certificate. A lowering/admission error is 2, a stale certificate is 4.
    let (stale, old) = audit(&old_cert);
    let (closed, _) = prove_point();
    let (universal, _) = prove(&new_cert);
    let written = std::path::Path::new(&new_cert).exists();
    let (replay, fresh) = if written {
        audit(&new_cert)
    } else {
        (-1, Value::Null)
    };
    let (without_cert, independent) = cli(&["audit", "--no-cache", &src, "--proof", &script]);
    let covers_law = |result: &Value| {
        result["covered_obligations"].as_array().is_some_and(|obs| {
            obs.iter()
                .any(|ob| ob["obligation_id"] == original["obligation_id"])
        })
    };
    assert!(
        matches!(stale, 2 | 4)
            && closed == 2
            && universal == 2
            && !written
            && without_cert == 2
            && !covers_law(&old)
            && !covers_law(&independent),
        "{expected_failure} at x=0: old cert audit={stale}, eval_eq={closed}, prove={universal}, \
         cert written={written}, new cert audit={replay}, audit without cert={without_cert}, \
         VCL={}, covered with old/new/no cert={}/{}/{}",
        old["vcl_definitions"],
        covers_law(&old),
        covers_law(&fresh),
        covers_law(&independent),
    );
}

#[test]
#[ignore = "K1.2.2 T35 preserve strict evaluation of a discarded if condition"]
fn t35_unit_statement_must_preserve_evaluation_of_condition() {
    check_source_change(
        "unit",
        "7",
        "{ if x - 1u64 == 0u64 {} 7 }",
        "RuntimeDomainError",
    );
}

#[test]
#[ignore = "K1.2.2 T36 propagate a return on one path of a value expression"]
fn t36_early_return_inside_initializer_must_reach_function_exit() {
    check_source_change(
        "return",
        "if x == 0u64 { 8 } else { 7 }",
        "if x == 0u64 { return 8; } else { 7 }",
        "LawViolated",
    );
}

fn bin(op: VclBinOp, l: VclTerm, r: VclTerm) -> VclTerm {
    VclTerm::Binary {
        op,
        lhs: Box::new(l),
        rhs: Box::new(r),
        origin: None,
    }
}

// The first parameter is captured. The element is supplied separately by ListMap.
fn check_map(n: u64) -> Result<AdmittedEnv, KernelError> {
    let cb = VclDef {
        id: DefId(0),
        name: "scale".into(),
        version: None,
        origin: None,
        params: vec![
            (VarId(0), "d".into(), VclType::U64),
            (VarId(1), "x".into(), VclType::U64),
        ],
        ret_ty: VclType::U64,
        requires: Some(bin(
            VclBinOp::Ne,
            VclTerm::var(VarId(0)),
            VclTerm::u64_lit(0),
        )),
        body: bin(
            VclBinOp::Div,
            VclTerm::var(VarId(1)),
            VclTerm::var(VarId(0)),
        ),
    };
    let caller = VclDef {
        id: DefId(1),
        name: "f".into(),
        version: None,
        origin: None,
        params: vec![],
        ret_ty: VclType::List(Box::new(VclType::U64)),
        requires: None,
        body: VclTerm::ListMap {
            list: Box::new(VclTerm::ListLit {
                elem_ty: VclType::U64,
                items: vec![VclTerm::u64_lit(8)],
                origin: None,
            }),
            map_def: DefId(0),
            env_args: vec![VclTerm::u64_lit(n)],
            origin: None,
        },
    };
    admit_env(&VclEnv {
        defs: vec![cb, caller],
        ..Default::default()
    })
}

#[test]
fn t37_reject_zero_capture() {
    assert!(matches!(
        check_map(0),
        Err(KernelError::UnresolvedCalleePrecondition { .. })
    ));
}

#[test]
#[ignore = "K1.2.2 T38 allow a callback precondition proved by its capture"]
fn t38_admit_nonzero_capture() {
    let env = check_map(2).expect("the captured divisor 2 satisfies d != 0");
    let result = eval_closed(
        &env,
        &VclTerm::Call {
            callee: DefId(1),
            args: vec![],
            origin: None,
        },
        1000,
    )
    .unwrap();
    assert_eq!(
        result.0,
        VclValue::List {
            elem_ty: VclType::U64,
            items: vec![VclValue::U64(4)]
        }
    );
}

#[test]
#[ignore = "K1.2.2 T39 keep @lifted indices stable across DefId wraparound"]
fn t39_lifted_order_when_ids_wrap() {
    let (sm, m) = compile_single(
        "f.vch",
        "total fn g(xs: List<Int>) -> List<Int> { xs.map(|x| x + 1).map(|y| y + 2) }",
    );
    let mut module = m.unwrap();
    // A single function with no calls can be renumbered without changing its body.
    // With the +1000 allocation offset the second run lifts to MAX, then 0.
    for fid in [0, u32::MAX - 1000] {
        module.functions[0].id = SirFnId(fid);
        let low = lower_function_env(&module, &sm, SirFnId(fid)).unwrap();
        let adm = admit_env(&low.env).unwrap();
        let script = r#"proof_module p for g {
            theorem first for g::first (): @lifted(map, 0)(0) == 1 by { eval_eq; }
            theorem second for g::second (): @lifted(map, 1)(0) == 2 by { eval_eq; }
        }"#;
        let compiled = vouch_proof::compile_vpf(script, &module, &low, &adm).unwrap();
        let certs = check_proof(&adm, &compiled.proof_module, 1000)
            .unwrap_or_else(|e| panic!("FnId {fid} changed the meaning of @lifted(map, n): {e}"));
        assert_eq!(certs.len(), 2);
    }
}

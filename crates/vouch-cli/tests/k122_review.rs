//! K1.2.2 regressions T40–T44 against 46dce79. See docs/k1.2.2-review.md.
//! Run with cargo test --locked -p vouch-cli --test k122_review -- --include-ignored --nocapture
//! Remove each ignore when the corresponding fix lands. Assertions describe the required behavior.

use serde_json::Value;
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};
use vouch_kernel::{
    DefId, KernelError, ProofModule, ProofStep, TheoremDecl, VarId, VclBinOp, VclDef, VclEnv,
    VclMatchArm, VclPattern, VclProp, VclTerm, VclType, admit_env, check_proof, eval_closed,
};
use vouch_lower::{lower_decision_goal, lower_decision_goal_for_env, lower_function_env};
use vouch_sir::compile_single;

struct Files(PathBuf);
impl Files {
    fn new(label: &str, source: &str, proof: &str) -> Self {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("vouch-k122-{label}-{}-{stamp}", std::process::id()));
        fs::create_dir(&path).unwrap();
        fs::write(path.join("g.vch"), source).unwrap();
        fs::write(path.join("g.vpf"), proof).unwrap();
        Self(path)
    }
    // Run the actual CLI as a child so the stack regression cannot abort the test suite.
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_vouch"))
            .current_dir(&self.0)
            .args(["--format", "json"])
            .args(args)
            .output()
            .unwrap()
    }
    fn json(&self, args: &[&str]) -> (i32, Value) {
        let out = self.run(args);
        let code = out
            .status
            .code()
            .unwrap_or_else(|| panic!("CLI exited abnormally: {out:?}"));
        let value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
        (code, value)
    }
}
impl Drop for Files {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn reject_incorrect_seven(label: &str, law: &str, body: &str, proof: &str) {
    let src = format!(
        "contract demo(x: u64) -> Int\n{law}\ntotal fn g(x: u64) -> Int implements demo {{ let mut y: Int = 7; {body} }}"
    );
    let files = Files::new(label, &src, proof);
    let (code, report) = files.json(&["falsify", "g.vch", "--target", "g", "--input", "x=0"]);
    assert_eq!(code, 1, "{report}");
    let failure = &report["check"]["failure"];
    assert_eq!(failure["kind"], "LawViolated");
    assert_eq!(failure["actual_output"], 8);
    let (prove, issued) = files.json(&[
        "prove",
        "g.vch",
        "--proof",
        "g.vpf",
        "--cert-out",
        "g.vcert",
    ]);
    let audit = ["audit", "--no-cache", "g.vch", "--proof", "g.vpf"];
    let (fresh, replayed) = files.json(&audit);
    let written = files.0.join("g.vcert").exists();
    let bound = written.then(|| files.json(&[&audit[..], &["--cert", "g.vcert"]].concat()));
    let covered = |v: &Value| {
        v["covered_obligations"]
            .as_array()
            .is_some_and(|obs| obs.iter().any(|o| o["obligation_id"] == "law:demo/seven@g"))
    };
    assert!(
        prove == 2 && !written && fresh == 2 && !covered(&replayed),
        "SIR=8, prove={prove}, property={}, cert={written}, no-cache audit={fresh} covered={}, cert audit (exit,covered)={:?}, VCL={}",
        issued["certificates"][0]["property_kind"],
        covered(&replayed),
        bound.as_ref().map(|(c, v)| (*c, covered(v))),
        replayed["vcl_definitions"]
    );
}

#[test]
#[ignore = "T40: guard writes are lost before StepReturn"]
fn t40_true_guard_write_reaches_return_in_match_initializer() {
    reject_incorrect_seven(
        "return",
        "law seven() for demo { demo(0u64) == 7 }",
        "let u = match x { _ if { y = 8; true } => { return y; }, _ => 0, }; 8",
        "proof_module example for g { theorem seven for g::seven (): g(0u64) == 7 by { eval_eq; } }",
    );
}

#[test]
#[ignore = "T41: guard writes are lost on fallthrough"]
fn t41_false_guard_write_survives_fallthrough() {
    reject_incorrect_seven(
        "fallthrough",
        "law seven(x: u64) for demo { demo(x) == 7 }",
        "let u = match x { _ if { y = 8; false } => 0, _ => 0, }; y",
        "proof_module example for g { theorem seven for g::seven (x: u64): g(x) == 7 by { unfold g(x); reduce; } }",
    );
}

// The conditional means x != 0 in both cases. Its true branch constructs
// Continue(0), whose payload shadows x. Dividing by the payload is always wrong.
fn shadowing_def(opaque: bool) -> VclDef {
    let x = VarId(0);
    let zero = || VclTerm::u64_lit(0);
    let cond = VclTerm::Binary {
        op: VclBinOp::Ne,
        lhs: Box::new(VclTerm::var(x)),
        rhs: Box::new(zero()),
        origin: None,
    };
    let cond = if opaque {
        VclTerm::If {
            cond: Box::new(cond),
            then_branch: Box::new(VclTerm::Match {
                scrutinee: Box::new(VclTerm::bool_lit(true)),
                arms: vec![VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::bool_lit(true),
                }],
                origin: None,
            }),
            else_branch: Box::new(VclTerm::bool_lit(false)),
            origin: None,
        }
    } else {
        cond
    };
    let step = VclTerm::If {
        cond: Box::new(cond),
        then_branch: Box::new(VclTerm::StepContinue {
            ret_ty: VclType::U64,
            state_ty: VclType::U64,
            state: Box::new(zero()),
            origin: None,
        }),
        else_branch: Box::new(VclTerm::StepReturn {
            ret_ty: VclType::U64,
            state_ty: VclType::U64,
            value: Box::new(zero()),
            origin: None,
        }),
        origin: None,
    };
    let body = VclTerm::Match {
        scrutinee: Box::new(step),
        arms: vec![
            VclMatchArm {
                pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(x))),
                guard: None,
                body: VclTerm::Binary {
                    op: VclBinOp::Div,
                    lhs: Box::new(VclTerm::u64_lit(1)),
                    rhs: Box::new(VclTerm::var(x)),
                    origin: None,
                },
            },
            VclMatchArm {
                pattern: VclPattern::StepReturn(Box::new(VclPattern::Wildcard)),
                guard: None,
                body: zero(),
            },
        ],
        origin: None,
    };
    VclDef {
        id: DefId(0),
        name: "g".into(),
        params: vec![(x, "x".into(), VclType::U64)],
        requires: None,
        ret_ty: VclType::U64,
        body,
        version: None,
        origin: None,
    }
}

#[test]
#[ignore = "T42: Step refinement imports shadowed facts for noncanonical conditions"]
fn t42_step_shadowing_must_not_reintroduce_outer_facts() {
    for opaque in [false, true] {
        let result = admit_env(&VclEnv {
            defs: vec![shadowing_def(opaque)],
            ..Default::default()
        });
        match &result {
            Ok(adm) => {
                let call = VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::u64_lit(1)],
                    origin: None,
                };
                let pm = ProofModule {
                    module_name: "g".into(),
                    helper_defs: vec![],
                    lemmas: vec![],
                    theorems: vec![TheoremDecl {
                        theorem_id: "g::point".into(),
                        target_def: DefId(0),
                        expected_target_digest: None,
                        params: vec![],
                        statement: VclProp::Eq(call.clone(), call.clone()),
                        proof: ProofStep::Refl(call.clone()),
                    }],
                };
                eprintln!(
                    "opaque={opaque} admitted. eval={:?}, Refl={:?}",
                    eval_closed(adm, &call, 1000),
                    check_proof(adm, &pm, 1000).map(|certs| certs.len())
                );
            }
            Err(e) => eprintln!("opaque={opaque} rejected: {e:?}"),
        }
        assert!(matches!(
            result,
            Err(KernelError::UnresolvedDomainCheck { .. })
        ));
    }
}

#[test]
#[ignore = "T43: recursive list lowering overflows the debug CLI stack on macOS arm64"]
fn t43_flat_list_with_one_early_return() {
    let values = vec!["1"; 1023].join(", ");
    for (label, first) in [
        ("plain", "2"),
        ("step", "if x == 0u64 { return 7; } else { 2 }"),
    ] {
        let src = format!("total fn g(x: u64) -> Int {{ let l = [{first}, {values}]; 7 }}");
        let files = Files::new(
            label,
            &src,
            "proof_module example for g { theorem point for g::point (): g(0u64) == 7 by { eval_eq; } }",
        );
        let out = files.run(&["prove", "g.vch", "--proof", "g.vpf"]);
        assert!(out.status.success(), "{label}: {out:?}");
    }
}

#[test]
#[ignore = "T44: the VclEnv-only DEC API leaves stale lifted closure metadata"]
fn t44_vpf_compiles_after_both_decision_lowering_entry_points() {
    let (sm, m) = compile_single(
        "g.vch",
        r#"
      contract demo(xs: List<Int>) -> Int
      total fn g(xs: List<Int>) -> Int implements demo { 7 }
      decision DEC_G for demo@v1 {
         input: ([1].map(|i| i + 2)),
         expect: 7,
         rationale: "constant input",
      }
    "#,
    );
    let m = m.unwrap();
    let f = m.find_function("g").unwrap();
    for full in [true, false] {
        let mut low = lower_function_env(&m, &sm, f.id).unwrap();
        if full {
            lower_decision_goal_for_env(&m, &sm, f, &m.decisions[0], &mut low).unwrap();
        } else {
            lower_decision_goal(&m, &sm, f, &m.decisions[0], &mut low.env).unwrap();
        }
        let adm = admit_env(&low.env).unwrap();
        let proof = "proof_module example for g { theorem point for g::point (): g([1]) == 7 by { eval_eq; } }";
        let compiled = vouch_proof::compile_vpf(proof, &m, &low, &adm).unwrap();
        check_proof(&adm, &compiled.proof_module, 1000).unwrap();
        eprintln!("full={full} ok");
    }
}

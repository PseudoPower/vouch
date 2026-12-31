//! K1.2 regression cases T26–T34. Each assertion describes the required behavior.
//! Run with cargo test -p vouch-cli --test kernel_soundness_review -- --include-ignored
//! Remove the corresponding ignore attribute with each fix. See docs/k1.2-implementation-plan.md.

use std::fs;
use std::path::PathBuf;
use vouch_cli::run_from_iter;
use vouch_kernel::{ProofStep::*, VclProp::Eq, VclType::Int, *};
use vouch_proof::ProveError;

fn var(v: VarId) -> VclTerm {
    VclTerm::var(v)
}

fn n(i: i32) -> VclTerm {
    VclTerm::int_lit(i)
}

fn check_module(
    lemmas: Vec<LemmaDecl>,
    statement: VclProp,
    proof: ProofStep,
) -> Result<Vec<UniversalCertificate>, KernelError> {
    let env = admit_env(&VclEnv {
        enums: vec![VclEnumDecl {
            id: EnumId(0),
            name: "Single".into(),
            variants: vec![("Only".into(), None)],
        }],
        defs: vec![VclDef {
            id: DefId(0),
            name: "zero".into(),
            version: None,
            params: vec![],
            ret_ty: Int,
            requires: None,
            body: n(0),
            origin: None,
        }],
        ..Default::default()
    })
    .unwrap();
    let pm = ProofModule {
        module_name: "test".into(),
        helper_defs: vec![],
        lemmas,
        theorems: vec![TheoremDecl {
            theorem_id: "zero::check".into(),
            target_def: DefId(0),
            expected_target_digest: None,
            params: vec![],
            statement,
            proof,
        }],
    };
    let result = check_proof(&env, &pm, 20_000);
    // A decoded proof must receive the same judgment, including after the fix.
    let json = vouch_proof::proof_module_to_json(&pm).unwrap();
    let decoded = vouch_proof::proof_module_from_json(&json).unwrap();
    assert_eq!(check_proof(&env, &decoded, 20_000), result);
    result
}

// Specialize (let y = 1 in x) = x at x := y. A captured y would change
// the left side to 1. Instantiating the outer y at 0 would then prove 0 = 1.
fn capture(y: VarId) -> Result<Vec<UniversalCertificate>, KernelError> {
    let x = VarId(1);
    let local = |body| VclTerm::Let {
        var: y,
        ty: Int,
        val: Box::new(n(1)),
        body: Box::new(body),
        origin: None,
    };
    let lemma = LemmaDecl {
        name: "keep".into(),
        params: vec![(x, "x".into(), Int)],
        statement: Eq(local(var(x)), var(x)),
        proof: StepReduce {
            from: local(var(x)),
            to: var(x),
            rule: ReduceRule::LetBeta,
        },
    };
    let instance = ForallElim {
        forall_proof: Box::new(ForallIntro {
            var: y,
            ty: Int,
            body: Box::new(UseLemma {
                name: "keep".into(),
                args: vec![var(y)],
            }),
        }),
        witness: n(0),
    };
    let beta = StepReduce {
        from: local(var(y)),
        to: n(1),
        rule: ReduceRule::LetBeta,
    };
    check_module(
        vec![lemma],
        Eq(n(0), n(1)),
        Trans(Box::new(Sym(Box::new(instance))), Box::new(beta)),
    )
}

#[test]
#[ignore = "K1.2 T27 prevent capture on fresh ID exhaustion"]
fn substitution_must_avoid_capture_even_at_max_id() {
    for y in [VarId(2), VarId(u32::MAX - 1), VarId(u32::MAX)] {
        let r = capture(y);
        println!(
            "{:?} 0=1 {:?}",
            y,
            r.as_ref().map(|v| (&v[0].scope, &v[0].rules_used))
        );
        assert!(r.is_err(), "accepted 0 = 1 with binder {y:?}");
    }
}

#[test]
#[ignore = "K1.2 T26 validate enum literals before MatchSplit"]
fn match_split_must_reject_nonexistent_variants() {
    // Single has only variant 0. Neither a valid nor an invalid scrutinee may prove 0 = 1.
    for idx in [0, 1] {
        let statement = Eq(n(0), n(1));
        let proof = MatchSplit {
            scrutinee: VclTerm::Lit {
                value: VclValue::Enum {
                    id: EnumId(0),
                    variant_idx: idx,
                    payload: None,
                },
                origin: None,
            },
            arms: vec![MatchSplitArm {
                pattern: VclPattern::EnumVariant {
                    enum_id: EnumId(0),
                    variant_idx: 0,
                    payload: None,
                },
                eq_hyp_name: "h".into(),
                proof: Contradiction {
                    hyp_a: Box::new(Assume("h".into())),
                    hyp_b: Box::new(Refl(n(0))),
                    target: statement.clone(),
                },
            }],
        };
        let r = check_module(vec![], statement, proof);
        println!(
            "Enum {} 0=1 {:?}",
            idx,
            r.as_ref().map(|v| (&v[0].scope, &v[0].rules_used))
        );
        assert!(r.is_err(), "accepted 0 = 1 with variant {idx}");
    }
}

#[test]
#[ignore = "K1.2 T32 isolate path facts under pattern binders"]
fn match_binding_cannot_inherit_nonzero_from_outer_scope() {
    let x = VarId(1);
    let bin = |op, a, b| VclTerm::Binary {
        op,
        lhs: Box::new(a),
        rhs: Box::new(b),
        origin: None,
    };
    // f(x) requires x != 0. Its arm binds a new x, always 0.
    let f = VclDef {
        id: DefId(0),
        name: "f".into(),
        version: None,
        params: vec![(x, "x".into(), Int)],
        ret_ty: Int,
        requires: Some(bin(VclBinOp::Ne, var(x), n(0))),
        origin: None,
        body: VclTerm::Match {
            scrutinee: Box::new(n(0)),
            arms: vec![VclMatchArm {
                pattern: VclPattern::Bind(x),
                guard: None,
                body: bin(VclBinOp::Div, n(1), var(x)),
            }],
            origin: None,
        },
    };
    let result = admit_env(&VclEnv {
        defs: vec![f],
        ..Default::default()
    });
    if let Ok(env) = &result {
        let call = VclTerm::Call {
            callee: DefId(0),
            args: vec![n(1)],
            origin: None,
        };
        println!(
            "Admitted f(1) evaluated to {:?}",
            eval_closed(env, &call, 1000)
        );
    }
    assert!(
        result.is_err(),
        "outer x != 0 does not justify dividing by the inner x"
    );
}

fn prove(source: &str, script: &str) -> Result<Vec<UniversalCertificate>, ProveError> {
    let (sm, m) = vouch_sir::compile_single("example.vch", source);
    vouch_proof::prove_vpf(script, &m.unwrap(), &sm, 20_000).map(|(_, _, _, cs)| cs)
}

#[test]
#[ignore = "K1.2 T30 reject calls violating a literal disequality"]
fn violated_precondition_must_block_admission() {
    let src = "total fn f(x: Int) -> Int requires x != 1 { x }
             total fn g() -> Int { let unused = f(1); 7 }";
    let script = "proof_module demo for g {
        theorem seven for g::seven (): g() == 7 by { unfold g(); reduce; }
    }";
    let direct = prove(src, &script.replace("unfold g(); reduce;", "eval_eq;"));
    let symbolic = prove(src, script);
    println!("g() == 7, direct {direct:?}, symbolic {symbolic:?}");
    for result in [direct, symbolic] {
        assert!(
            matches!(
                &result,
                Err(ProveError::Admit(KernelError::UnresolvedCalleePrecondition {
                    caller, callee, ..
                })) if caller == "g" && callee == "f"
            ),
            "expected admission to reject f(1), got {result:?}"
        );
    }
}

#[test]
#[ignore = "K1.2 T31 accept provably distinct nonzero literals"]
fn different_nonzero_literals_meet_disequality() {
    let src = "total fn f(x: Int) -> Int requires x != 1 { x }
             total fn g() -> Int { let unused = f(2); 7 }";
    let script = "proof_module demo for g {
        theorem seven for g::seven (): g() == 7 by { eval_eq; }
    }";
    let certs = prove(src, script).expect("2 != 1");
    assert_eq!(certs.len(), 1);
    assert_eq!(certs[0].theorem_id, "g::seven");
}

#[test]
#[ignore = "K1.2 T33 require definedness before LetBeta"]
fn proof_let_beta_must_respect_strict_evaluation() {
    let src = "total fn seven() -> Int { 7 }";
    let script = "proof_module demo for seven {
       theorem value for seven::value (): (let x: Int = 1 / 0 in seven()) == 7
       by { reduce; unfold seven(); reduce; }
    }";
    let direct = prove(
        src,
        &script.replace("reduce; unfold seven(); reduce;", "eval_eq;"),
    );
    let symbolic = prove(src, script);
    println!("strict let, direct {direct:?}, symbolic {symbolic:?}");
    for result in [direct, symbolic] {
        assert!(
            matches!(result, Err(ProveError::Kernel(_))),
            "expected kernel rejection, got {result:?}"
        );
    }
}

// Each CLI test owns its scratch directory, including on an assertion failure.
struct Scratch(PathBuf);

impl Scratch {
    fn new(case: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "vouch-k12-{case}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) -> String {
        let file = self.0.join(name);
        fs::write(&file, text).unwrap();
        file.to_str().unwrap().to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn example(suffix: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/settlement")
        .join(suffix)
        .to_str()
        .unwrap()
        .into()
}

fn audit(source: &str, proof: &str, cert: Option<&str>) -> (i32, serde_json::Value) {
    let mut args = vec![
        "vouch",
        "--format",
        "json",
        "audit",
        "--no-cache",
        "--proof",
        proof,
    ];
    if let Some(path) = cert {
        args.extend(["--cert", path]);
    }
    args.push(source);
    let result = run_from_iter(args);
    let json = serde_json::from_str(&result.stdout)
        .unwrap_or_else(|err| panic!("invalid audit output {err}, stderr {}", result.stderr));
    (result.exit_code, json)
}

fn conservation_pending(doc: &serde_json::Value) -> bool {
    doc["unproved_universal_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|p| p["property"] == "law conservation")
}

#[test]
#[ignore = "K1.2 T28 bind law discharge to the independently generated goal"]
fn a_reflexive_theorem_with_the_same_name_cannot_discharge_conservation() {
    let tmp = Scratch::new("t28");
    let proof = tmp.write(
        "same_name.vpf",
        "proof_module settlement_conservation for settle_model {
            type Ledger = Map<u64, Int>;
            theorem conservation for settle_model::conservation (before: Ledger, txs: List<Transfer>):
                settle_model(before, txs) == settle_model(before, txs) by { refl; }
        }",
    );
    assert_conservation_pending_or_rejected(&example("v1.vch"), &proof);
}

fn assert_conservation_pending_or_rejected(source: &str, proof: &str) {
    let (code, doc) = audit(source, proof, None);
    match code {
        0 => assert!(
            conservation_pending(&doc),
            "a different proposition discharged law conservation"
        ),
        2 => assert_eq!(doc["diagnostics"][0]["code"], "E0301", "{doc}"),
        4 => assert!(doc["reason"].is_string(), "{doc}"),
        _ => panic!("unexpected audit status {code}, {doc}"),
    }
}

#[test]
#[ignore = "K1.2 T29 invalidate certificates when only the law changes"]
fn changing_only_the_law_must_reopen_the_obligation() {
    let tmp = Scratch::new("t29");
    let source = fs::read_to_string(example("v1.vch")).unwrap();
    let path = tmp.write("v1.vch", &source);
    let proof = example("proofs/conservation.vpf");
    let cert = tmp.write("original.vcert", "");
    let first = run_from_iter([
        "vouch",
        "prove",
        &path,
        "--proof",
        &proof,
        "--cert-out",
        &cert,
    ]);
    assert_eq!(first.exit_code, 0, "{}", first.stderr);
    let (code, original) = audit(&path, &proof, Some(&cert));
    assert_eq!(code, 0, "{original}");
    assert_eq!(original["verified_cert_file"], cert);
    assert!(!conservation_pending(&original));

    // Reuse the same paths and the original proof and certificate.
    let changed = source.replacen(
        "after.values().sum() == before.values().sum()",
        "after.values().sum() != before.values().sum()",
        1,
    );
    assert_ne!(changed, source);
    fs::write(&path, changed).unwrap();
    let check = run_from_iter([
        "vouch",
        "falsify",
        &path,
        "--target",
        "settle_model",
        "--domain",
        &example("small.toml"),
    ]);
    assert_eq!(check.exit_code, 1, "{}", check.stderr);
    assert!(
        check.stdout.contains("law conservation"),
        "{}",
        check.stdout
    );
    println!("{}", check.stdout);
    let (code, doc) = audit(&path, &proof, Some(&cert));
    if code == 0 {
        println!(
            "verified file {}, pending {}",
            doc["verified_cert_file"], doc["unproved_universal_obligations"]
        );
    }
    assert_eq!(code, 4, "audit must reject the stale law certificate");
    assert_conservation_pending_or_rejected(&path, &proof);
}

#[test]
#[ignore = "K1.2 T34 reject empty proof modules without reporting success"]
fn an_empty_proof_module_cannot_report_universal_success() {
    let tmp = Scratch::new("t34");
    let proof = tmp.write("empty.vpf", "proof_module demo for settle_model { }");
    let cert = tmp.0.join("empty.vcert");
    for format in ["text", "json"] {
        let out = run_from_iter([
            "vouch",
            "--format",
            format,
            "prove",
            &example("v1.vch"),
            "--proof",
            &proof,
            "--cert-out",
            cert.to_str().unwrap(),
        ]);
        assert_eq!(out.exit_code, 2, "{}", out.stdout);
        assert!(!out.stdout.contains("UniversalProved"));
        assert!(!cert.exists());
    }
}

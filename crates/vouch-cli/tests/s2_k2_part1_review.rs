//! S2.1 / K2.0 review of a2f8a35. See docs/s2-k2-part1-review.md.
//! cargo test --locked -p vouch-cli --test s2_k2_part1_review

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_codegen_rust::compile_and_run_rust_harness;

struct Case(PathBuf);

impl Case {
    fn new(src: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "vouch-s21-review-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let case = Self(dir);
        case.write("g.vch", src);
        case
    }

    fn write(&self, name: &str, src: &str) {
        fs::write(self.0.join(name), src).unwrap();
    }

    fn run(&self, args: &[&str]) -> (i32, Value) {
        let out = Command::new(env!("CARGO_BIN_EXE_vouch"))
            .current_dir(&self.0)
            .args(["--format", "json"])
            .args(args)
            .output()
            .unwrap();
        let code = out
            .status
            .code()
            .unwrap_or_else(|| panic!("abnormal exit: {out:?}"));
        let report = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
        (code, report)
    }

    fn prove(&self, proof: &str) {
        self.write("g.vpf", proof);
        let (code, report) = self.run(&[
            "prove",
            "g.vch",
            "--proof",
            "g.vpf",
            "--cert-out",
            "g.vcert",
        ]);
        assert_eq!(code, 0, "{report}");
        assert_eq!(
            report["certificates"][0]["property_kind"],
            "CheckerSoundness"
        );
    }

    fn audit_cert(&self) -> (i32, Value) {
        self.run(&[
            "audit",
            "--no-cache",
            "--show",
            "g",
            "--proof",
            "g.vpf",
            "--cert",
            "g.vcert",
            "g.vch",
        ])
    }

    fn verify_checker(&self, proof: &str) {
        self.prove(proof);
        let (code, report) = self.audit_cert();
        assert_eq!(code, 0, "{report}");
        assert_eq!(report["verified_cert_file"], "g.vcert");
        assert_eq!(
            report["runtime_checked_obligations"][0]["status"],
            "RuntimeChecked (ProvedChecker)"
        );
    }

    // A policy may be rejected before code generation. If accepted, test what a Rust
    // caller actually receives, including the observer and the externally visible state.
    fn exercise(&self, allow_rejection: bool, proof: Option<&str>, harness: &str) {
        let (code, report) = self.run(&["codegen", "g.vch", "--target", "rust", "-o", "g.rs"]);
        if allow_rejection && code == 2 {
            assert_eq!(report["diagnostics"][0]["code"], "E0216", "{report}");
            return;
        }
        assert_eq!(code, 0, "{report}");
        if let Some(proof) = proof {
            self.verify_checker(proof);
        }
        let generated = fs::read_to_string(self.0.join("g.rs")).unwrap();
        let run = compile_and_run_rust_harness(&generated, harness).unwrap();
        assert_eq!(run.exit_code, 0, "{}{}", run.stdout, run.stderr);
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const IDENTITY: &str = r#"
contract c(x: u64) -> u64
    ensures |y| x == y
pub total fn w(x: u64, y: u64) -> bool { x == y }
pub total fn fb(x: u64) -> u64 implements c { x }
@verify(witness = w, fallback = fb)
pub total fn g(x: u64) -> u64 implements c { 0u64 }
"#;

const IDENTITY_PROOF: &str = r#"
proof_module m for g {
    theorem sound for g::checker_soundness::ensures_0 (x: u64, y: u64):
        bool_true(w(x,y)) ==> (x == y)
    by {
        intro h;
        unfold w(x,y) in h;
        assume h;
    }
}
"#;

const EXPECT_FALLBACK: &str = r#"
use vouch_gen::g_checked;
use vouch_rt::{RecordingObserver, WitnessEvent::*, WitnessFailureReason::WitnessRejected};
fn main() {
    let mut observer = RecordingObserver::new();
    let result = g_checked(1, &mut observer);
    println!("{result:?} {:?}", observer.events());
    assert_eq!(result, Ok(1));
    assert!(matches!(observer.events(), [
        CandidateFailed { candidate: "g", reason: WitnessRejected, .. },
        FallbackSucceeded { candidate: "g", fallback: "fb", .. }
    ]));
}
"#;

#[test]
fn t63_wrapper_names_are_hygienic() {
    for name in [
        "__vouch_ret",
        "__vouch_observer",
        "__vouch_user___vouch_ret",
    ] {
        let src = IDENTITY.replace("fn g(x:", &format!("fn g({name}:"));
        Case::new(&src).exercise(false, Some(IDENTITY_PROOF), EXPECT_FALLBACK);
    }
}

#[test]
fn t64_checker_dependencies_match_their_proved_definitions() {
    let inner = r#"
        contract inner(x: u64, y: u64) -> bool
            ensures |b| b
        pub total fn want_true(x: u64, y: u64, b: bool) -> bool { b }
        pub total fn yes(x: u64, y: u64) -> bool implements inner { true }
        @verify(witness = want_true, fallback = yes)
        pub total fn eq(x: u64, y: u64) -> bool implements inner { x == y }
    "#;
    let src = format!("{inner}{}", IDENTITY.replace("{ x == y }", "{ eq(x, y) }"));
    let proof = IDENTITY_PROOF.replace("assume h;", "unfold eq(x,y) in h; assume h;");
    Case::new(&src).exercise(true, Some(&proof), EXPECT_FALLBACK);
}

#[test]
fn t65_returned_fallback_obeys_public_adapter() {
    let src = r#"
        pub enum Status { Ok, Reject }
        pub enum Outcome { Publish(u64), No }
        contract c(x: u64) -> Outcome
            ensures |y| y == Outcome::Publish(1u64)
        pub total fn w(x: u64, y: Outcome) -> bool { y == Outcome::Publish(1u64) }
        pub total fn fb(inout x: u64) -> Status
            implements c(old(x)) via |s| {
                Status::Ok => Outcome::No,
                Status::Reject => Outcome::Publish(x),
            }
        { x = 1u64; Status::Reject }
        @verify(witness = w, fallback = fb)
        pub total fn g(inout x: u64) -> Status
            implements c(old(x)) via |s| {
                Status::Ok => Outcome::Publish(x),
                Status::Reject => Outcome::No,
            }
        { Status::Reject }
    "#;
    let proof = IDENTITY_PROOF
        .replace("y: u64", "y: Outcome")
        .replace("(x == y)", "(y == Outcome::Publish(1u64))");
    Case::new(src).exercise(
        false,
        Some(&proof),
        r#"
        use vouch_gen::g_checked;
        use vouch_rt::{RecordingObserver, WitnessEvent::*};
        fn main() {
            let mut x = 0;
            let mut obs = RecordingObserver::new();
            let result = g_checked(&mut x, &mut obs);
            println!("{result:?} x={x} {:?}", obs.events());
            assert!(result.is_err());
            assert_eq!(x, 0);
            assert!(matches!(obs.events(), [
                CandidateFailed { reason: vouch_rt::WitnessFailureReason::WitnessRejected, .. },
                FallbackFailed { reason: vouch_rt::WitnessFailureReason::AdapterOkFailed, .. }
            ]));
        }
    "#,
    );
    // Reordered arms can be different in VIR but agree for the published result.
    let compatible = src
        .replace("Status::Ok => Outcome::No", "Status::Reject => Outcome::No")
        .replace(
            "Status::Reject => Outcome::Publish(x)",
            "Status::Ok => Outcome::Publish(x)",
        )
        .replace("x = 1u64; Status::Reject", "x = 1u64; Status::Ok");
    Case::new(&compatible).exercise(
        false,
        Some(&proof),
        r#"
        use vouch_gen::{g_checked, Status};
        use vouch_rt::{RecordingObserver, WitnessEvent::*};
        fn main() {
            let mut x = 0;
            let mut obs = RecordingObserver::new();
            assert!(matches!(g_checked(&mut x, &mut obs), Ok(Status::Ok)));
            assert_eq!(x, 1);
            assert!(matches!(obs.events(), [CandidateFailed {..}, FallbackSucceeded {..}]));
        }
    "#,
    );
}

#[test]
fn t66_fallback_calling_the_candidate_is_a_cycle() {
    let src = IDENTITY.replace("implements c { x }", "implements c { g(x) }");
    // Avoid executing the recursive Rust program in the test suite.
    let (code, report) =
        Case::new(&src).run(&["codegen", "g.vch", "--target", "rust", "-o", "g.rs"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["diagnostics"][0]["code"], "E0216", "{report}");
}

#[test]
fn t67_partial_witness_cannot_panic_before_fallback() {
    let src = IDENTITY.replace(
        "{ x == y }",
        "requires y != 0u64 { y / y == 1u64 && x == y }",
    );
    Case::new(&src).exercise(true, None, EXPECT_FALLBACK);
}

#[test]
fn t68_show_checks_legacy_version_even_without_proof() {
    let case = Case::new(IDENTITY);
    case.prove(IDENTITY_PROOF);
    let (code, report) = case.run(&["audit", "--show", "g", "--cert", "g.vcert", "g.vch"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["diagnostics"][0]["code"], "E0001");
    let mut certs: Value =
        serde_json::from_str(&fs::read_to_string(case.0.join("g.vcert")).unwrap()).unwrap();
    for version in ["vcl-k1-v2", "vcl-k1-v1"] {
        certs[0]["vcl_version"] = version.into();
        case.write("g.vcert", &certs.to_string());
        let (with_proof, report) = case.audit_cert();
        assert_eq!(with_proof, 4, "{report}");
        let (code, report) = case.run(&[
            "audit",
            "--no-cache",
            "--show",
            "g",
            "--cert",
            "g.vcert",
            "g.vch",
        ]);
        assert_eq!(
            code, 4,
            "ignored {version}, verified_cert_file={}",
            report["verified_cert_file"]
        );
        assert!(
            report["reason"].as_str().unwrap().contains(version),
            "{report}"
        );
    }
}

#[test]
fn t69_old_cert_must_be_bound_to_verify_policy() {
    let src = format!("{IDENTITY}\npub total fn other(x: u64) -> u64 implements c {{ 2u64 }}");
    let case = Case::new(&src);
    case.verify_checker(IDENTITY_PROOF);
    case.write("g.vch", &format!("// new location\n{src}"));
    let (code, report) = case.audit_cert();
    assert_eq!(code, 0, "{report}");
    case.write(
        "g.vch",
        &src.replace("implements c { x }", "implements c { 2u64 }"),
    );
    let (code, report) = case.audit_cert();
    assert_eq!(code, 4, "changed fallback body: {report}");
    case.write("g.vch", &src.replace("fallback = fb", "fallback = other"));
    let (code, report) = case.audit_cert();
    assert_eq!(
        code, 4,
        "stale cert accepted with policy {}",
        report["verify_policy"]
    );
}

#[test]
fn t70_unfinished_predicate_is_not_a_counterexample() {
    let src = r#"
        @nondet contract c(x: u64) -> u64
        pub total fn g(x: u64) -> u64 implements c { x }
        decision DEC_X for c@v1 {
            input: (1u64),
            expect_where: |y| y == 1u64 && [1,2,3,4,5,6,7,8,9,10].sum() == 55,
            rationale: "exercise predicate evaluation with two fuel budgets",
        }
    "#;
    let case = Case::new(src);
    let (code, report) = case.run(&[
        "check", "g.vch", "--target", "g", "--kernel", "--fuel", "10",
    ]);
    assert_eq!(code, 3, "{report}");
    assert_eq!(report["finding"], "BudgetExhausted");
    assert!(report["failure"].is_null(), "{report}");
    for command in ["check", "falsify"] {
        let run = |fuel: &str| case.run(&[command, "g.vch", "--target", "g", "--fuel", fuel]);
        let (high, report) = run("100");
        assert_eq!(high, 0, "{report}");
        let (low, report) = run("10");
        assert_eq!(low, 3, "{command}: {report}");
        assert_eq!(report["finding"], "BudgetExhausted");
        assert!(
            report["failure"].is_null()
                && report["check"]["failure"].is_null()
                && report["shrink"].is_null(),
            "{report}"
        );
    }
    // Save a real mismatch from an older candidate. After fixing the candidate,
    // replay can still run out of fuel in the second half of the predicate.
    case.write(
        "g.vch",
        &src.replace("implements c { x }", "implements c { 0u64 }"),
    );
    let corpus = "cases.vcases.json";
    let (code, report) = case.run(&["falsify", "g.vch", "--target", "g", "--corpus", corpus]);
    assert_eq!(code, 1, "{report}");
    assert_eq!(report["check"]["failure"]["kind"], "DecisionMismatch");
    case.write("g.vch", src);
    let (code, report) = case.run(&[
        "check", "g.vch", "--target", "g", "--corpus", corpus, "--fuel", "10",
    ]);
    assert_eq!(code, 3, "{report}");
    assert_eq!(report["corpus_replayed"], 1);
    assert_eq!(report["finding"], "BudgetExhausted");
    assert!(report["failure"].is_null());
}

#[test]
fn t71_checker_obligations_identify_the_source_property_kind() {
    let src = format!("{IDENTITY}\nlaw ensures_0(x: u64) for c {{ c(x) == 0u64 }}");
    let case = Case::new(&src);
    let (code, audit) = case.run(&["audit", "--no-cache", "--show", "g", "g.vch"]);
    assert_eq!(code, 0, "{audit}");
    let rows = audit["runtime_checked_obligations"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    assert_ne!(
        rows[0]["checker_soundness_obligation"],
        rows[1]["checker_soundness_obligation"]
    );
    case.prove(IDENTITY_PROOF);
    // When the goals coincide, replay must still credit just the selected property.
    case.write("g.vch", &src.replace("c(x) == 0u64", "x == c(x)"));
    for property in ["ensures_0", "law::ensures_0"] {
        case.prove(&IDENTITY_PROOF.replace("ensures_0", property));
        let (code, report) = case.audit_cert();
        assert_eq!(code, 0, "{report}");
        let proved: Vec<_> = report["runtime_checked_obligations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["status"] == "RuntimeChecked (ProvedChecker)")
            .map(|r| r["property"].as_str().unwrap())
            .collect();
        assert_eq!(proved, [property]);
    }
}

#[test]
fn t72_specs_cannot_import_verify_dependencies_from_src() {
    let case = Case::new(IDENTITY);
    for dir in ["specs", "src"] {
        fs::create_dir(case.0.join(dir)).unwrap();
    }
    case.write(
        "specs/contract.vch",
        r#"
        contract c(x: u64) -> u64
            ensures |y| x == y
        @verify(witness = w, fallback = fb)
        pub total fn g(x: u64) -> u64 implements c { 0u64 }
    "#,
    );
    case.write(
        "src/deps.vch",
        r#"
        pub total fn w(x: u64, y: u64) -> bool { x == y }
        pub total fn fb(x: u64) -> u64 implements c { x }
    "#,
    );
    let (code, report) = case.run(&[
        "codegen",
        "specs/contract.vch",
        "src/deps.vch",
        "--target",
        "rust",
        "-o",
        "g.rs",
    ]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["diagnostics"][0]["code"], "E0216", "{report}");
}

#[test]
fn t73_plain_checker_rejects_zero_and_returns_valid_fallback() {
    Case::new(IDENTITY).exercise(false, Some(IDENTITY_PROOF), EXPECT_FALLBACK);
}

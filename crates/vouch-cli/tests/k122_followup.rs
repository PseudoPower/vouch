//! Follow-up review of db7fb3e. Run all cases with
//! cargo test --locked -p vouch-cli --test k122_followup -- --include-ignored --nocapture
//! T45–T48 express the expected behavior after fixes. See docs/k1.2.2-followup-review.md.

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

use serde_json::Value;
use vouch_explore::{SirValue, evaluate_function};
use vouch_kernel::{VclTerm, VclValue, admit_env, check_eval_eq, check_proof, eval_closed};
use vouch_lower::{lower_decision_goal, lower_decision_goal_for_env, lower_function_env};
use vouch_sir::compile_single;

struct Case(PathBuf);

impl Case {
    fn new(name: &str, src: &str) -> Self {
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("vouch-{name}-{}-{stamp}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let case = Self(path);
        fs::write(case.0.join("g.vch"), src).unwrap();
        case
    }

    // Keep the CLI's main stack separate from the test runner's stack.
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
            .unwrap_or_else(|| panic!("abnormal exit: {out:?}"));
        let report = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
        (code, report)
    }

    fn audit(&self) -> (i32, Value) {
        self.json(&["audit", "--no-cache", "--show", "g", "g.vch"])
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// A module may contain functions outside g's dependency graph. g is FnId(0).
// With 99 unrelated definitions, expected is FnId(100), the old DEC allocator's first choice.
fn decision(padding: usize, increment: i32) -> String {
    let mut src = String::from(
        "contract demo(xs: List<Int>) -> Int\ntotal fn g(xs: List<Int>) -> Int implements demo { xs.sum() }\n",
    );
    for i in 0..padding {
        src.push_str(&format!("total fn pad{i}(v: Int) -> Int {{ v }}\n"));
    }
    src.push_str(&format!(
        r#"
        total fn expected(x: Int) -> Int {{ x + {increment} }}
        decision DEC_G for demo@v1 {{
            input: ([1].map(|i| i + 2)),
            expect: expected(1),
            rationale: "compare the mapped input to an independent function",
        }}
    "#
    ));
    src
}

#[test]
#[ignore = "a DEC-only callback can take the DefId of the function used by expect"]
fn t45_dec_closure_must_not_replace_the_expected_function() {
    let case = Case::new("t45", &decision(99, 3));
    let (code, sir) = case.json(&["check", "g.vch", "--target", "g"]);
    assert_eq!(code, 1, "{sir}");
    assert_eq!(sir["failure"]["kind"], "DecisionMismatch");
    assert_eq!(sir["failure"]["actual_output"], 3);
    assert_eq!(sir["failure"]["expected_output"], 4);

    // A different DEC may already have consumed the first-failure slot in the SIR report.
    // Even a Falsified command result must not carry a certificate for the second false DEC.
    let multi = decision(99, 3).replace(
        "decision DEC_G",
        r#"decision DEC_FIRST for demo@v1 {
            input: ([1]), expect: 2, rationale: "fails first",
        }
        decision DEC_G"#,
    );
    let mut failures = Vec::new();
    for (name, input) in [
        ("single", case),
        ("multiple", Case::new("t45-multi", &multi)),
    ] {
        let (dual, check) = input.json(&["check", "g.vch", "--target", "g", "--kernel"]);
        let (audit, report) = input.audit();
        let goals = &report["closed_goals"];
        let status = goals
            .as_array()
            .and_then(|entries| entries.iter().find(|entry| entry["decision"] == "DEC_G"))
            .map(|entry| &entry["status"]);
        let certs = &check["kernel_certificates"];
        let check_rejected =
            matches!(dual, 1 | 2 | 4) && certs.as_array().is_none_or(Vec::is_empty);
        let audit_rejected =
            matches!(audit, 2 | 4) || (audit == 0 && status.is_some_and(|s| s == "Failed"));
        if !check_rejected || !audit_rejected || status.is_some_and(|s| s == "ProvedClosedEvalEq") {
            failures.push(format!(
                "{name}: SIR 3 != 4, check --kernel exit={dual} certs={certs} verified={}, audit exit={audit} goals={goals}",
                check["decision_verifications"]
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
#[ignore = "a helper referenced only by a DEC is missing from the admitted environment"]
fn t46_dec_only_helper_is_resolved_without_a_collision() {
    let case = Case::new("t46", &decision(0, 2));
    let (code, sir) = case.json(&["check", "g.vch", "--target", "g"]);
    assert_eq!(code, 0, "{sir}");
    assert_eq!(sir["decisions_checked"], 1);
    let (dual, check) = case.json(&["check", "g.vch", "--target", "g", "--kernel"]);
    let (audit, report) = case.audit();
    assert_eq!(
        (dual, audit),
        (0, 0),
        "check={check}, audit goals={}",
        report["closed_goals"]
    );
    assert_eq!(report["closed_goals"][0]["status"], "ProvedClosedEvalEq");
    assert_eq!(report["closed_goals"][0]["canonical_value"], "3");
}

#[test]
#[ignore = "check_eval_eq checks direct RHS calls but misses the target inside a lifted callback"]
fn t47_dec_expect_must_not_depend_on_the_target_through_map() {
    for rhs in ["g(1)", "[1].map(|i| g(i)).sum()"] {
        let case = Case::new(
            "t47",
            &format!(
                r#"
            contract demo(x: Int) -> Int
            total fn g(x: Int) -> Int implements demo {{ x + 3 }}
            decision DEC_G for demo@v1 {{
                input: (1), expect: {rhs}, rationale: "self reference",
            }}
        "#
            ),
        );
        let (dual, check) = case.json(&["check", "g.vch", "--target", "g", "--kernel"]);
        let (audit, report) = case.audit();
        let status = &report["closed_goals"][0]["status"];
        assert!(
            matches!(dual, 2 | 4)
                && check["kernel_certificates"]
                    .as_array()
                    .is_none_or(Vec::is_empty)
                && (matches!(audit, 2 | 4) || (audit == 0 && status == "Failed"))
                && status != "ProvedClosedEvalEq",
            "expect={rhs}, check --kernel exit={dual} certs={}, audit exit={audit} goals={}",
            check["kernel_certificates"],
            report["closed_goals"]
        );
    }
}

#[test]
#[ignore = "long Let and Match chains still overflow during admission on macOS arm64 debug"]
fn t48_flat_list_with_computed_prefix_or_many_returning_elements() {
    let branch = "if x == 0u64 { return 7; } else { 2 }";
    let mut failed = vec![];
    for (name, entry) in [
        ("literal", "1"),
        ("computed", "1 + 1"),
        ("branches", branch),
    ] {
        let prefix = vec![entry; 1023].join(", ");
        let src = format!("total fn g(x: u64) -> Int {{ let l = [{prefix}, {branch}]; l.len() }}");
        let case = Case::new("t48", &src);
        fs::write(
            case.0.join("g.vpf"),
            r#"
            proof_module p for g {
                theorem early for g::early (): g(0u64) == 7 by { eval_eq; }
                theorem normal for g::normal (): g(1u64) == 1024 by { eval_eq; }
            }
        "#,
        )
        .unwrap();
        let out = case.run(&["prove", "g.vch", "--proof", "g.vpf"]);
        if !out.status.success() {
            failed.push(format!("{name}: {out:?}"));
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn t49_local_guard_write_and_returning_call_arguments_agree_with_sir() {
    let (sm, module) = compile_single(
        "control.vch",
        r#"
        total fn bump(inout y: Int) -> bool { y = y + 1; true }
        total fn update(a: Int, inout b: Int, c: Int) -> Int {
            b = b + 10;
            a * 100 + b * 10 + c
        }
        total fn g(x: u64) -> Int {
            let mut s: Int = 7;
            let mut b: Int = 2;
            let r = update(
                if x == 0u64 { return s; } else { s = 2; 3 },
                inout b,
                if x == 1u64 { return s; } else { 4 }
            );
            match x {
                _ if { let mut s = 12; bump(inout s) && s == 13 } => r + b + s,
                _ => 0,
            }
        }
    "#,
    );
    let module = module.unwrap();
    let g = module.find_function("g").unwrap();
    let low = lower_function_env(&module, &sm, g.id).unwrap();
    let adm = admit_env(&low.env).unwrap();
    for (x, expected) in [(0, 7), (1, 2), (2, 438)] {
        let sir = evaluate_function(&module, g.id, &[SirValue::U64(x)], 20_000)
            .unwrap()
            .0;
        let call = VclTerm::Call {
            callee: low.target_def,
            args: vec![VclTerm::u64_lit(x)],
            origin: None,
        };
        let vcl = eval_closed(&adm, &call, 20_000).unwrap().0;
        assert_eq!(sir, SirValue::Int(expected.into()), "x={x}");
        assert_eq!(vcl, VclValue::Int(expected.into()), "x={x}");
    }
}

#[test]
fn t50_dec_closures_keep_the_original_target_lifted_reference() {
    let (sm, m) = compile_single(
        "order.vch",
        r#"
        contract demo(xs: List<Int>) -> List<Int>
        total fn g(xs: List<Int>) -> List<Int> implements demo { xs.map(|x| x + 1) }
        decision DEC_G for demo@v1 {
            input: ([1].map(|i| i + 2)), expect: [0].map(|v| v + 4),
            rationale: "closures in both input and expectation",
        }
    "#,
    );
    let m = m.unwrap();
    let f = m.find_function("g").unwrap();
    for full in [false, true] {
        let mut low = lower_function_env(&m, &sm, f.id).unwrap();
        let original = low.lifted_by_kind.clone();
        let goal = if full {
            lower_decision_goal_for_env(&m, &sm, f, &m.decisions[0], &mut low).unwrap()
        } else {
            lower_decision_goal(&m, &sm, f, &m.decisions[0], &mut low.env).unwrap()
        };
        let adm = admit_env(&low.env).unwrap();
        check_eval_eq(&adm, &goal, 1_000).unwrap();
        assert_eq!(low.lifted_by_kind, original);
        let script = "proof_module p for g { theorem first for g::first (): @lifted(map,0)(0) == 1 by { eval_eq; } }";
        let proof = vouch_proof::compile_vpf(script, &m, &low, &adm).unwrap();
        check_proof(&adm, &proof.proof_module, 1_000).unwrap();
    }
}

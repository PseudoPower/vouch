#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use num_bigint::BigInt;

use vouch_explore::{
    CheckFinding, CorpusCase, CrossProbeFinding, InputDomainSpec, OutputDomainSpec, ProbeFinding,
    ScalarDomain, SearchBudget, ShrinkBudget, SirValue, check_candidate,
    check_candidate_with_corpus, diff_contracts, falsify_candidate, probe_contract,
    probe_contract_cross_laws, shrink_counterexample,
};
use vouch_sir::{SIR_VERSION, compile_single};
use vouch_smt::{SolverBackend, SolverBudget};

const PLAN_SAMPLE_VCH: &str = r#"
pub type Ledger = Map<u64, Int>
pub struct Transfer { from: u64, to: u64, amount: Int }

pub total fn nonnegative(l: Ledger) -> bool {
    forall (_, b) in l: b >= 0
}

pub total fn executes_to(before: Ledger, steps: List<Transfer>, target: Ledger) -> bool {
    let mut cur = before;
    for t in steps {
        if t.amount <= 0 || t.from == t.to {
            return false;
        }
        match (cur.get(t.from), cur.get(t.to)) {
            (Some(fb), Some(tb)) if fb >= t.amount => {
                cur.set(t.from, fb - t.amount);
                cur.set(t.to, tb + t.amount);
            }
            _ => return false,
        }
    }
    cur == target
}

pub total fn plan_witness(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool {
    executes_to(before, steps, target)
}

@nondet
contract plan@v1(before: Ledger, target: Ledger) -> List<Transfer>
    requires nonnegative(before)
    requires nonnegative(target)
    requires before.values().sum() == target.values().sum()
    ensures |steps| executes_to(before, steps, target)

decision DEC_PLAN_001 for plan@v1 {
    input: (
        Ledger { 1: 100, 2: 50, 3: 0, 4: 0 },
        Ledger { 1: 0, 2: 0, 3: 80, 4: 70 },
    ),
    expect_where: |steps| executes_to(
        Ledger { 1: 100, 2: 50, 3: 0, 4: 0 },
        steps,
        Ledger { 1: 0, 2: 0, 3: 80, 4: 70 },
    ) && steps.len() <= 3,
    rationale: "multi-solution plan allows any valid sequence of at most 3 transfers",
}

pub total fn plan_canonical(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{
    let mut cur = before;
    let mut steps: List<Transfer> = [];
    for p in before.keys() {
        for r in before.keys() {
            if p != r {
                match (cur.get(p), target.get(p), cur.get(r), target.get(r)) {
                    (Some(cp), Some(tp), Some(cr), Some(tr)) => {
                        let surplus = cp - tp;
                        let deficit = tr - cr;
                        if surplus > 0 && deficit > 0 {
                            let amt = if surplus < deficit { surplus } else { deficit };
                            cur.set(p, cp - amt);
                            cur.set(r, cr + amt);
                            steps.push(Transfer { from: p, to: r, amount: amt });
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    steps
}

pub total fn plan_alt(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{
    // Reverse receiver pairing order: satisfies highest-id receivers first.
    let mut rev_keys: List<u64> = [];
    for k in before.keys() {
        rev_keys = [k] ++ rev_keys;
    }
    let mut cur = before;
    let mut steps: List<Transfer> = [];
    for p in before.keys() {
        for r in rev_keys {
            if p != r {
                match (cur.get(p), target.get(p), cur.get(r), target.get(r)) {
                    (Some(cp), Some(tp), Some(cr), Some(tr)) => {
                        let surplus = cp - tp;
                        let deficit = tr - cr;
                        if surplus > 0 && deficit > 0 {
                            let amt = if surplus < deficit { surplus } else { deficit };
                            cur.set(p, cp - amt);
                            cur.set(r, cr + amt);
                            steps.push(Transfer { from: p, to: r, amount: amt });
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    steps
}

@verify(witness = plan_witness, fallback = plan_canonical)
pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{
    // Produces a net-equivalent transfer list that overdrafts account 1 on step 2!
    let mut steps: List<Transfer> = [];
    match (before.get(1), before.get(2), target.get(3), target.get(4)) {
        (Some(100), Some(50), Some(80), Some(70)) => {
            steps.push(Transfer { from: 1, to: 3, amount: 80 });
            steps.push(Transfer { from: 1, to: 4, amount: 21 });
            steps.push(Transfer { from: 2, to: 4, amount: 49 });
            steps.push(Transfer { from: 2, to: 1, amount: 1 });
            steps
        }
        _ => plan_canonical(before, target),
    }
}
"#;

#[test]
fn test_s2_expect_where_nondet_multi_solution_and_overdraft_rejection() {
    assert_eq!(SIR_VERSION, "sir-s2-v1");

    let (_sm, res) = compile_single("plan_sample.vch", PLAN_SAMPLE_VCH);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

    let canonical = module.find_function("plan_canonical").unwrap();
    let alt = module.find_function("plan_alt").unwrap();
    let buggy = module.find_function("plan_buggy_overdraft").unwrap();

    // 1. Both `plan_canonical` and `plan_alt` pass `expect_where` on DEC_PLAN_001 despite
    //    returning two genuinely distinct valid transfer lists.
    let rep_can = check_candidate(&module, canonical, None, None, &[], SearchBudget::default());
    assert_eq!(rep_can.finding, CheckFinding::BoundedPassed);
    assert_eq!(rep_can.decisions_checked, 1);

    let rep_alt = check_candidate(&module, alt, None, None, &[], SearchBudget::default());
    assert_eq!(rep_alt.finding, CheckFinding::BoundedPassed);
    assert_eq!(rep_alt.decisions_checked, 1);

    let dec = &module.decisions[0];
    let empty = BTreeMap::new();
    let dec_inputs: Vec<SirValue> = dec
        .inputs
        .iter()
        .map(|e| {
            vouch_explore::evaluate_expr_with_locals(&module, e, &empty, 20_000, None).unwrap()
        })
        .collect();
    let out_can =
        vouch_explore::evaluate_function(&module, canonical.id, &dec_inputs, 20_000).unwrap();
    let out_alt = vouch_explore::evaluate_function(&module, alt.id, &dec_inputs, 20_000).unwrap();
    assert_ne!(
        out_can, out_alt,
        "plan_canonical and plan_alt must produce distinct valid solutions on DEC_PLAN_001"
    );

    // 2. `plan_buggy_overdraft` is rejected with `DecisionMismatch` ("decision DEC_PLAN_001").
    let rep_buggy = check_candidate(&module, buggy, None, None, &[], SearchBudget::default());
    assert_eq!(rep_buggy.finding, CheckFinding::Falsified);
    let fail = rep_buggy.failure.expect("expected failure detail");
    assert_eq!(fail.kind, "DecisionMismatch");
    assert_eq!(fail.condition, "decision DEC_PLAN_001");
    assert!(fail.expected_output.is_none());
    assert!(fail.actual_output.is_some());

    // 3. Falsify + shrink + corpus replay preserve `DecisionMismatch` identity on `expect_where`.
    let falsify_rep = falsify_candidate(
        &module,
        buggy,
        None,
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(falsify_rep.finding, CheckFinding::Falsified);
    let sh = falsify_rep.shrink.as_ref().expect("expected shrink report");
    assert_eq!(sh.final_failure.kind, "DecisionMismatch");
    assert_eq!(sh.final_failure.condition, "decision DEC_PLAN_001");

    let corpus_case = CorpusCase::from_shrink_report(
        &falsify_rep.target,
        falsify_rep.contract.clone(),
        falsify_rep.contract_digest.clone(),
        sh,
    );
    let replay_rep = check_candidate_with_corpus(
        &module,
        buggy,
        None,
        None,
        &[],
        &[corpus_case],
        SearchBudget::default(),
    );
    assert_eq!(replay_rep.finding, CheckFinding::Falsified);
    assert_eq!(replay_rep.corpus_replayed, 1);
    let replay_fail = replay_rep.failure.expect("expected replay failure");
    assert_eq!(replay_fail.kind, "DecisionMismatch");
    assert_eq!(replay_fail.condition, "decision DEC_PLAN_001");
}

#[test]
fn test_s2_expect_where_probe_nondet_shrink_eval_error_and_via() {
    // 1. `probe_contract` + `probe_contract_cross_laws` on `@nondet` contract with `expect_where`:
    //    multiple valid outputs are allowed and filtered by `expect_where`.
    let src = r#"
@nondet
contract pick_even(x: Int) -> Int
    requires x >= 0
    ensures |y| y >= x

decision DEC_PICK_0 for pick_even@v1 {
    input: (0),
    expect_where: |y| y % 2 == 0 && y >= 2,
    rationale: "at x=0 allow any even output >= 2 (e.g. 2 or 4)",
}

pub total fn pick_two(x: Int) -> Int implements pick_even {
    if x == 0 { 2 } else { x }
}

pub total fn pick_four(x: Int) -> Int implements pick_even {
    if x == 0 { 4 } else { x + 1 }
}

pub total fn pick_bad_odd(x: Int) -> Int implements pick_even {
    if x >= 10 { x - 1 } else if x == 0 { 3 } else { x }
}
"#;
    let (_sm, res) = compile_single("nondet_pick.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let contract = module.find_contract("pick_even").unwrap();

    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(1), "0..=1").unwrap(),
        )],
    };
    let out_dom = OutputDomainSpec::Scalar(
        ScalarDomain::int_range(BigInt::from(0), BigInt::from(4), "0..=4").unwrap(),
    );

    let probe_rep = probe_contract(
        &module,
        contract,
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );
    assert_eq!(
        probe_rep.finding,
        ProbeFinding::BoundedFeasibleNondet,
        "@nondet with multiple valid expect_where outputs must not report Ambiguous"
    );
    // At x = 0, only y in {2, 4} satisfy `expect_where: |y| y % 2 == 0 && y >= 2`.
    assert_eq!(
        probe_rep.witnesses,
        vec![
            SirValue::Int(BigInt::from(2)),
            SirValue::Int(BigInt::from(4))
        ]
    );

    // Cross-law probe also filters allowed outputs using `expect_where` and never treats
    // multiple valid outputs on `@nondet` as an ambiguity failure!
    let cross_rep = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom,
        &out_dom,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(
        cross_rep.finding,
        CrossProbeFinding::BoundedGlobalFeasibleNondet
    );
    assert_eq!(cross_rep.finding.exit_code(), 0);
    // At x = 0 (first entry in both tables), `expect_where` restricts output strictly to {2, 4}.
    let allowed_at_0 = [
        SirValue::Int(BigInt::from(2)),
        SirValue::Int(BigInt::from(4)),
    ];
    assert!(allowed_at_0.contains(&cross_rep.table_a[0].output));
    assert!(allowed_at_0.contains(&cross_rep.table_b[0].output));

    // Also probe on singleton x=0..=0 so witnesses are strictly {2, 4}.
    let in_dom_zero = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(0), BigInt::from(0), "0..=0").unwrap(),
        )],
    };
    let cross_zero = probe_contract_cross_laws(
        &module,
        contract,
        &in_dom_zero,
        &out_dom,
        &SolverBackend::Cdcl,
        false,
        SearchBudget::default(),
        SolverBudget::default(),
    );
    assert_eq!(
        cross_zero.finding,
        CrossProbeFinding::BoundedGlobalFeasibleNondet
    );
    assert_eq!(cross_zero.witnesses.len(), 2);
    assert!(
        cross_zero
            .witnesses
            .iter()
            .all(|v| allowed_at_0.contains(v))
    );

    // Both distinct candidates pass check_candidate!
    let f2 = module.find_function("pick_two").unwrap();
    let f4 = module.find_function("pick_four").unwrap();
    let fbad = module.find_function("pick_bad_odd").unwrap();
    assert_eq!(
        check_candidate(
            &module,
            f2,
            Some(&in_dom),
            None,
            &[],
            SearchBudget::default()
        )
        .finding,
        CheckFinding::BoundedPassed
    );
    assert_eq!(
        check_candidate(
            &module,
            f4,
            Some(&in_dom),
            None,
            &[],
            SearchBudget::default()
        )
        .finding,
        CheckFinding::BoundedPassed
    );

    // Shrinking a failing `ensures` input on `pick_bad_odd` shrinks `x = 100` down to `x = 10`,
    // while `DEC_PICK_0` fails with `DecisionMismatch` ("decision DEC_PICK_0").
    let dec_fail_rep = check_candidate(&module, fbad, None, None, &[], SearchBudget::default());
    assert_eq!(dec_fail_rep.finding, CheckFinding::Falsified);
    let dec_fail = dec_fail_rep.failure.unwrap();
    assert_eq!(dec_fail.kind, "DecisionMismatch");
    assert_eq!(dec_fail.condition, "decision DEC_PICK_0");

    let shrunk_dec = shrink_counterexample(&module, fbad, &dec_fail, ShrinkBudget::default());
    assert_eq!(shrunk_dec.final_failure.kind, "DecisionMismatch");
    assert_eq!(shrunk_dec.final_failure.condition, "decision DEC_PICK_0");

    // 2. Eval error inside `expect_where` predicate (e.g., division by zero on candidate output 0)
    //    must also record `DecisionMismatch` with `condition == "decision DEC_DIV"`.
    let div_src = r#"
@nondet
contract nonzero_out(x: Int) -> Int

decision DEC_DIV for nonzero_out@v1 {
    input: (5),
    expect_where: |y| (10 / y) > 0,
    rationale: "predicate triggers div-by-zero when candidate returns 0",
}

pub total fn returns_zero(x: Int) -> Int implements nonzero_out { 0 }
"#;
    let (_sm2, res2) = compile_single("div_where.vch", div_src);
    let mod2 = res2.unwrap();
    let fz = mod2.find_function("returns_zero").unwrap();
    let div_rep = check_candidate(&mod2, fz, None, None, &[], SearchBudget::default());
    assert_eq!(div_rep.finding, CheckFinding::Falsified);
    let div_fail = div_rep.failure.unwrap();
    assert_eq!(div_fail.kind, "DecisionMismatch");
    assert_eq!(div_fail.condition, "decision DEC_DIV");

    // 3. `expect_where` on `via` candidate: passes when adapter_ok && pred(obs_y),
    //    fails with `AdapterOkViolated` on dirty rollback, fails with `DecisionMismatch` on bad obs.
    let via_src = r#"
pub enum Raw { Ok, Fail }
pub enum Out { Val(Int), Err }

@nondet
contract bump(x: Int) -> Out

decision DEC_BUMP for bump@v1 {
    input: (10),
    expect_where: |o| match o {
        Out::Val(v) => v >= 11 && v <= 15,
        Out::Err => false,
    },
    rationale: "any committed value in 11..=15 passes",
}

pub total fn bump_ok(inout x: Int) -> Raw
    implements bump(old(x)) via |r| {
        Raw::Ok => Out::Val(x),
        Raw::Fail => Out::Err,
    }
{
    x = x + 2;
    Raw::Ok
}

pub total fn bump_dirty_fail(inout x: Int) -> Raw
    implements bump(old(x)) via |r| {
        Raw::Ok => Out::Val(x),
        Raw::Fail => Out::Err,
    }
{
    x = x + 2;
    Raw::Fail
}

pub total fn bump_out_of_range(inout x: Int) -> Raw
    implements bump(old(x)) via |r| {
        Raw::Ok => Out::Val(x),
        Raw::Fail => Out::Err,
    }
{
    x = x + 100;
    Raw::Ok
}
"#;
    let (_sm3, res3) = compile_single("via_where.vch", via_src);
    let mod3 = res3.unwrap();
    assert_eq!(
        check_candidate(
            &mod3,
            mod3.find_function("bump_ok").unwrap(),
            None,
            None,
            &[],
            SearchBudget::default()
        )
        .finding,
        CheckFinding::BoundedPassed
    );
    let dirty_fail = check_candidate(
        &mod3,
        mod3.find_function("bump_dirty_fail").unwrap(),
        None,
        None,
        &[],
        SearchBudget::default(),
    )
    .failure
    .unwrap();
    assert_eq!(dirty_fail.kind, "AdapterOkViolated");

    let range_fail = check_candidate(
        &mod3,
        mod3.find_function("bump_out_of_range").unwrap(),
        None,
        None,
        &[],
        SearchBudget::default(),
    )
    .failure
    .unwrap();
    assert_eq!(range_fail.kind, "DecisionMismatch");
    assert_eq!(range_fail.condition, "decision DEC_BUMP");

    // 4. `diff_contracts` handles `expect_where` tightening (refinement).
    let tight_src = src.replace("y >= 2", "y == 2");
    let (_sm4, res4) = compile_single("nondet_pick_tight.vch", tight_src);
    let mod_tight = res4.unwrap();
    let diff_rep = diff_contracts(
        &module,
        module.find_contract("pick_even").unwrap(),
        &mod_tight,
        mod_tight.find_contract("pick_even").unwrap(),
        &in_dom,
        &out_dom,
        SearchBudget::default(),
    );
    assert_eq!(
        diff_rep.finding,
        vouch_explore::ContractDiffFinding::RefinementInDomain
    );
    assert!(
        diff_rep
            .removed_behaviors
            .iter()
            .any(|w| w.output == SirValue::Int(BigInt::from(4)))
    );
}

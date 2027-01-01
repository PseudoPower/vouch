use std::path::PathBuf;

use vouch_front::ast::{FnFlavor, ValType};
use vouch_front::check_sources;
use vouch_front::sema::{FnRole, TypedDecisionExpect};
use vouch_front::span::DiagCode;

fn settlement_v1_src() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples/settlement/v1.vch");
    std::fs::read_to_string(&path).expect("read examples/settlement/v1.vch")
}

fn settlement_fast_src() -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("examples/settlement/fast.vch");
    std::fs::read_to_string(&path).expect("read examples/settlement/fast.vch")
}

fn plan_base_src() -> &'static str {
    r#"
pub type Ledger = Map<u64, Int>
pub struct Transfer { from: u64, to: u64, amount: Int }

pub total fn nonnegative(l: Ledger) -> bool {
    forall (_, b) in l: b >= 0
}

pub total fn executes_to(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool {
    steps.len() >= 0 && nonnegative(before) && nonnegative(target)
}

@nondet
pub contract plan@v1(before: Ledger, target: Ledger) -> List<Transfer>
    requires nonnegative(before)
    requires nonnegative(target)
    ensures |steps| executes_to(before, target, steps)

pub total fn plan_canonical(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{
    []
}
"#
}

#[test]
fn verify_attr_positive_direct_and_via_candidates() {
    // 1. Direct `implements plan` candidate (with trailing comma, reversed keys, non-total candidate,
    //    and non-cyclic 2-hop fallback chain)
    let plan_src = format!(
        r#"{}
@verify(witness = executes_to, fallback = plan_canonical,)
pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{{
    []
}}

@verify(fallback = plan_buggy_overdraft, witness = executes_to)
pub pure fn plan_pure_wrapper(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{{
    []
}}

@verify(witness = executes_to, fallback = plan_canonical)
fn plan_plain_wrapper(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{{
    []
}}
"#,
        plan_base_src()
    );

    let (sm, res) = check_sources(&[("plan.vch".to_string(), plan_src)]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "expected valid @verify on plan candidates, got:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });

    let plan_c = prog.contracts.iter().find(|c| c.name == "plan").unwrap();
    let witness_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "executes_to")
        .unwrap();
    let canonical_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "plan_canonical")
        .unwrap();
    let buggy_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "plan_buggy_overdraft")
        .unwrap();
    let pure_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "plan_pure_wrapper")
        .unwrap();
    let plain_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "plan_plain_wrapper")
        .unwrap();

    assert_eq!(canonical_fn.verify_policy, None);

    let p_buggy = buggy_fn
        .verify_policy
        .as_ref()
        .expect("plan_buggy_overdraft verify_policy");
    assert_eq!(p_buggy.witness_fn, witness_fn.id);
    assert_eq!(p_buggy.fallback_fn, canonical_fn.id);
    assert_eq!(p_buggy.contract_id, plan_c.id);
    assert!(
        sm.snippet_text(p_buggy.span)
            .unwrap()
            .starts_with("@verify(")
    );

    let p_pure = pure_fn
        .verify_policy
        .as_ref()
        .expect("plan_pure_wrapper verify_policy");
    assert_eq!(pure_fn.flavor, FnFlavor::Pure);
    assert_eq!(p_pure.witness_fn, witness_fn.id);
    assert_eq!(p_pure.fallback_fn, buggy_fn.id);
    assert_eq!(p_pure.contract_id, plan_c.id);

    let p_plain = plain_fn
        .verify_policy
        .as_ref()
        .expect("plan_plain_wrapper verify_policy");
    assert_eq!(plain_fn.flavor, FnFlavor::Plain);
    assert_eq!(p_plain.witness_fn, witness_fn.id);
    assert_eq!(p_plain.fallback_fn, canonical_fn.id);
    assert_eq!(p_plain.contract_id, plan_c.id);

    // 2. `implements settle via` candidate (`settle_batch_guarded`)
    let v1 = settlement_v1_src();
    let fast = settlement_fast_src();
    let verified = r#"
pub total fn settle_witness_via_model(before: Ledger, txs: List<Transfer>, out: Outcome) -> bool {
    out == settle_model(before, txs)
}

@verify(witness = settle_witness_via_model, fallback = settle_batch)
pub total fn settle_batch_guarded(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected => Reject,
    }
{
    settle_batch_no_rollback(inout ledger, txs)
}
"#;
    let (sm_s, res_s) = check_sources(&[
        ("v1.vch".to_string(), v1),
        ("fast.vch".to_string(), fast),
        ("verified.vch".to_string(), verified.to_string()),
    ]);
    let prog_s = res_s.unwrap_or_else(|ds| {
        panic!(
            "expected valid @verify on via candidate settle_batch_guarded, got:\n{}",
            ds.iter()
                .map(|d| sm_s.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });

    let settle_c = prog_s
        .contracts
        .iter()
        .find(|c| c.name == "settle")
        .unwrap();
    let sw = prog_s
        .functions
        .iter()
        .find(|f| f.name == "settle_witness_via_model")
        .unwrap();
    let sb = prog_s
        .functions
        .iter()
        .find(|f| f.name == "settle_batch")
        .unwrap();
    let guarded = prog_s
        .functions
        .iter()
        .find(|f| f.name == "settle_batch_guarded")
        .unwrap();

    assert_eq!(guarded.role, FnRole::Candidate(settle_c.id));
    assert!(guarded.via.is_some());
    let vp = guarded
        .verify_policy
        .as_ref()
        .expect("settle_batch_guarded verify_policy");
    assert_eq!(vp.witness_fn, sw.id);
    assert_eq!(vp.fallback_fn, sb.id);
    assert_eq!(vp.contract_id, settle_c.id);
}

#[test]
fn verify_attr_t52_negative_syntax_and_item_targets_e0216() {
    let base = r#"
pub contract c(x: Int) -> Int
pub total fn w(x: Int, y: Int) -> bool { y == x }
pub total fn fb(x: Int) -> Int implements c { x }
"#;

    let cases = [
        (
            "empty_parens",
            "@verify()\npub total fn cand(x: Int) -> Int implements c { x }",
            "@verify()",
        ),
        (
            "missing_parens",
            "@verify\npub total fn cand(x: Int) -> Int implements c { x }",
            "@verify",
        ),
        (
            "missing_witness",
            "@verify(fallback = fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "@verify(fallback = fb)",
        ),
        (
            "missing_fallback",
            "@verify(witness = w)\npub total fn cand(x: Int) -> Int implements c { x }",
            "@verify(witness = w)",
        ),
        (
            "unknown_key",
            "@verify(witness = w, fallback = fb, extra = w)\npub total fn cand(x: Int) -> Int implements c { x }",
            "extra = w",
        ),
        (
            "duplicate_witness",
            "@verify(witness = w, witness = w, fallback = fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "witness = w",
        ),
        (
            "duplicate_fallback",
            "@verify(witness = w, fallback = fb, fallback = fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "fallback = fb",
        ),
        (
            "multiple_verify_attrs",
            "@verify(witness = w, fallback = fb)\n@verify(witness = w, fallback = fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_helper_fn",
            "@verify(witness = w, fallback = fb)\npub total fn helper(x: Int) -> Int { x }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_contract",
            "@verify(witness = w, fallback = fb)\ncontract c2(x: Int) -> Int",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_nondet_contract",
            "@nondet\n@verify(witness = w, fallback = fb)\ncontract c2(x: Int) -> Int",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_spec",
            "@verify(witness = w, fallback = fb)\nspec s(x: Int) -> Int { x }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_law",
            "@verify(witness = w, fallback = fb)\nlaw l(x: Int) for c { c(x) == x }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_decision",
            "@verify(witness = w, fallback = fb)\ndecision d for c { input: 1, expect: 1 }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_struct",
            "@verify(witness = w, fallback = fb)\nstruct S { a: Int }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_enum",
            "@verify(witness = w, fallback = fb)\nenum E { A, B }",
            "@verify(witness = w, fallback = fb)",
        ),
        (
            "on_type_alias",
            "@verify(witness = w, fallback = fb)\ntype MyInt = Int",
            "@verify(witness = w, fallback = fb)",
        ),
    ];

    for (label, snippet, expected_span_snippet) in cases {
        let src = format!("{base}\n{snippet}\n");
        let (sm, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected E0216"));
        let e0216 = diags
            .iter()
            .find(|d| d.code == DiagCode::E0216InvalidVerifyAttr)
            .unwrap_or_else(|| {
                panic!("case {label}: expected E0216InvalidVerifyAttr, got {diags:?}")
            });
        let span = e0216
            .span
            .unwrap_or_else(|| panic!("case {label}: expected span on E0216"));
        let text = sm.snippet_text(span).unwrap_or("");
        assert_eq!(
            text, expected_span_snippet,
            "case {label}: inaccurate span snippet (got {text:?}, expected {expected_span_snippet:?})"
        );
    }
}

#[test]
fn verify_attr_t52_negative_witness_and_fallback_sema_e0216() {
    let base = r#"
pub enum Status { Ok, Fail }
pub enum Outcome { Done(Int), Nope }

pub contract c(x: Int) -> Int
pub contract other_c(x: Int) -> Int
pub contract via_c(x: Int) -> Outcome
pub contract abs_pred(x: Int, y: Int) -> bool

pub total fn good_w(x: Int, y: Int) -> bool { y == x }
pub total fn good_fb(x: Int) -> Int implements c { x }
pub total fn other_fb(x: Int) -> Int implements other_c { x }
pub total fn helper_fn(x: Int) -> Int { x }
pub pure fn pure_w(x: Int, y: Int) -> bool { y == x }
pub fn plain_w(x: Int, y: Int) -> bool { y == x }
pub total fn inout_w(inout x: Int, y: Int) -> bool { y == x }
pub total fn nonbool_w(x: Int, y: Int) -> Int { x + y }
pub total fn wrong_arity_w(x: Int) -> bool { x >= 0 }
pub total fn wrong_type_w(x: u64, y: Int) -> bool { y >= 0 }
pub pure fn pure_fb(x: Int) -> Int implements c { x }
pub fn plain_fb(x: Int) -> Int implements c { x }
pub spec spec_c(x: Int) -> Int { x }
pub total fn via_w(x: Int, y: Outcome) -> bool { match y { Outcome::Done(_) => true, Outcome::Nope => true } }
pub total fn via_fb(inout x: Int) -> Status
    implements via_c(old(x)) via |s| {
        Status::Ok => Outcome::Done(x),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
pub total fn direct_via_c_fb(x: Int) -> Outcome implements via_c { Outcome::Done(x) }
pub total fn via_fb_other_ret(inout x: Int) -> bool
    implements via_c(old(x)) via |b| {
        true => Outcome::Done(x),
        false => Outcome::Nope,
    }
{ true }
pub total fn via_fb_readonly(x: Int) -> Status
    implements via_c(x) via |s| {
        Status::Ok => Outcome::Done(x),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
"#;

    let cases = [
        (
            "unknown_witness",
            "@verify(witness = no_such_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "no_such_w",
        ),
        (
            "abstract_contract_witness",
            "@verify(witness = abs_pred, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "abs_pred",
        ),
        (
            "pure_witness",
            "@verify(witness = pure_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "pure_w",
        ),
        (
            "plain_witness",
            "@verify(witness = plain_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "plain_w",
        ),
        (
            "inout_witness",
            "@verify(witness = inout_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "inout_w",
        ),
        (
            "nonbool_witness",
            "@verify(witness = nonbool_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "nonbool_w",
        ),
        (
            "wrong_arity_witness",
            "@verify(witness = wrong_arity_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "wrong_arity_w",
        ),
        (
            "wrong_type_witness",
            "@verify(witness = wrong_type_w, fallback = good_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "wrong_type_w",
        ),
        (
            "unknown_fallback",
            "@verify(witness = good_w, fallback = no_such_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "no_such_fb",
        ),
        (
            "pure_fallback",
            "@verify(witness = good_w, fallback = pure_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "pure_fb",
        ),
        (
            "plain_fallback",
            "@verify(witness = good_w, fallback = plain_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "plain_fb",
        ),
        (
            "standalone_fallback",
            "@verify(witness = good_w, fallback = helper_fn)\npub total fn cand(x: Int) -> Int implements c { x }",
            "helper_fn",
        ),
        (
            "spec_as_fallback",
            "@verify(witness = good_w, fallback = spec_c)\npub total fn cand(x: Int) -> Int implements spec_c { x }",
            "spec_c",
        ),
        (
            "different_contract_fallback",
            "@verify(witness = good_w, fallback = other_fb)\npub total fn cand(x: Int) -> Int implements c { x }",
            "other_fb",
        ),
        (
            "different_version_fallback",
            r#"
pub total fn fb_v2(x: Int) -> Int implements c@v2 { x }
@verify(witness = good_w, fallback = fb_v2)
pub total fn cand_v1(x: Int) -> Int implements c@v1 { x }
"#,
            "fb_v2",
        ),
        (
            "via_cand_nonvia_fallback",
            r#"
@verify(witness = via_w, fallback = direct_via_c_fb)
pub total fn cand_via(inout x: Int) -> Status
    implements via_c(old(x)) via |s| {
        Status::Ok => Outcome::Done(x),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
"#,
            "direct_via_c_fb",
        ),
        (
            "nonvia_cand_via_fallback",
            r#"
pub total fn via_same_sig_fb(x: Int) -> Outcome
    implements via_c(x) via |r| {
        Outcome::Done(v) => Outcome::Done(v),
        Outcome::Nope => Outcome::Nope,
    }
{ Outcome::Done(x) }
@verify(witness = via_w, fallback = via_same_sig_fb)
pub total fn cand_direct(x: Int) -> Outcome implements via_c { Outcome::Done(x) }
"#,
            "via_same_sig_fb",
        ),
        (
            "via_fallback_ret_ty_mismatch",
            r#"
@verify(witness = via_w, fallback = via_fb_other_ret)
pub total fn cand_via(inout x: Int) -> Status
    implements via_c(old(x)) via |s| {
        Status::Ok => Outcome::Done(x),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
"#,
            "via_fb_other_ret",
        ),
        (
            "via_fallback_inout_mode_mismatch",
            r#"
@verify(witness = via_w, fallback = via_fb_readonly)
pub total fn cand_via(inout x: Int) -> Status
    implements via_c(old(x)) via |s| {
        Status::Ok => Outcome::Done(x),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
"#,
            "via_fb_readonly",
        ),
        (
            "via_fallback_param_order_mismatch",
            r#"
pub contract pair_c(a: Int, b: Int) -> Outcome
pub total fn pair_w(a: Int, b: Int, y: Outcome) -> bool { true }
pub total fn pair_fb(inout a: Int, inout b: Int) -> Status
    implements pair_c(old(a), old(b)) via |s| {
        Status::Ok => Outcome::Done(a),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
@verify(witness = pair_w, fallback = pair_fb)
pub total fn pair_cand(inout a: Int, inout b: Int) -> Status
    implements pair_c(old(b), old(a)) via |s| {
        Status::Ok => Outcome::Done(a),
        Status::Fail => Outcome::Nope,
    }
{ Status::Ok }
"#,
            "pair_fb",
        ),
        (
            "fallback_cycle_through_closure",
            r#"
pub total fn indirect(x: Int) -> Int implements c { [x].map(|n| cand(n)).sum() }
@verify(witness = good_w, fallback = indirect)
pub total fn cand(x: Int) -> Int implements c { x }
"#,
            "@verify(witness = good_w, fallback = indirect)",
        ),
        (
            "witness_through_closure",
            r#"
@verify(witness = good_w, fallback = good_fb)
pub total fn wrapped(x: Int) -> Int implements c { x }
pub total fn via_map(x: Int, y: Int) -> bool { [x].map(|n| wrapped(n)).sum() == y }
@verify(witness = via_map, fallback = good_fb)
pub total fn cand(x: Int) -> Int implements c { x }
"#,
            "via_map",
        ),
        (
            "witness_itself_is_wrapped",
            r#"
contract predicate(x: Int, y: Int) -> bool
    ensures |b| b
pub total fn positive(x: Int, y: Int, b: bool) -> bool { b }
pub total fn yes(x: Int, y: Int) -> bool implements predicate { true }
@verify(witness = positive, fallback = yes)
pub total fn eq(x: Int, y: Int) -> bool implements predicate { x == y }
@verify(witness = eq, fallback = good_fb)
pub total fn cand(x: Int) -> Int implements c { x }
"#,
            "eq",
        ),
        (
            "witness_inherits_partial_contract",
            r#"
contract predicate(x: Int, y: Int) -> bool
    requires y != 0
pub total fn partial(x: Int, y: Int) -> bool implements predicate { x / y == 1 }
@verify(witness = partial, fallback = good_fb)
pub total fn cand(x: Int) -> Int implements c { x }
"#,
            "partial",
        ),
        (
            "direct_self_fallback",
            "@verify(witness = good_w, fallback = cand)\npub total fn cand(x: Int) -> Int implements c { x }",
            "cand",
        ),
        (
            "indirect_2_node_fallback_cycle",
            r#"
@verify(witness = good_w, fallback = cand_b)
pub total fn cand_a(x: Int) -> Int implements c { x }

@verify(witness = good_w, fallback = cand_a)
pub total fn cand_b(x: Int) -> Int implements c { x }
"#,
            "@verify(witness = good_w, fallback = cand_b)",
        ),
        (
            "indirect_3_node_fallback_cycle",
            r#"
@verify(witness = good_w, fallback = cand_b)
pub total fn cand_a(x: Int) -> Int implements c { x }

@verify(witness = good_w, fallback = cand_c)
pub total fn cand_b(x: Int) -> Int implements c { x }

@verify(witness = good_w, fallback = cand_a)
pub total fn cand_c(x: Int) -> Int implements c { x }
"#,
            "@verify(witness = good_w, fallback = cand_b)",
        ),
    ];

    for (label, snippet, expected_span_snippet) in cases {
        let src = format!("{base}\n{snippet}\n");
        let (sm, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected E0216"));
        let e0216 = diags
            .iter()
            .find(|d| d.code == DiagCode::E0216InvalidVerifyAttr)
            .unwrap_or_else(|| {
                panic!("case {label}: expected E0216InvalidVerifyAttr, got {diags:?}")
            });
        let span = e0216
            .span
            .unwrap_or_else(|| panic!("case {label}: expected span on E0216"));
        let text = sm.snippet_text(span).unwrap_or("");
        assert_eq!(
            text, expected_span_snippet,
            "case {label}: expected span text {expected_span_snippet:?}, got {text:?}"
        );
    }
}

#[test]
fn decision_expect_where_positive_and_negative() {
    // 1. Positive: expect_where on @nondet AND @deterministic contracts, plus exact expect
    let ok_src = format!(
        r#"{}
@deterministic
pub contract det_f(x: Int) -> Int

decision DEC_PLAN_001 for plan@v1 {{
    input: (
        Ledger {{ 1: 100, 2: 50, 3: 0, 4: 0 }},
        Ledger {{ 1: 0, 2: 0, 3: 80, 4: 70 }},
    ),
    expect_where: |steps| executes_to(
        Ledger {{ 1: 100, 2: 50, 3: 0, 4: 0 }},
        Ledger {{ 1: 0, 2: 0, 3: 80, 4: 70 }},
        steps,
    ) && steps.len() <= 3,
    rationale: "multi-solution plan decision",
}}

decision DEC_PLAN_EXACT for plan@v1 {{
    input: (Ledger {{ 1: 10 }}, Ledger {{ 1: 10 }}),
    expect: [],
}}

decision DEC_DET_WHERE for det_f {{
    input: 5,
    expect_where: |y| y >= 5 && y <= 10,
}}

decision DEC_DET_WILD for det_f {{
    input: 0,
    expect_where: |_| true,
}}
"#,
        plan_base_src()
    );

    let (sm, res) = check_sources(&[("decisions.vch".to_string(), ok_src)]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "expected decisions to typecheck, got:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });

    assert_eq!(prog.decisions.len(), 4);
    match &prog.decisions[0].expect {
        TypedDecisionExpect::Where {
            binder_name,
            predicate,
            ..
        } => {
            assert_eq!(binder_name, "steps");
            assert_eq!(predicate.ty, Some(ValType::Bool));
        }
        other => panic!("expected Where, got {other:?}"),
    }
    assert!(prog.decisions[0].expect.exact_expect().is_none());
    assert!(prog.decisions[1].expect.exact_expect().is_some());
    assert!(matches!(
        prog.decisions[2].expect,
        TypedDecisionExpect::Where { .. }
    ));
    assert!(matches!(
        prog.decisions[3].expect,
        TypedDecisionExpect::Where { .. }
    ));

    // 2. Negative parse cases -> E0102
    let parse_err_cases = [
        (
            "both_expect_then_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect: [],
    expect_where: |steps| steps.len() == 0,
}
"#,
        ),
        (
            "both_where_then_expect",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| steps.len() == 0,
    expect: [],
}
"#,
        ),
        (
            "duplicate_expect",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect: [],
    expect: [],
}
"#,
        ),
        (
            "duplicate_expect_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| steps.len() == 0,
    expect_where: |steps| steps.len() <= 1,
}
"#,
        ),
        (
            "neither_expect_nor_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    rationale: "missing expectation",
}
"#,
        ),
    ];

    for (label, dec_src) in parse_err_cases {
        let src = format!("{}\n{dec_src}", plan_base_src());
        let (_, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected E0102"));
        assert!(
            diags.iter().any(|d| d.code == DiagCode::E0102ParseError),
            "case {label}: expected E0102ParseError, got {diags:?}"
        );
    }

    // 3. Negative semantic cases on expect_where
    let sema_err_cases = [
        (
            "non_bool_predicate",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| steps.len(),
}
"#,
            DiagCode::E0203TypeMismatch,
        ),
        (
            "abstract_contract_call_in_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| steps == plan(Ledger {}, Ledger {}),
}
"#,
            DiagCode::E0205AbstractContractCall,
        ),
        (
            "assign_to_binder_in_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| { steps = []; true },
}
"#,
            DiagCode::E0211ImmutableAssignment,
        ),
        (
            "mutate_binder_push_in_where",
            r#"
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| { steps.push(Transfer { from: 1, to: 2, amount: 1 }); true },
}
"#,
            DiagCode::E0211ImmutableAssignment,
        ),
        (
            "inout_binder_in_where",
            r#"
pub total fn bump(inout xs: List<Transfer>) -> bool { xs.len() >= 0 }
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| bump(inout steps),
}
"#,
            DiagCode::E0214InvalidInOut,
        ),
        (
            "inout_local_mut_in_where",
            r#"
pub total fn bump(inout xs: List<Transfer>) -> bool { xs.len() >= 0 }
decision D for plan@v1 {
    input: (Ledger {}, Ledger {}),
    expect_where: |steps| { let mut tmp = steps; bump(inout tmp) },
}
"#,
            DiagCode::E0214InvalidInOut,
        ),
    ];

    for (label, dec_src, expected_code) in sema_err_cases {
        let src = format!("{}\n{dec_src}", plan_base_src());
        let (_, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected {expected_code:?}"));
        assert!(
            diags.iter().any(|d| d.code == expected_code),
            "case {label}: expected {expected_code:?}, got {diags:?}"
        );
    }
}

#[test]
fn verify_source_layers_follow_indirect_dependencies() {
    let contract = "contract c(x: Int) -> Int ensures |y| y == x";
    let wrapper = r#"
        pub total fn w(x: Int, y: Int) -> bool { x == normalize(y) }
        pub total fn fb(x: Int) -> Int implements c { x }
        @verify(witness = w, fallback = fb)
        pub total fn g(x: Int) -> Int implements c { x }
    "#;
    let helper = "pub total fn normalize(y: Int) -> Int { y }";
    for layer in ["src", "verify"] {
        let (sm, result) = check_sources(&[
            ("project/specs/contract.vch".into(), contract.into()),
            ("project/specs/guard.vch".into(), wrapper.into()),
            (format!("project/{layer}/helper.vch"), helper.into()),
        ]);
        let diagnostics = result.unwrap_err();
        assert_eq!(diagnostics[0].code, DiagCode::E0216InvalidVerifyAttr);
        assert_eq!(sm.snippet_text(diagnostics[0].span.unwrap()), Some("w"));
    }
    // The production layer may use spec helpers.
    check_sources(&[
        ("project/specs/contract.vch".into(), contract.into()),
        ("project/src/guard.vch".into(), wrapper.into()),
        ("project/specs/helper.vch".into(), helper.into()),
    ])
    .1
    .unwrap();
}

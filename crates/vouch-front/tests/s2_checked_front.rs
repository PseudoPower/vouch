use vouch_front::ast::ValType;
use vouch_front::sema::{TypedExprKind, TypedStmt};
use vouch_front::span::DiagCode;
use vouch_front::{
    check_sources, collect_fn_callees, collect_type_predicates, collect_type_predicates_with_decls,
};

#[test]
fn checked_positive_forward_decls_turbofish_aliases_inference_and_value() {
    // Forward-declared type aliases, structs, and enums referencing predicates declared later
    // (including both `total fn` and `spec` predicates), plus nested `>>` generics and turbofish.
    let src = r#"
pub type SortedInts = Checked<List<Int>, is_sorted>
pub type NonNegInt  = Checked<Int, is_nonneg>
pub type NonZeroInt = Checked<Int, is_nonzero>
pub type SpecBounded = Checked<u64, within_limit>
pub type NestedChecked = Option<Checked<List<Int>, is_sorted>>

pub struct Account {
    pub id: u64,
    pub balance: NonNegInt,
}

pub enum QuoteResult {
    Valid(NonZeroInt),
    Empty,
}

pub total fn head_if_sorted(xs: List<Int>) -> Option<Int> {
    match SortedInts::check(xs) {
        Some(s) => s.value().get(0),
        None => None,
    }
}

pub total fn nonzero_from_turbofish(x: Int) -> Option<NonZeroInt> {
    if x == 0 {
        None
    } else {
        Some(Checked::<Int, is_nonzero>::from_proved(x))
    }
}

pub total fn check_via_turbofish_nested(xs: List<Int>) -> NestedChecked {
    Checked::<List<Int>, is_sorted>::check(xs)
}

pub total fn check_via_context_inference(x: Int) -> Option<NonNegInt> {
    Checked::check(x)
}

pub total fn from_proved_via_context_inference(x: Int) -> NonNegInt {
    if x >= 0 {
        Checked::from_proved(x)
    } else {
        let fallback: NonNegInt = Checked::from_proved(0);
        fallback
    }
}

pub total fn safe_div(a: Int, nz: NonZeroInt) -> Int {
    a / nz.value()
}

pub total fn spec_pred_user(u: u64) -> Option<SpecBounded> {
    SpecBounded::check(u)
}

pub total fn is_sorted(xs: List<Int>) -> bool {
    let res = xs.fold((true, false, 0), |st, x| {
        if !st.0 {
            (false, true, x)
        } else if !st.1 {
            (true, true, x)
        } else {
            (st.2 <= x, true, x)
        }
    });
    res.0
}

pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
pub total fn is_nonzero(x: Int) -> bool { x != 0 }

pub spec within_limit(u: u64) -> bool {
    u <= 1000u64
}
"#;

    let (sm, res) = check_sources(&[("checked_ok.vch".to_string(), src.to_string())]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "expected valid Checked program to typecheck, got:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });

    let is_sorted_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "is_sorted")
        .unwrap();
    let is_nonneg_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "is_nonneg")
        .unwrap();
    let is_nonzero_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "is_nonzero")
        .unwrap();
    let within_limit_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "within_limit$body")
        .unwrap();

    // Verify forward-resolved struct field has exact `FnId` of later-declared `is_nonneg`
    let acct = prog.structs.iter().find(|s| s.name == "Account").unwrap();
    assert_eq!(
        acct.fields[1].1,
        ValType::Checked {
            inner: Box::new(ValType::Int),
            pred_id: is_nonneg_fn.id,
            pred_name: "is_nonneg".to_string(),
        }
    );
    assert_eq!(acct.fields[1].1.to_string(), "Checked<Int, is_nonneg>");

    // Verify `spec` predicate resolves to its `$body` FnId
    let spec_user = prog
        .functions
        .iter()
        .find(|f| f.name == "spec_pred_user")
        .unwrap();
    assert_eq!(
        spec_user.ret_ty,
        ValType::Option(Box::new(ValType::Checked {
            inner: Box::new(ValType::U64),
            pred_id: within_limit_fn.id,
            pred_name: "within_limit".to_string(),
        }))
    );

    // Verify `TypedExprKind::{CheckedCheck, CheckedFromProved, CheckedValue}` AST shapes
    let check_infer = prog
        .functions
        .iter()
        .find(|f| f.name == "check_via_context_inference")
        .unwrap();
    if let TypedExprKind::Block {
        tail: Some(tail), ..
    } = &check_infer.body.kind
    {
        assert!(matches!(
            &tail.kind,
            TypedExprKind::CheckedCheck {
                inner_ty: ValType::Int,
                pred_id,
                pred_name,
                ..
            } if *pred_id == is_nonneg_fn.id && pred_name == "is_nonneg"
        ));
    } else {
        panic!("expected block tail");
    }

    let safe_div = prog
        .functions
        .iter()
        .find(|f| f.name == "safe_div")
        .unwrap();
    if let TypedExprKind::Block {
        tail: Some(tail), ..
    } = &safe_div.body.kind
        && let TypedExprKind::Binary { rhs, .. } = &tail.kind
    {
        assert!(matches!(
            &rhs.kind,
            TypedExprKind::CheckedValue {
                inner_ty: ValType::Int,
                pred_id,
                pred_name,
                ..
            } if *pred_id == is_nonzero_fn.id && pred_name == "is_nonzero"
        ));
    } else {
        panic!("expected division by CheckedValue");
    }

    // Verify `collect_type_predicates`, `collect_type_predicates_with_decls`, and `collect_fn_callees`
    let mut direct_preds = Vec::new();
    collect_type_predicates(&check_infer.ret_ty, &mut direct_preds);
    assert_eq!(direct_preds, vec![is_nonneg_fn.id]);

    let mut struct_preds = Vec::new();
    let acct_ty = ValType::Struct(acct.id, acct.name.clone());
    collect_type_predicates(&acct_ty, &mut struct_preds);
    assert!(struct_preds.is_empty());
    collect_type_predicates_with_decls(&acct_ty, &prog.structs, &prog.enums, &mut struct_preds);
    assert_eq!(struct_preds, vec![is_nonneg_fn.id]);

    let head_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "head_if_sorted")
        .unwrap();
    let mut callees = Vec::new();
    collect_fn_callees(&head_fn.body, &mut callees);
    assert!(callees.contains(&is_sorted_fn.id));

    let fp_fn = prog
        .functions
        .iter()
        .find(|f| f.name == "from_proved_via_context_inference")
        .unwrap();
    if let TypedExprKind::Block {
        tail: Some(if_expr),
        ..
    } = &fp_fn.body.kind
        && let TypedExprKind::If {
            else_branch: Some(eb),
            ..
        } = &if_expr.kind
        && let TypedExprKind::Block { stmts, .. } = &eb.kind
        && let TypedStmt::Let { value, .. } = &stmts[0]
    {
        assert!(matches!(
            &value.kind,
            TypedExprKind::CheckedFromProved {
                inner_ty: ValType::Int,
                pred_id,
                ..
            } if *pred_id == is_nonneg_fn.id
        ));
    } else {
        panic!("expected CheckedFromProved in else branch");
    }
}

#[test]
fn checked_multifile_forward_resolution() {
    let types_file = r#"
pub type PosInt = Checked<Int, is_pos>
pub struct PosBox { pub v: PosInt }
"#;
    let preds_file = r#"
pub total fn is_pos(x: Int) -> bool { x > 0 }
pub total fn unbox(b: PosBox) -> Int { b.v.value() }
"#;
    let (sm, res) = check_sources(&[
        ("a_types.vch".to_string(), types_file.to_string()),
        ("b_preds.vch".to_string(), preds_file.to_string()),
    ]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "multifile Checked resolution failed:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let is_pos = prog.functions.iter().find(|f| f.name == "is_pos").unwrap();
    assert_eq!(
        prog.structs[0].fields[0].1,
        ValType::Checked {
            inner: Box::new(ValType::Int),
            pred_id: is_pos.id,
            pred_name: "is_pos".to_string(),
        }
    );
}

#[test]
fn checked_negative_predicate_admissibility_and_spans_e0217() {
    let base = r#"
pub struct Dummy { a: Int }
pub contract abs_pred(x: Int) -> bool
pub contract partial_c(x: Int) -> bool
    requires x > 0
pub contract total_c(x: Int) -> bool

pub fn plain_pred(x: Int) -> bool { x >= 0 }
pub pure fn pure_pred(x: Int) -> bool { x >= 0 }
pub total fn inout_pred(inout x: Int) -> bool { x >= 0 }
pub total fn zero_arg_pred() -> bool { true }
pub total fn two_arg_pred(x: Int, y: Int) -> bool { x >= y }
pub total fn wrong_param_pred(x: u64) -> bool { x > 0u64 }
pub total fn non_bool_pred(x: Int) -> Int { x }
pub total fn req_pred(x: Int) -> bool
    requires x != 0
{ x > 0 }
pub spec req_spec_pred(x: Int) -> bool
    requires x != 0
{ x > 0 }
pub total fn inherited_req_pred(x: Int) -> bool
    implements partial_c
{ x > 0 }

pub total fn w_bool(x: Int, b: bool) -> bool { b }
pub total fn fb_pred(x: Int) -> bool implements total_c { x >= 0 }
@verify(witness = w_bool, fallback = fb_pred)
pub total fn verified_pred(x: Int) -> bool implements total_c { x >= 0 }
"#;

    let cases: &[(&str, &str, &str)] = &[
        (
            "tuple_as_pred",
            "pub type Bad = Checked<Int, (Int, Int)>",
            "(Int, Int)",
        ),
        (
            "generic_args_on_pred",
            "pub total fn ok_p(x: Int) -> bool { x > 0 }\npub type Bad = Checked<Int, ok_p<Int>>",
            "ok_p<Int>",
        ),
        (
            "abstract_contract_pred",
            "pub type Bad = Checked<Int, abs_pred>",
            "abs_pred",
        ),
        (
            "struct_as_pred",
            "pub type Bad = Checked<Int, Dummy>",
            "Dummy",
        ),
        (
            "builtin_type_as_pred",
            "pub type Bad = Checked<Int, Bool>",
            "Bool",
        ),
        (
            "plain_fn_pred",
            "pub type Bad = Checked<Int, plain_pred>",
            "plain_pred",
        ),
        (
            "pure_fn_pred",
            "pub type Bad = Checked<Int, pure_pred>",
            "pure_pred",
        ),
        (
            "inout_param_pred",
            "pub type Bad = Checked<Int, inout_pred>",
            "inout_pred",
        ),
        (
            "zero_arg_pred",
            "pub type Bad = Checked<Int, zero_arg_pred>",
            "zero_arg_pred",
        ),
        (
            "two_arg_pred",
            "pub type Bad = Checked<Int, two_arg_pred>",
            "two_arg_pred",
        ),
        (
            "wrong_param_type_pred",
            "pub type Bad = Checked<Int, wrong_param_pred>",
            "wrong_param_pred",
        ),
        (
            "non_bool_return_pred",
            "pub type Bad = Checked<Int, non_bool_pred>",
            "non_bool_pred",
        ),
        (
            "direct_requires_pred",
            "pub type Bad = Checked<Int, req_pred>",
            "req_pred",
        ),
        (
            "spec_requires_pred",
            "pub type Bad = Checked<Int, req_spec_pred>",
            "req_spec_pred",
        ),
        (
            "inherited_contract_requires_pred",
            "pub type Bad = Checked<Int, inherited_req_pred>",
            "inherited_req_pred",
        ),
        (
            "verify_wrapped_pred",
            "pub type Bad = Checked<Int, verified_pred>",
            "verified_pred",
        ),
        (
            "turbofish_invalid_pred",
            "pub total fn f(x: Int) -> Option<Int> { match Checked::<Int, pure_pred>::check(x) { Some(v) => Some(v.value()), None => None } }",
            "pure_pred",
        ),
    ];

    for (label, snippet, expected_span_text) in cases {
        let src = format!("{base}\n{snippet}\n");
        let (sm, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected E0217"));
        let diag = diags
            .iter()
            .find(|d| d.code == DiagCode::E0217InvalidCheckedType)
            .unwrap_or_else(|| {
                panic!("case {label}: expected E0217InvalidCheckedType, got {diags:?}")
            });
        let span = diag
            .span
            .unwrap_or_else(|| panic!("case {label}: expected span on E0217"));
        assert_eq!(
            sm.snippet_text(span),
            Some(*expected_span_text),
            "case {label}: unexpected span snippet"
        );
    }
}

#[test]
fn checked_negative_cycles_all_forms_e0217() {
    let cycle_cases: &[(&str, &str)] = &[
        (
            "direct_param_cycle",
            r#"
pub total fn bad(x: Checked<Int, bad>) -> bool { true }
"#,
        ),
        (
            "alias_param_cycle",
            r#"
pub type Bad = Checked<Int, bad>
pub total fn bad(x: Bad) -> bool { true }
"#,
        ),
        (
            "mutual_two_pred_param_cycle",
            r#"
pub total fn p1(x: Checked<Int, p2>) -> bool { true }
pub total fn p2(x: Checked<Int, p1>) -> bool { true }
"#,
        ),
        (
            "struct_field_param_cycle",
            r#"
pub struct Wrap { v: Option<Checked<Wrap, bad>> }
pub total fn bad(w: Wrap) -> bool { true }
"#,
        ),
        (
            "enum_variant_param_cycle",
            r#"
pub enum Node { Leaf(Int), Guarded(Checked<Node, bad>) }
pub total fn bad(n: Node) -> bool { true }
"#,
        ),
        (
            "direct_body_turbofish_cycle",
            r#"
pub total fn bad(x: Int) -> bool {
    match Checked::<Int, bad>::check(x) {
        Some(_) => true,
        None => false,
    }
}
"#,
        ),
        (
            "alias_body_check_cycle",
            r#"
pub type Bad = Checked<Int, bad>
pub total fn bad(x: Int) -> bool {
    match Bad::check(x) {
        Some(_) => true,
        None => false,
    }
}
"#,
        ),
        (
            "body_let_type_only_cycle",
            r#"
pub type Bad = Checked<Int, bad>
pub total fn bad(x: Int) -> bool {
    let unused: Option<Bad> = None;
    x >= 0
}
"#,
        ),
        (
            "indirect_helper_body_cycle",
            r#"
pub total fn helper(x: Int) -> bool {
    match Checked::<Int, bad>::check(x) {
        Some(_) => true,
        None => false,
    }
}
pub total fn bad(x: Int) -> bool {
    helper(x)
}
"#,
        ),
    ];

    for (label, src) in cycle_cases {
        let (sm, res) = check_sources(&[(format!("{label}.vch"), (*src).to_string())]);
        let diags = res.expect_err(&format!("cycle case {label}: expected E0217"));
        let diag = diags
            .iter()
            .find(|d| d.code == DiagCode::E0217InvalidCheckedType)
            .unwrap_or_else(|| {
                panic!("cycle case {label}: expected E0217InvalidCheckedType, got {diags:?}")
            });
        assert!(
            diag.span.and_then(|s| sm.snippet_text(s)).is_some(),
            "cycle case {label}: expected valid span on E0217"
        );
    }
}

#[test]
fn checked_negative_methods_constructors_shadowing_and_map_keys() {
    let base = r#"
pub type Ledger = Map<u64, Int>
pub total fn is_sorted(xs: List<Int>) -> bool { true }
pub total fn is_nonneg_map(m: Ledger) -> bool { true }
pub type SortedInts = Checked<List<Int>, is_sorted>
pub type CheckedLedger = Checked<Ledger, is_nonneg_map>
"#;

    // 1. Direct methods on Checked (expression and statement forms) -> E0217 with method span
    let method_cases: &[(&str, &str, &str)] = &[
        (
            "expr_push",
            "pub total fn f(s: SortedInts) -> List<Int> { s.push(1) }",
            "push",
        ),
        (
            "stmt_push_immutable",
            "pub total fn f(s: SortedInts) -> SortedInts { s.push(1); s }",
            "push",
        ),
        (
            "stmt_push_mutable",
            "pub total fn f(s: SortedInts) -> SortedInts { let mut m = s; m.push(1); m }",
            "push",
        ),
        (
            "stmt_set_mutable",
            "pub total fn f(m: CheckedLedger) -> CheckedLedger { let mut x = m; x.set(1u64, 5); x }",
            "set",
        ),
        (
            "stmt_remove_mutable",
            "pub total fn f(m: CheckedLedger) -> CheckedLedger { let mut x = m; x.remove(1u64); x }",
            "remove",
        ),
        (
            "expr_insert",
            "pub total fn f(m: CheckedLedger) -> Ledger { m.insert(1u64, 5) }",
            "insert",
        ),
        (
            "expr_len",
            "pub total fn f(s: SortedInts) -> Int { s.len() }",
            "len",
        ),
        (
            "value_with_arg",
            "pub total fn f(s: SortedInts) -> List<Int> { s.value(0) }",
            "value",
        ),
        (
            "unknown_checked_assoc_fn",
            "pub total fn f(xs: List<Int>) -> SortedInts { Checked::<List<Int>, is_sorted>::make(xs) }",
            "make",
        ),
        (
            "unknown_alias_assoc_fn",
            "pub total fn f(xs: List<Int>) -> SortedInts { SortedInts::make(xs) }",
            "make",
        ),
        (
            "alias_with_turbofish",
            "pub total fn f(xs: List<Int>) -> Option<SortedInts> { SortedInts::<List<Int>, is_sorted>::check(xs) }",
            "SortedInts::<List<Int>, is_sorted>::check(xs)",
        ),
        (
            "uninferable_checked_check",
            "pub total fn f(xs: List<Int>) -> Int { match Checked::check(xs) { Some(_) => 1, None => 0 } }",
            "Checked::check(xs)",
        ),
        (
            "uninferable_checked_from_proved",
            "pub total fn f(xs: List<Int>) -> Int { let s = Checked::from_proved(xs); 0 }",
            "Checked::from_proved(xs)",
        ),
        (
            "brace_init_checked",
            "pub total fn f(xs: List<Int>) -> SortedInts { SortedInts { value: xs } }",
            "SortedInts { value: xs }",
        ),
    ];

    for (label, fn_src, expected_span) in method_cases {
        let src = format!("{base}\n{fn_src}\n");
        let (sm, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("case {label}: expected E0217"));
        let diag = diags
            .iter()
            .find(|d| d.code == DiagCode::E0217InvalidCheckedType)
            .unwrap_or_else(|| {
                panic!("case {label}: expected E0217InvalidCheckedType, got {diags:?}")
            });
        assert_eq!(
            sm.snippet_text(diag.span.expect("span")),
            Some(*expected_span),
            "case {label}: unexpected span snippet"
        );
    }

    // 2. Other specific diagnostic codes around Checked
    let other_code_cases: &[(&str, &str, DiagCode)] = &[
        (
            "shadow_checked_alias",
            "pub type Checked = Int",
            DiagCode::E0201DuplicateSymbol,
        ),
        (
            "shadow_checked_struct",
            "pub struct Checked { x: Int }",
            DiagCode::E0201DuplicateSymbol,
        ),
        (
            "unknown_pred_symbol",
            "pub type Bad = Checked<Int, no_such_pred>",
            DiagCode::E0202UnknownSymbol,
        ),
        (
            "checked_type_arity_1",
            "pub type Bad = Checked<Int>",
            DiagCode::E0204ArityMismatch,
        ),
        (
            "checked_turbofish_arity_1",
            &format!(
                "{base}\npub total fn f(xs: List<Int>) -> Option<SortedInts> {{ Checked::<List<Int>>::check(xs) }}"
            ),
            DiagCode::E0204ArityMismatch,
        ),
        (
            "checked_empty_turbofish",
            &format!(
                "{base}\npub total fn f(xs: List<Int>) -> Option<SortedInts> {{ Checked::<>::check(xs) }}"
            ),
            DiagCode::E0102ParseError,
        ),
        (
            "checked_call_arity_2",
            &format!(
                "{base}\npub total fn f(xs: List<Int>) -> Option<SortedInts> {{ SortedInts::check(xs, xs) }}"
            ),
            DiagCode::E0204ArityMismatch,
        ),
        (
            "checked_inout_arg",
            &format!(
                "{base}\npub total fn f(inout xs: List<Int>) -> Option<SortedInts> {{ SortedInts::check(inout xs) }}"
            ),
            DiagCode::E0214InvalidInOut,
        ),
        (
            "checked_as_map_key",
            "pub total fn is_pos(x: Int) -> bool { x > 0 }\npub type BadMap = Map<Checked<Int, is_pos>, Int>",
            DiagCode::E0203TypeMismatch,
        ),
        (
            "different_predicates_type_mismatch",
            r#"
pub total fn p1(x: Int) -> bool { x >= 0 }
pub total fn p2(x: Int) -> bool { x >= 0 }
pub total fn f(a: Checked<Int, p1>) -> Checked<Int, p2> { a }
"#,
            DiagCode::E0203TypeMismatch,
        ),
    ];

    for (label, src, expected_code) in other_code_cases {
        let (_, res) = check_sources(&[(format!("{label}.vch"), (*src).to_string())]);
        let diags = res.expect_err(&format!("case {label}: expected {expected_code:?}"));
        assert!(
            diags.iter().any(|d| d.code == *expected_code),
            "case {label}: expected {expected_code:?}, got {diags:?}"
        );
    }
}

#[test]
fn verify_policy_tracks_checked_type_predicates_across_layers_and_cycles() {
    // 1. A `@verify` policy in `specs/` whose witness references `Checked<Int, src_pred>`
    //    (even purely via parameter/local type!) where `src_pred` lives in `src/` must fail E0216.
    let spec_contract = "pub contract c(x: Int) -> Int";
    let spec_guard = r#"
pub total fn w(x: Int, y: Int) -> bool {
    let opt: Option<Checked<Int, src_pred>> = None;
    y == x
}
pub total fn fb(x: Int) -> Int implements c { x }
@verify(witness = w, fallback = fb)
pub total fn g(x: Int) -> Int implements c { x }
"#;
    let src_pred = "pub total fn src_pred(x: Int) -> bool { x >= 0 }";
    let (sm, res) = check_sources(&[
        ("repo/specs/contract.vch".into(), spec_contract.into()),
        ("repo/specs/guard.vch".into(), spec_guard.into()),
        ("repo/src/pred.vch".into(), src_pred.into()),
    ]);
    let diags = res.expect_err("expected E0216 when specs/ witness depends on src/ Checked pred");
    assert_eq!(diags[0].code, DiagCode::E0216InvalidVerifyAttr);
    assert_eq!(sm.snippet_text(diags[0].span.unwrap()), Some("w"));

    // 2. A `@verify` candidate `cand` whose fallback uses `Checked<Int, p>` where `p` calls `cand`
    //    forms a `@verify` cycle -> E0216!
    let cyclic_verify = r#"
pub contract c(x: Int) -> Int
pub total fn w(x: Int, y: Int) -> bool { y == x }
pub total fn pred_calling_cand(x: Int) -> bool { cand(x) >= 0 }
pub total fn fb(x: Int) -> Int implements c {
    match Checked::<Int, pred_calling_cand>::check(x) {
        Some(v) => v.value(),
        None => 0,
    }
}
@verify(witness = w, fallback = fb)
pub total fn cand(x: Int) -> Int implements c { x }
"#;
    let (_, res_cyc) = check_sources(&[("cyc.vch".into(), cyclic_verify.into())]);
    let diags_cyc = res_cyc.expect_err("expected E0216 on @verify cycle through Checked predicate");
    assert!(
        diags_cyc
            .iter()
            .any(|d| d.code == DiagCode::E0216InvalidVerifyAttr),
        "expected E0216, got {diags_cyc:?}"
    );
}

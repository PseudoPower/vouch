use std::path::PathBuf;

use vouch_front::ast::ParamMode;
use vouch_front::check_sources;
use vouch_front::sema::{TypedContainerOp, TypedExprKind, TypedStmt, ViaStateDisposition};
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

fn settle_batch_src(rejected_guard: &str) -> String {
    format!(
        r#"
pub enum Status {{ Committed, Rejected }}

pub total fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {{
        Status::Committed => Commit(ledger),
        Status::Rejected{rejected_guard} => Reject,
    }}
{{
    let mut saved = Ledger {{}};
    for t in txs {{
        if t.amount <= 0 || t.from == t.to {{
            for (id, orig) in saved {{
                ledger.set(id, orig);
            }}
            return Status::Rejected;
        }}
        match (ledger.get(t.from), ledger.get(t.to)) {{
            (Some(from_bal), Some(to_bal)) => {{
                if !saved.contains(t.from) {{
                    saved.set(t.from, from_bal);
                }}
                if !saved.contains(t.to) {{
                    saved.set(t.to, to_bal);
                }}
                ledger.set(t.from, from_bal - t.amount);
                ledger.set(t.to, to_bal + t.amount);
            }}
            _ => {{
                for (id, orig) in saved {{
                    ledger.set(id, orig);
                }}
                return Status::Rejected;
            }}
        }}
    }}
    for (id, _) in saved {{
        match ledger.get(id) {{
            Some(final_bal) if final_bal < 0 => {{
                for (rid, orig) in saved {{
                    ledger.set(rid, orig);
                }}
                return Status::Rejected;
            }}
            _ => {{}}
        }}
    }}
    Status::Committed
}}
"#
    )
}

#[test]
fn settle_batch_and_all_three_r5_guard_variants_typecheck() {
    let v1 = settlement_v1_src();
    let variants = [
        ("", false),
        (" if ledger == old(ledger)", true),
        (" if nonnegative(ledger)", true),
    ];

    for (guard_clause, expect_guard) in variants {
        let fast = settle_batch_src(guard_clause);
        let (sm, res) = check_sources(&[
            ("v1.vch".to_string(), v1.clone()),
            ("fast.vch".to_string(), fast),
        ]);
        let prog = res.unwrap_or_else(|diags| {
            let formatted: Vec<String> = diags.iter().map(|d| sm.format_diagnostic(d)).collect();
            panic!(
                "expected settle_batch (guard={guard_clause:?}) to typecheck, got:\n{}",
                formatted.join("\n")
            );
        });

        let sb = prog
            .functions
            .iter()
            .find(|f| f.name == "settle_batch")
            .expect("settle_batch function");
        assert_eq!(sb.params.len(), 2);
        assert_eq!(sb.params[0].mode, ParamMode::InOut);
        assert_eq!(sb.params[1].mode, ParamMode::In);

        let ledger_id = sb.params[0].id;
        let via = sb.via.as_ref().expect("settle_batch via clause");
        assert_eq!(via.contract_param_map, vec![0, 1]);
        assert_eq!(via.ret_binder_name, "status");
        assert_eq!(via.old_param_locals.len(), 1);
        assert_eq!(via.old_param_locals[0].0, ledger_id);
        assert_ne!(via.old_param_locals[0].1, ledger_id);
        assert_eq!(via.arms.len(), 2);

        // Arm 0: Status::Committed => Commit(ledger)
        assert!(via.arms[0].guard.is_none());
        assert!(via.arms[0].auto_preserve_inouts.is_empty());
        assert_eq!(
            via.arms[0].inout_dispositions,
            vec![(ledger_id, ViaStateDisposition::Carried)]
        );

        // Arm 1: Status::Rejected [if guard] => Reject
        assert_eq!(via.arms[1].guard.is_some(), expect_guard);
        assert_eq!(via.arms[1].auto_preserve_inouts, vec![ledger_id]);
        assert_eq!(
            via.arms[1].inout_dispositions,
            vec![(ledger_id, ViaStateDisposition::Omitted)]
        );
    }
}

#[test]
fn inout_aliasing_and_validity_checks() {
    let base = r#"
pub type Ledger = Map<u64, Int>

pub total fn swap_two(inout a: Ledger, inout b: Ledger) -> Int {
    a.set(1u64, 10);
    b.set(2u64, 20);
    a.len() + b.len()
}

pub total fn update_with_read(inout a: Ledger, b: Ledger) -> Int {
    a.set(1u64, b.len());
    a.len()
}

pub total fn update_with_int(inout a: Ledger, n: Int) -> Int {
    a.set(1u64, n);
    a.len()
}
"#;

    // Valid calls with distinct mutable variables (including `inout` forwarding and shadowed read arg)
    let valid = format!(
        r#"{base}
pub total fn ok_caller(inout l1: Ledger) -> Int {{
    let mut l2 = Ledger {{}};
    let r1 = swap_two(inout l1, inout l2);
    let r2 = update_with_read(inout l1, l2);
    let r3 = update_with_int(inout l1, {{ let l1 = 7; l1 }});
    r1 + r2 + r3
}}
"#
    );
    let (sm, res) = check_sources(&[("ok.vch".to_string(), valid)]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "expected valid inout calls, got:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let caller = prog
        .functions
        .iter()
        .find(|f| f.name == "ok_caller")
        .unwrap();
    if let TypedExprKind::Block { stmts, .. } = &caller.body.kind {
        let TypedStmt::Let { value, .. } = &stmts[1] else {
            panic!("expected let r1");
        };
        let TypedExprKind::Call { args, .. } = &value.kind else {
            panic!("expected call to swap_two");
        };
        assert!(args[0].is_inout);
        assert!(args[1].is_inout);
    } else {
        panic!("expected block body");
    }

    // Aliasing cases -> E0213InOutAliasing
    let aliasing_cases = [
        ("same_inout_twice", "swap_two(inout l, inout l)"),
        ("inout_and_read_var", "update_with_read(inout l, l)"),
        ("inout_and_read_method", "update_with_int(inout l, l.len())"),
        (
            "nested_inout_in_read",
            "update_with_int(inout l, update_with_int(inout l, 1))",
        ),
    ];
    for (label, call_expr) in aliasing_cases {
        let src = format!(
            r#"{base}
pub fn bad_{label}() -> Int {{
    let mut l = Ledger {{}};
    {call_expr}
}}
"#
        );
        let (_, res) = check_sources(&[(format!("{label}.vch"), src)]);
        let diags = res.expect_err(&format!("expected E0213 for {label}"));
        assert!(
            diags.iter().any(|d| d.code == DiagCode::E0213InOutAliasing),
            "case {label}: expected E0213InOutAliasing, got {diags:?}"
        );
    }

    // Invalid inout usages -> E0214InvalidInOut
    let invalid_inout_cases = [
        ("contract_inout", "contract c(inout x: Int) -> Int"),
        ("spec_inout", "spec s(inout x: Int) -> Int { x }"),
        (
            "law_inout",
            "contract c(x: Int) -> Int\nlaw l(inout x: Int) for c { c(x) == x }",
        ),
        (
            "missing_callsite_inout",
            "fn f(inout x: Int) -> Int { x = x + 1; x }\nfn g() -> Int { let mut a = 1; f(a) }",
        ),
        (
            "extra_callsite_inout",
            "fn f(x: Int) -> Int { x }\nfn g() -> Int { let mut a = 1; f(inout a) }",
        ),
        (
            "immutable_as_inout",
            "fn f(inout x: Int) -> Int { x = x + 1; x }\nfn g() -> Int { let a = 1; f(inout a) }",
        ),
        (
            "non_ident_inout",
            "struct S { v: Int }\nfn f(inout x: Int) -> Int { x }\nfn g() -> Int { let mut s = S { v: 1 }; f(inout s.v) }",
        ),
        (
            "closure_capture_inout",
            "fn inc(inout x: Int) -> Int { x = x + 1; x }\nfn g(inout a: Int, xs: List<Int>) -> List<Int> { xs.map(|_| inc(inout a)) }",
        ),
    ];
    for (label, src) in invalid_inout_cases {
        let (_, res) = check_sources(&[(format!("{label}.vch"), src.to_string())]);
        let diags = res.expect_err(&format!("expected E0214 for {label}"));
        assert!(
            diags.iter().any(|d| d.code == DiagCode::E0214InvalidInOut),
            "case {label}: expected E0214InvalidInOut, got {diags:?}"
        );
    }

    // Mutating outer inout inside closure via assignment -> E0211ImmutableAssignment
    let closure_mut = r#"
pub type Ledger = Map<u64, Int>
fn bad(inout l: Ledger, xs: List<Int>) -> List<Int> {
    xs.map(|x| { l.set(1u64, x); x })
}
"#;
    let (_, res) = check_sources(&[("cm.vch".to_string(), closure_mut.to_string())]);
    let diags = res.expect_err("expected E0211 on closure mutating outer inout");
    assert!(
        diags
            .iter()
            .any(|d| d.code == DiagCode::E0211ImmutableAssignment),
        "got {diags:?}"
    );
}

#[test]
fn container_remove_push_empty_map_and_old_identifier() {
    let src = r#"
pub type Ledger = Map<u64, Int>

pub pure fn mutate_containers(inout m: Ledger, inout xs: List<Int>, k: u64, v: Int) -> (Ledger, List<Int>) {
    let old = v + 1;
    let mut local_m = Ledger {};
    let mut local_xs: List<Int> = [];
    m.set(k, old);
    m.remove(k);
    xs.push(old);
    local_m.set(k, old);
    local_m.remove(k);
    local_xs.push(old);
    for (mk, mv) in local_m {
        m.set(mk, mv);
    }
    let m2 = m.remove(k);
    let xs2 = xs.push(v);
    (m2, xs2)
}
"#;
    let (sm, res) = check_sources(&[("containers.vch".to_string(), src.to_string())]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "expected container ops to typecheck, got:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let f = &prog.functions[0];
    let TypedExprKind::Block { stmts, .. } = &f.body.kind else {
        panic!("expected block body");
    };
    // Verify `m.remove(k);` desugared to `Assign(_, MapRemove)`
    assert!(matches!(
        &stmts[4],
        TypedStmt::Assign {
            value: vouch_front::sema::TypedExpr {
                kind: TypedExprKind::ContainerOp(TypedContainerOp::MapRemove { .. }),
                ..
            },
            ..
        }
    ));
    // Verify `xs.push(old);` desugared to `Assign(_, ListPush)`
    assert!(matches!(
        &stmts[5],
        TypedStmt::Assign {
            value: vouch_front::sema::TypedExpr {
                kind: TypedExprKind::ContainerOp(TypedContainerOp::ListPush { .. }),
                ..
            },
            ..
        }
    ));
    // Verify expression-form `m.remove(k)` and `xs.push(v)`
    assert!(matches!(
        &stmts[10],
        TypedStmt::Let {
            value: vouch_front::sema::TypedExpr {
                kind: TypedExprKind::ContainerOp(TypedContainerOp::MapRemove { .. }),
                ..
            },
            ..
        }
    ));
    assert!(matches!(
        &stmts[11],
        TypedStmt::Let {
            value: vouch_front::sema::TypedExpr {
                kind: TypedExprKind::ContainerOp(TypedContainerOp::ListPush { .. }),
                ..
            },
            ..
        }
    ));

    // Statement-form remove/push on immutable variable -> E0211
    let bad_mut = r#"
pub type Ledger = Map<u64, Int>
fn bad_rem(m: Ledger, k: u64) -> Int {
    m.remove(k);
    m.len()
}
fn bad_push(xs: List<Int>, v: Int) -> Int {
    xs.push(v);
    xs.len()
}
"#;
    let (_, res) = check_sources(&[("bad_mut.vch".to_string(), bad_mut.to_string())]);
    let diags = res.expect_err("expected E0211 on immutable statement remove/push");
    assert_eq!(diags.len(), 2);
    assert!(
        diags
            .iter()
            .all(|d| d.code == DiagCode::E0211ImmutableAssignment)
    );
}

#[test]
fn via_clause_rejections_e0215() {
    let v1 = settlement_v1_src();
    let header = "pub enum Status { Committed, Rejected }\n";

    let bad_cases = [
        (
            "old_in_via_body",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(old(ledger)),
        Status::Rejected => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "lossy_len_in_via_body",
            r#"
pub enum Summary { Count(Int), Fail }
contract summarize(before: Ledger) -> Summary
pub total fn bad(inout ledger: Ledger) -> Status
    implements summarize(old(ledger)) via |status| {
        Status::Committed => Summary::Count(ledger.len()),
        Status::Rejected => Summary::Fail,
    }
{ Status::Rejected }
"#,
        ),
        (
            "lossy_sum_in_via_body",
            r#"
pub enum Summary { Sum(Int), Fail }
contract summarize(before: Ledger) -> Summary
pub total fn bad(inout ledger: Ledger) -> Status
    implements summarize(old(ledger)) via |status| {
        Status::Committed => Summary::Sum(ledger.values().sum()),
        Status::Rejected => Summary::Fail,
    }
{ Status::Rejected }
"#,
        ),
        (
            "wildcard_catch_all_on_enum",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        _ => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "var_catch_all_on_enum",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        other => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "wildcard_catch_all_on_bool",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> bool
    implements settle(old(ledger), txs) via |ok| {
        true => Commit(ledger),
        _ => Reject,
    }
{ false }
"#,
        ),
        (
            "missing_enum_variant",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
    }
{ Status::Committed }
"#,
        ),
        (
            "duplicate_enum_variant",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Committed => Reject,
        Status::Rejected => Reject,
    }
{ Status::Committed }
"#,
        ),
        (
            "missing_via_with_inout",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Outcome
    implements settle
{ Reject }
"#,
        ),
        (
            "missing_old_on_inout_binding",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(ledger, txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "old_on_readonly_binding",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), old(txs)) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "expr_in_implements_binding",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs ++ []) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "if_carrying_inout_in_via_body",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => if nonnegative(ledger) { Commit(ledger) } else { Reject },
        Status::Rejected => Reject,
    }
{ Status::Rejected }
"#,
        ),
        (
            "old_in_fn_body",
            r#"
pub total fn bad(inout ledger: Ledger) -> Ledger {
    old(ledger)
}
"#,
        ),
        (
            "old_non_inout_in_via_guard",
            r#"
pub total fn bad(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected if txs == old(txs) => Reject,
    }
{ Status::Rejected }
"#,
        ),
    ];

    for (label, snippet) in bad_cases {
        let full = format!("{header}{snippet}");
        let (_, res) = check_sources(&[
            ("v1.vch".to_string(), v1.clone()),
            (format!("{label}.vch"), full),
        ]);
        let diags = res.expect_err(&format!("expected E0215 for {label}"));
        assert!(
            diags
                .iter()
                .any(|d| d.code == DiagCode::E0215InvalidViaClause),
            "case {label}: expected E0215InvalidViaClause, got {diags:?}"
        );
    }
}

#[test]
fn via_reordered_params_and_multi_inout_dispositions() {
    let src = r#"
pub type Ledger = Map<u64, Int>
pub enum PairOutcome { Both(Ledger, Ledger), OnlyA(Ledger), Neither }
pub enum Code { Full, Partial, Abort }

contract sync(a: Ledger, b: Ledger, flag: bool) -> PairOutcome

pub total fn sync_impl(flag: bool, inout b: Ledger, inout a: Ledger) -> Code
    implements sync(old(a), old(b), flag) via |code| {
        Code::Full => PairOutcome::Both(a, b),
        Code::Partial => PairOutcome::OnlyA(a),
        Code::Abort => PairOutcome::Neither,
    }
{
    if flag { Code::Full } else { Code::Abort }
}
"#;
    let (sm, res) = check_sources(&[("multi.vch".to_string(), src.to_string())]);
    let prog = res.unwrap_or_else(|ds| {
        panic!(
            "unexpected errors:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let f = &prog.functions[0];
    let b_id = f.params[1].id;
    let a_id = f.params[2].id;
    let via = f.via.as_ref().expect("via clause");

    // Contract params (a, b, flag) map to candidate params (2, 1, 0)
    assert_eq!(via.contract_param_map, vec![2, 1, 0]);
    // old_param_locals in candidate param order: [b, a]
    assert_eq!(via.old_param_locals.len(), 2);
    assert_eq!(via.old_param_locals[0].0, b_id);
    assert_eq!(via.old_param_locals[1].0, a_id);

    // Full: both carried
    assert!(via.arms[0].auto_preserve_inouts.is_empty());
    assert_eq!(
        via.arms[0].inout_dispositions,
        vec![
            (b_id, ViaStateDisposition::Carried),
            (a_id, ViaStateDisposition::Carried),
        ]
    );

    // Partial: a carried, b omitted -> auto-preserve b
    assert_eq!(via.arms[1].auto_preserve_inouts, vec![b_id]);
    assert_eq!(
        via.arms[1].inout_dispositions,
        vec![
            (b_id, ViaStateDisposition::Omitted),
            (a_id, ViaStateDisposition::Carried),
        ]
    );

    // Abort: both omitted -> auto-preserve [b, a]
    assert_eq!(via.arms[2].auto_preserve_inouts, vec![b_id, a_id]);
    assert_eq!(
        via.arms[2].inout_dispositions,
        vec![
            (b_id, ViaStateDisposition::Omitted),
            (a_id, ViaStateDisposition::Omitted),
        ]
    );
}

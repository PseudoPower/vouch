#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use num_bigint::BigInt;

use vouch_explore::{
    CheckFinding, MinimalityStatus, SamplingProfile, SearchBudget, ShrinkBudget, SirValue,
    check_candidate, evaluate_function, falsify_candidate, shrink_counterexample,
};
use vouch_front::ast::{EnumId, ValType};
use vouch_front::sema::{TypedContainerOp, TypedExpr, TypedExprKind, TypedStmt};
use vouch_sir::{SIR_VERSION, SirModule, SirParam, compile_single};

const SAMPLING_VCH: &str = r#"
pub enum Pool {
    App,
    System,
    Background,
}

pub enum Op {
    Noop,
    Add(Int),
    Pair(u64, Bool),
}

pub enum Node {
    Leaf,
    Wrap(Option<Node>),
}

pub struct ItemStruct {
    flag: Bool,
    weight: Int,
}

pub total fn use_op(op: Op) -> Int {
    match op {
        Op::Noop => 0,
        Op::Add(x) => x,
        Op::Pair(_, b) => if b { 1 } else { 0 },
    }
}

pub total fn use_node(n: Node) -> Int {
    match n {
        Node::Leaf => 0,
        Node::Wrap(_) => 1,
    }
}

pub total fn use_map_struct(m: Map<u64, ItemStruct>) -> Int {
    m.len()
}

pub total fn use_map_u64_int(m: Map<u64, Int>) -> Int {
    m.len()
}
"#;

const FALSIFY_POOL_MAP_VCH: &str = r#"
pub enum Pool {
    App,
    System,
    Background,
}

pub contract check_pool_limits(pool: Pool, limits: Map<u64, Int>) -> Int
    ensures |res| res >= 0

// Buggy candidate: returns -1 when `Background` is in `limits` with at least 2 entries
// AND either `pool == Pool::Background`, OR (`pool == Pool::System` and `Pool::App` is absent).
// Under sampled `(pool, limits)`, `Pool::Background` + 3-key map fails first, then shrinks
// `limits` (dropping `Pool::App`) and shrinks `pool` (`Background -> System`).
pub total fn check_pool_limits_buggy(pool: Pool, limits: Map<u64, Int>) -> Int
    implements check_pool_limits
{
    let has_app = limits.contains(0u64);
    let has_bg = limits.contains(2u64);
    let n = limits.len();
    match pool {
        Pool::App => 0,
        Pool::System => {
            if has_bg && !has_app && n >= 2 {
                -1
            } else {
                0
            }
        }
        Pool::Background => {
            if has_bg && n >= 2 {
                -1
            } else {
                0
            }
        }
    }
}

// Cross-input law referencing `check_pool_limits` twice so `vouch-sir` classifies it as
// `CrossInput` and `falsify_candidate(..., None, ...)` samples `(pool, limits)` automatically.
law pool_limit_bounded_by_app(pool: Pool, limits: Map<u64, Int>) for check_pool_limits {
    check_pool_limits(pool, limits) >= check_pool_limits(Pool::App, limits)
}
"#;

fn node_enum_depth(val: &SirValue) -> usize {
    match val {
        SirValue::Enum {
            payload: Some(inner),
            ..
        } => 1 + option_node_depth(inner),
        SirValue::Enum { payload: None, .. } => 1,
        _ => 0,
    }
}

fn option_node_depth(val: &SirValue) -> usize {
    match val {
        SirValue::Option(Some(inner)) => 1 + node_enum_depth(inner),
        SirValue::Option(None) => 1,
        _ => 0,
    }
}

fn rewrite_val_type_u64_map_to_pool(ty: &mut ValType, pool_id: EnumId) {
    match ty {
        ValType::Map(k, v) if **k == ValType::U64 && **v == ValType::Int => {
            **k = ValType::Enum(pool_id, "Pool".to_string());
        }
        ValType::Map(k, v) => {
            rewrite_val_type_u64_map_to_pool(k, pool_id);
            rewrite_val_type_u64_map_to_pool(v, pool_id);
        }
        ValType::Option(inner) | ValType::List(inner) | ValType::Checked { inner, .. } => {
            rewrite_val_type_u64_map_to_pool(inner, pool_id);
        }
        ValType::Tuple(elems) => {
            for e in elems {
                rewrite_val_type_u64_map_to_pool(e, pool_id);
            }
        }
        _ => {}
    }
}

fn rewrite_key_expr_to_pool(expr: &mut TypedExpr, pool_id: EnumId) {
    rewrite_expr_u64_map_to_pool(expr, pool_id);
    if let TypedExprKind::U64Lit(idx @ 0..=2) = expr.kind {
        expr.kind = TypedExprKind::EnumLit {
            id: pool_id,
            variant_idx: idx as usize,
            payload: None,
        };
        expr.ty = Some(ValType::Enum(pool_id, "Pool".to_string()));
    }
}

fn rewrite_stmt_u64_map_to_pool(stmt: &mut TypedStmt, pool_id: EnumId) {
    match stmt {
        TypedStmt::Let { ty, value, .. } => {
            rewrite_val_type_u64_map_to_pool(ty, pool_id);
            rewrite_expr_u64_map_to_pool(value, pool_id);
        }
        TypedStmt::Assign { value, .. } | TypedStmt::Expr { expr: value, .. } => {
            rewrite_expr_u64_map_to_pool(value, pool_id);
        }
        TypedStmt::For {
            elem_ty,
            iter,
            body,
            ..
        } => {
            rewrite_val_type_u64_map_to_pool(elem_ty, pool_id);
            rewrite_expr_u64_map_to_pool(iter, pool_id);
            for s in body {
                rewrite_stmt_u64_map_to_pool(s, pool_id);
            }
        }
    }
}

fn rewrite_expr_u64_map_to_pool(expr: &mut TypedExpr, pool_id: EnumId) {
    if let Some(ty) = &mut expr.ty {
        rewrite_val_type_u64_map_to_pool(ty, pool_id);
    }
    match &mut expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. } => {}
        TypedExprKind::IntCast {
            expr: inner,
            from_ty,
            to_ty,
            ..
        } => {
            rewrite_val_type_u64_map_to_pool(from_ty, pool_id);
            rewrite_val_type_u64_map_to_pool(to_ty, pool_id);
            rewrite_expr_u64_map_to_pool(inner, pool_id);
        }
        TypedExprKind::TupleLit(es) | TypedExprKind::StructLit { fields: es, .. } => {
            for e in es {
                rewrite_expr_u64_map_to_pool(e, pool_id);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            rewrite_expr_u64_map_to_pool(inner, pool_id);
        }
        TypedExprKind::OptionSome { elem_ty, value } => {
            rewrite_val_type_u64_map_to_pool(elem_ty, pool_id);
            rewrite_expr_u64_map_to_pool(value, pool_id);
        }
        TypedExprKind::OptionNone { elem_ty } => {
            rewrite_val_type_u64_map_to_pool(elem_ty, pool_id);
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            rewrite_val_type_u64_map_to_pool(elem_ty, pool_id);
            for item in items {
                rewrite_expr_u64_map_to_pool(item, pool_id);
            }
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            rewrite_val_type_u64_map_to_pool(key_ty, pool_id);
            rewrite_val_type_u64_map_to_pool(val_ty, pool_id);
            for (k, v) in entries {
                rewrite_expr_u64_map_to_pool(k, pool_id);
                rewrite_expr_u64_map_to_pool(v, pool_id);
            }
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                rewrite_expr_u64_map_to_pool(p, pool_id);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            rewrite_expr_u64_map_to_pool(lhs, pool_id);
            rewrite_expr_u64_map_to_pool(rhs, pool_id);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr_u64_map_to_pool(cond, pool_id);
            rewrite_expr_u64_map_to_pool(then_branch, pool_id);
            if let Some(eb) = else_branch {
                rewrite_expr_u64_map_to_pool(eb, pool_id);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            rewrite_expr_u64_map_to_pool(scrutinee, pool_id);
            for arm in arms {
                if let Some(g) = &mut arm.guard {
                    rewrite_expr_u64_map_to_pool(g, pool_id);
                }
                rewrite_expr_u64_map_to_pool(&mut arm.body, pool_id);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for arg in args {
                rewrite_expr_u64_map_to_pool(&mut arg.expr, pool_id);
            }
        }
        TypedExprKind::ContainerOp(op) => match op {
            TypedContainerOp::ListLen(e)
            | TypedContainerOp::ListIsEmpty(e)
            | TypedContainerOp::ListSumInt(e)
            | TypedContainerOp::MapLen(e)
            | TypedContainerOp::MapKeys(e)
            | TypedContainerOp::MapValues(e)
            | TypedContainerOp::BytesLen(e)
            | TypedContainerOp::BytesIsEmpty(e)
            | TypedContainerOp::BytesToList(e)
            | TypedContainerOp::BytesFromList(e) => {
                rewrite_expr_u64_map_to_pool(e, pool_id);
            }
            TypedContainerOp::ListGet { list, index }
            | TypedContainerOp::BytesGet { bytes: list, index } => {
                rewrite_expr_u64_map_to_pool(list, pool_id);
                rewrite_expr_u64_map_to_pool(index, pool_id);
            }
            TypedContainerOp::BytesSlice { bytes, start, end } => {
                rewrite_expr_u64_map_to_pool(bytes, pool_id);
                rewrite_expr_u64_map_to_pool(start, pool_id);
                rewrite_expr_u64_map_to_pool(end, pool_id);
            }
            TypedContainerOp::ListContains { list, elem }
            | TypedContainerOp::ListPush { list, elem } => {
                rewrite_expr_u64_map_to_pool(list, pool_id);
                rewrite_expr_u64_map_to_pool(elem, pool_id);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                rewrite_expr_u64_map_to_pool(list, pool_id);
                rewrite_val_type_u64_map_to_pool(&mut param.ty, pool_id);
                rewrite_expr_u64_map_to_pool(body, pool_id);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                rewrite_expr_u64_map_to_pool(list, pool_id);
                rewrite_expr_u64_map_to_pool(init, pool_id);
                rewrite_val_type_u64_map_to_pool(&mut acc_param.ty, pool_id);
                rewrite_val_type_u64_map_to_pool(&mut elem_param.ty, pool_id);
                rewrite_expr_u64_map_to_pool(body, pool_id);
            }
            TypedContainerOp::MapContains { map, key }
            | TypedContainerOp::MapGet { map, key }
            | TypedContainerOp::MapRemove { map, key } => {
                rewrite_expr_u64_map_to_pool(map, pool_id);
                rewrite_key_expr_to_pool(key, pool_id);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                rewrite_expr_u64_map_to_pool(map, pool_id);
                rewrite_key_expr_to_pool(key, pool_id);
                rewrite_expr_u64_map_to_pool(val, pool_id);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                rewrite_expr_u64_map_to_pool(map, pool_id);
                rewrite_val_type_u64_map_to_pool(&mut key_param.ty, pool_id);
                rewrite_val_type_u64_map_to_pool(&mut val_param.ty, pool_id);
                rewrite_expr_u64_map_to_pool(body, pool_id);
            }
        },
        TypedExprKind::Quantifier {
            elem_ty,
            coll,
            body,
            ..
        } => {
            rewrite_val_type_u64_map_to_pool(elem_ty, pool_id);
            rewrite_expr_u64_map_to_pool(coll, pool_id);
            rewrite_expr_u64_map_to_pool(body, pool_id);
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                rewrite_stmt_u64_map_to_pool(s, pool_id);
            }
            if let Some(t) = tail {
                rewrite_expr_u64_map_to_pool(t, pool_id);
            }
        }
        TypedExprKind::CheckedCheck { inner_ty, expr, .. }
        | TypedExprKind::CheckedFromProved { inner_ty, expr, .. }
        | TypedExprKind::CheckedValue { inner_ty, expr, .. } => {
            rewrite_val_type_u64_map_to_pool(inner_ty, pool_id);
            rewrite_expr_u64_map_to_pool(expr, pool_id);
        }
    }
}

fn rewrite_module_map_u64_to_pool(module: &mut SirModule, pool_id: EnumId) {
    for c in &mut module.contracts {
        for p in &mut c.params {
            rewrite_val_type_u64_map_to_pool(&mut p.ty, pool_id);
        }
        rewrite_val_type_u64_map_to_pool(&mut c.ret_ty, pool_id);
        for req in &mut c.requires {
            rewrite_expr_u64_map_to_pool(&mut req.expr, pool_id);
        }
        for ens in &mut c.ensures {
            rewrite_expr_u64_map_to_pool(&mut ens.expr, pool_id);
        }
    }
    for f in &mut module.functions {
        for p in &mut f.params {
            rewrite_val_type_u64_map_to_pool(&mut p.ty, pool_id);
        }
        rewrite_val_type_u64_map_to_pool(&mut f.ret_ty, pool_id);
        for req in &mut f.requires {
            rewrite_expr_u64_map_to_pool(&mut req.expr, pool_id);
        }
        rewrite_expr_u64_map_to_pool(&mut f.body, pool_id);
    }
    for l in &mut module.laws {
        for p in &mut l.params {
            rewrite_val_type_u64_map_to_pool(&mut p.ty, pool_id);
        }
        for req in &mut l.requires {
            rewrite_expr_u64_map_to_pool(&mut req.expr, pool_id);
        }
        rewrite_expr_u64_map_to_pool(&mut l.raw_body, pool_id);
        for ev in &mut l.call_events {
            for arg in &mut ev.args {
                rewrite_expr_u64_map_to_pool(arg, pool_id);
            }
        }
    }
}

#[test]
fn test_enum_sampling_unit_mixed_payload_and_recursive() {
    assert_eq!(SIR_VERSION, "sir-s3-v0");

    let (_sm, res) = compile_single("sampling.vch", SAMPLING_VCH);
    let module = res.unwrap_or_else(|ds| panic!("compile failed: {ds:?}"));
    let profile = SamplingProfile::default();

    // 1. Unit enum `Pool { App, System, Background }` returns all 3 variants in declaration order.
    let pool_decl = module.find_enum("Pool").unwrap();
    let pool_ty = ValType::Enum(pool_decl.id, "Pool".to_string());
    let pool_samples = profile.sample_type(&module, &pool_ty, 16);
    assert_eq!(
        pool_samples
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        vec!["App", "System", "Background"]
    );
    assert_eq!(
        pool_samples
            .iter()
            .map(|v| match v {
                SirValue::Enum { variant_idx, .. } => *variant_idx,
                _ => panic!("expected Enum"),
            })
            .collect::<Vec<_>>(),
        vec![0, 1, 2]
    );
    assert_eq!(profile.sample_type(&module, &pool_ty, 2).len(), 2);
    assert!(profile.sample_type(&module, &pool_ty, 0).is_empty());

    let pool_param = SirParam {
        id: vouch_front::sema::LocalId(0),
        mode: vouch_front::ast::ParamMode::In,
        name: "pool".to_string(),
        ty: pool_ty.clone(),
        span: pool_decl.span,
    };
    let pool_dom = profile.sample_input_domain(&module, &[pool_param], 16);
    let (pool_pts, truncated) = pool_dom.enumerate_bounded(16);
    assert!(!truncated);
    assert_eq!(pool_pts.len(), 3);
    assert_eq!(pool_pts[0][0].to_string(), "App");
    assert_eq!(pool_pts[1][0].to_string(), "System");
    assert_eq!(pool_pts[2][0].to_string(), "Background");

    // 2. Mixed payload enum `Op { Noop, Add(Int), Pair(u64, Bool) }` with `max_items = 4`:
    //    emits unit variant `Noop` first, then round-robins across `Add` and `Pair`.
    let op_fn = module.find_function("use_op").unwrap();
    let op_ty = &op_fn.params[0].ty;
    let op_samples = profile.sample_type(&module, op_ty, 4);
    assert_eq!(op_samples.len(), 4);
    assert_eq!(op_samples[0].to_string(), "Noop");
    assert_eq!(op_samples[1].to_string(), "Add(0)");
    assert_eq!(op_samples[2].to_string(), "Pair((1, false))");
    assert_eq!(op_samples[3].to_string(), "Add(1)");

    let op_dom = profile.sample_input_domain(&module, &op_fn.params, 4);
    let (op_pts, _) = op_dom.enumerate_bounded(16);
    assert_eq!(op_pts.len(), 4);
    assert_eq!(op_pts[2][0].to_string(), "Pair((1, false))");

    // 3. Recursive enum `Node { Leaf, Wrap(Option<Node>) }` terminates safely via `MAX_SAMPLE_DEPTH`.
    let node_fn = module.find_function("use_node").unwrap();
    let node_ty = &node_fn.params[0].ty;
    let node_samples = profile.sample_type(&module, node_ty, 32);
    assert!(
        node_samples.len() >= 3,
        "expected unit + nested Wrap samples, got {node_samples:?}"
    );
    assert_eq!(node_samples[0].to_string(), "Leaf");
    assert_eq!(node_samples[1].to_string(), "Wrap(None)");
    assert_eq!(node_samples[2].to_string(), "Wrap(Some(Leaf))");
    for sv in &node_samples {
        let depth = node_enum_depth(sv);
        assert!(
            depth <= 7,
            "recursive Node sample exceeded depth cap ({depth}): {sv}"
        );
        // Also ensure sampled values evaluate cleanly in the interpreter.
        evaluate_function(&module, node_fn.id, std::slice::from_ref(sv), 20_000).unwrap();
    }
    let node_dom = profile.sample_input_domain(&module, &node_fn.params, 8);
    let (node_pts, _) = node_dom.enumerate_bounded(16);
    assert_eq!(node_pts.len(), node_samples.len().min(8));
}

#[test]
fn test_generalized_map_sampling_and_legacy_u64_int_unchanged() {
    let (_sm, res) = compile_single("sampling.vch", SAMPLING_VCH);
    let module = res.unwrap();
    let profile = SamplingProfile::default();

    let pool_decl = module.find_enum("Pool").unwrap();
    let pool_ty = ValType::Enum(pool_decl.id, "Pool".to_string());

    // 1. Generalized `Map<Pool, Int>`: empty -> 1-entry -> 2-entry -> 3-entry maps, deduplicated.
    let map_pool_ty = ValType::Map(Box::new(pool_ty.clone()), Box::new(ValType::Int));
    let pool_maps = profile.sample_type(&module, &map_pool_ty, 64);
    assert_eq!(
        pool_maps.len(),
        1 + 9 + 9 + 27,
        "expected 1 empty + 9 one-entry + 9 two-entry + 27 three-entry maps"
    );
    let unique_pool_maps: BTreeSet<SirValue> = pool_maps.iter().cloned().collect();
    assert_eq!(unique_pool_maps.len(), pool_maps.len());

    let lens: Vec<usize> = pool_maps
        .iter()
        .map(|v| match v {
            SirValue::Map(m) => m.len(),
            _ => panic!("expected Map"),
        })
        .collect();
    assert_eq!(lens[0], 0);
    assert!(lens[1..10].iter().all(|&l| l == 1));
    assert!(lens[10..19].iter().all(|&l| l == 2));
    assert!(lens[19..46].iter().all(|&l| l == 3));
    assert_eq!(profile.sample_type(&module, &map_pool_ty, 1).len(), 1);
    assert!(profile.sample_type(&module, &map_pool_ty, 0).is_empty());

    let two_params = vec![
        SirParam {
            id: vouch_front::sema::LocalId(0),
            mode: vouch_front::ast::ParamMode::In,
            name: "pool".to_string(),
            ty: pool_ty,
            span: pool_decl.span,
        },
        SirParam {
            id: vouch_front::sema::LocalId(1),
            mode: vouch_front::ast::ParamMode::In,
            name: "limits".to_string(),
            ty: map_pool_ty,
            span: pool_decl.span,
        },
    ];
    let compact_profile = SamplingProfile {
        balance_min: 0,
        balance_max: 1,
        ..SamplingProfile::default()
    };
    let domain = compact_profile.sample_input_domain(&module, &two_params, 64);
    let (pts, _) = domain.enumerate_bounded(64);
    assert_eq!(pts.len(), 3 * 16);

    // 2. Generalized `Map<u64, ItemStruct>`: empty -> 1-entry -> 2-entry -> 3-entry maps.
    let map_struct_fn = module.find_function("use_map_struct").unwrap();
    let map_struct_ty = &map_struct_fn.params[0].ty;
    let three_key_profile = SamplingProfile {
        u64_keys: vec![1, 2, 3],
        balance_min: 0,
        balance_max: 1,
        ..SamplingProfile::default()
    };
    let struct_maps = three_key_profile.sample_type(&module, map_struct_ty, 64);
    // 3 ItemStruct values (`{flag: false, weight: 0/1}`, `{flag: true, weight: 0}`):
    // 1 empty + 3*3 (9) 1-entry + 3*3 (9) 2-entry + 3*3*3 (27) 3-entry = 46.
    assert_eq!(struct_maps.len(), 46);
    let struct_lens: Vec<usize> = struct_maps
        .iter()
        .map(|v| match v {
            SirValue::Map(m) => m.len(),
            _ => panic!("expected Map"),
        })
        .collect();
    assert_eq!(struct_lens[0], 0);
    assert!(struct_lens[1..10].iter().all(|&l| l == 1));
    assert!(struct_lens[10..19].iter().all(|&l| l == 2));
    assert!(struct_lens[19..46].iter().all(|&l| l == 3));
    let unique_struct_maps: BTreeSet<SirValue> = struct_maps.iter().cloned().collect();
    assert_eq!(unique_struct_maps.len(), struct_maps.len());

    // 3. Legacy `Map<u64, Int>` arm remains 100% unchanged (no empty map, 3^2 = 9 two-key maps).
    let legacy_fn = module.find_function("use_map_u64_int").unwrap();
    let legacy_maps = profile.sample_type(&module, &legacy_fn.params[0].ty, 64);
    assert_eq!(legacy_maps.len(), 9);
    for (idx, m) in legacy_maps.iter().enumerate() {
        let SirValue::Map(entries) = m else {
            panic!("expected Map");
        };
        assert_eq!(entries.len(), 2);
        assert_eq!(
            entries.get(&SirValue::U64(1)),
            Some(&SirValue::Int(BigInt::from((idx / 3) as i64)))
        );
        assert_eq!(
            entries.get(&SirValue::U64(2)),
            Some(&SirValue::Int(BigInt::from((idx % 3) as i64)))
        );
    }
}

#[test]
fn test_enum_shrinking_and_automatic_falsify_on_pool_and_map_pool_int() {
    let (_sm, res) = compile_single("falsify_pool_map.vch", FALSIFY_POOL_MAP_VCH);
    let mut module = res.unwrap_or_else(|ds| panic!("compile failed: {ds:?}"));
    let pool_id = module.find_enum("Pool").unwrap().id;
    rewrite_module_map_u64_to_pool(&mut module, pool_id);

    let buggy_fn = module.find_function("check_pool_limits_buggy").unwrap();
    let profile = SamplingProfile {
        balance_min: 0,
        balance_max: 1,
        ..SamplingProfile::default()
    };

    // 1. Automatic `falsify_candidate` with NO explicit domain/TOML file (via cross-input law
    //    auto-sampling on `input_domain: None`): discovers `(Background, 3-key map)` and shrinks
    //    to `(System, {System: 0, Background: 0})` at `LocalMinimum`!
    let auto_cross_report = falsify_candidate(
        &module,
        buggy_fn,
        None,
        Some(&profile),
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(auto_cross_report.finding, CheckFinding::Falsified);
    let cross_shrink = auto_cross_report
        .shrink
        .as_ref()
        .expect("expected shrink report");
    assert_eq!(cross_shrink.minimality, MinimalityStatus::LocalMinimum);
    assert_eq!(
        cross_shrink
            .original_input
            .get("pool")
            .map(ToString::to_string)
            .as_deref(),
        Some("Background")
    );
    assert_eq!(
        cross_shrink
            .shrunk_input
            .get("pool")
            .map(ToString::to_string)
            .as_deref(),
        Some("System")
    );
    let SirValue::Map(orig_map) = cross_shrink.original_input.get("limits").unwrap() else {
        panic!("expected limits Map");
    };
    assert_eq!(orig_map.len(), 3);
    let SirValue::Map(shrunk_map) = cross_shrink.shrunk_input.get("limits").unwrap() else {
        panic!("expected shrunk limits Map");
    };
    assert_eq!(shrunk_map.len(), 2);
    let shrunk_keys: Vec<String> = shrunk_map.keys().map(ToString::to_string).collect();
    assert_eq!(shrunk_keys, vec!["System", "Background"]);
    assert!(cross_shrink.shrink_steps >= 2);

    // 2. Automatic `falsify_candidate` over `sample_input_domain` (no explicit points/TOML file)
    //    on `EnsuresViolated` directly for `(pool: Pool, limits: Map<Pool, Int>)`.
    let sampled_dom = profile.sample_input_domain(&module, &buggy_fn.params, 256);
    let auto_dom_report = falsify_candidate(
        &module,
        buggy_fn,
        Some(&sampled_dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(auto_dom_report.finding, CheckFinding::Falsified);
    let dom_shrink = auto_dom_report
        .shrink
        .as_ref()
        .expect("expected shrink report");
    assert_eq!(dom_shrink.final_failure.kind, "EnsuresViolated");
    assert_eq!(dom_shrink.minimality, MinimalityStatus::LocalMinimum);
    assert_eq!(
        dom_shrink
            .original_input
            .get("pool")
            .map(ToString::to_string)
            .as_deref(),
        Some("Background")
    );
    assert_eq!(
        dom_shrink
            .shrunk_input
            .get("pool")
            .map(ToString::to_string)
            .as_deref(),
        Some("System")
    );
    let SirValue::Map(dom_orig_map) = dom_shrink.original_input.get("limits").unwrap() else {
        panic!("expected Map");
    };
    assert_eq!(dom_orig_map.len(), 3);
    let SirValue::Map(dom_shrunk_map) = dom_shrink.shrunk_input.get("limits").unwrap() else {
        panic!("expected shrunk Map");
    };
    assert_eq!(
        dom_shrunk_map
            .keys()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        vec!["System", "Background"]
    );

    // 3. Direct `check_candidate` + `shrink_counterexample` also verifies shrinking to the
    //    earliest unit variant `Pool::App` when `App` also fails, and shrinking payload enums (`Op`).
    let op_src = r#"
        pub enum Op {
            Noop,
            Add(Int),
            Pair(u64, Bool),
        }

        contract op_safe(op: Op) -> Int
            ensures |res| res >= 0

        pub total fn op_bad(op: Op) -> Int implements op_safe {
            match op {
                Op::Noop => -1,
                Op::Add(x) => if x >= 3 { -1 } else { 0 },
                Op::Pair(_, b) => if b { -1 } else { 0 },
            }
        }
    "#;
    let (_sm2, res2) = compile_single("op_shrink.vch", op_src);
    let op_mod = res2.unwrap();
    let op_bad = op_mod.find_function("op_bad").unwrap();
    let op_decl = op_mod.find_enum("Op").unwrap();
    let pair_val = SirValue::Enum {
        id: op_decl.id,
        enum_name: "Op".to_string(),
        variant_idx: 2,
        variant_name: "Pair".to_string(),
        payload: Some(Box::new(SirValue::Tuple(vec![
            SirValue::U64(99),
            SirValue::Bool(true),
        ]))),
    };
    let op_dom = vouch_explore::InputDomainSpec::ExplicitPoints {
        param_names: vec!["op".to_string()],
        points: vec![vec![pair_val]],
        display: "Pair((99, true))".to_string(),
    };
    let op_check = check_candidate(
        &op_mod,
        op_bad,
        Some(&op_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(op_check.finding, CheckFinding::Falsified);
    let op_shrink = shrink_counterexample(
        &op_mod,
        op_bad,
        op_check.failure.as_ref().unwrap(),
        ShrinkBudget::default(),
    );
    assert_eq!(
        op_shrink
            .shrunk_input
            .get("op")
            .map(ToString::to_string)
            .as_deref(),
        Some("Noop"),
        "Op::Pair((99, true)) must shrink to earlier failing unit variant Op::Noop"
    );
    assert_eq!(op_shrink.minimality, MinimalityStatus::LocalMinimum);
}

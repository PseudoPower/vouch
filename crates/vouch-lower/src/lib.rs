#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vouch_front::ast::{
    BinOp, Determinism, EnumId as FrontEnumId, FnFlavor, ParamMode, QuantifierKind,
    StructId as FrontStructId, UnaryOp, ValType,
};
use vouch_front::collect_type_predicates_with_decls;
use vouch_front::sema::{
    CallTarget, FnId, FnRole, LocalId, TypedCallArg, TypedContainerOp, TypedExprKind,
    TypedMatchArm, TypedParam, TypedPattern, TypedStmt,
};
use vouch_front::span::{SourceMap, Span};
use vouch_kernel::{
    DefId, EnumId, ObligationId, ProofObligation, PropertyKind, SourceOrigin, StructId, VarId,
    VclBinOp, VclContainerOp, VclDef, VclEnumDecl, VclEnv, VclGoal, VclMatchArm, VclPattern,
    VclPredGoal, VclProp, VclStructDecl, VclTerm, VclType, VclUnaryOp, VclValue, props_alpha_eq,
    try_subst_term, unproved_checked_sites_in_env,
};
use vouch_sir::{
    DecisionCase, DecisionExpect, NormalizedLawKind, SirContract, SirEnsures, SirExpr, SirFunction,
    SirLaw, SirModule, SirParam, SirViaClause, SlotPattern,
};

/// Fault injection hooks used exclusively by T08 / T15 regression tests to verify that
/// SIR↔VCL dual-evaluation catches lowering bugs and blocks certificate issuance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LowerFault {
    #[default]
    None,
    /// Corrupt `for`-loop early `return` lowering so `Return(r)` turns into `Continue(state)`.
    DropLoopEarlyReturn,
    /// Corrupt `Map::map_values` key parameter binding so `id` freezes to constant `1u64`.
    FreezeMapValuesKeyToOne,
    /// Corrupt `via` lowering (`T15`): omit automatic `s_new == s_old` checks in `f$adapter_ok`.
    DropViaFramePreserve,
    /// Corrupt `inout` lowering (`T15`): bind entry `s_old` instead of mutated `s_new` in `f`'s return tuple.
    DropInOutFinalBinding,
}

#[derive(Debug, Clone)]
pub enum LowerError {
    PlainFunctionNotAdmissible { fn_name: String, span: Span },
    AbstractContractInTerm { callee: String, span: Span },
    UnsupportedImperativeControlFlow { reason: String, span: Span },
    IdSpaceExhausted { kind: &'static str, span: Span },
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LowerError::PlainFunctionNotAdmissible { fn_name, .. } => write!(
                f,
                "function '{fn_name}' is plain `fn`; mark `total fn` (or `pure fn`) for VCL kernel admission"
            ),
            LowerError::AbstractContractInTerm { callee, .. } => {
                write!(
                    f,
                    "abstract contract '{callee}' cannot be lowered to a VCL function call"
                )
            }
            LowerError::UnsupportedImperativeControlFlow { reason, .. } => {
                write!(f, "unsupported control flow in VCL lowerer: {reason}")
            }
            LowerError::IdSpaceExhausted { kind, .. } => {
                write!(f, "VCL lowerer exhausted available {kind} space")
            }
        }
    }
}

impl LowerError {
    pub fn span(&self) -> Span {
        match self {
            LowerError::PlainFunctionNotAdmissible { span, .. }
            | LowerError::AbstractContractInTerm { span, .. }
            | LowerError::UnsupportedImperativeControlFlow { span, .. }
            | LowerError::IdSpaceExhausted { span, .. } => *span,
        }
    }
}

pub struct LoweredEnv {
    pub env: VclEnv,
    pub target_def: DefId,
    /// Ordered lifted closure `DefId`s per closure kind (`"map"`, `"filter"`, `"fold"`,
    /// `"map_values"`, `"for_step"`, `"quant"`), recorded in exact lowering order
    /// (target + dependencies strictly before any Law-only helpers), independent of numeric IDs.
    pub lifted_by_kind: BTreeMap<String, Vec<DefId>>,
    pub via_adapter_ok_def: Option<DefId>,
    pub via_obs_def: Option<DefId>,
    pub via_dec_eval_def: Option<DefId>,
}

/// Backwards-compatible alias for S0 callers.
pub type LoweredTarget = LoweredEnv;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsupportedObligation {
    pub contract_name: String,
    pub contract_version: Option<String>,
    pub law_name: String,
    pub target_name: String,
    pub reason: String,
}

pub struct LoweredTargetWithObligations {
    pub lowered: LoweredEnv,
    pub obligations: Vec<ProofObligation>,
    pub unsupported_obligations: Vec<UnsupportedObligation>,
}

/// Closed decision goal lowered from a `DecisionCase` (`expect` -> `EvalEq`, `expect_where` -> `EvalPred`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoweredDecisionGoal {
    EvalEq(VclGoal),
    EvalPred(VclPredGoal),
}

pub fn fn_has_inout(f: &SirFunction) -> bool {
    f.params.iter().any(|p| p.mode == ParamMode::InOut)
}

pub fn fn_inout_params(f: &SirFunction) -> Vec<&SirParam> {
    f.params
        .iter()
        .filter(|p| p.mode == ParamMode::InOut)
        .collect()
}

pub fn lowered_fn_ret_type(f: &SirFunction) -> VclType {
    let base = lower_val_type(&f.ret_ty);
    let inouts = fn_inout_params(f);
    if inouts.is_empty() {
        base
    } else {
        let mut items = Vec::with_capacity(1 + inouts.len());
        items.push(base);
        for p in inouts {
            items.push(lower_val_type(&p.ty));
        }
        VclType::Tuple(items)
    }
}

pub fn lower_val_type(ty: &ValType) -> VclType {
    match ty {
        ValType::Bool => VclType::Bool,
        ValType::Int => VclType::Int,
        ValType::I64 => VclType::I64,
        ValType::U64 => VclType::U64,
        ValType::U32 => VclType::U32,
        ValType::U8 => VclType::U8,
        ValType::Bytes => VclType::Bytes,
        ValType::Tuple(ts) => {
            if ts.is_empty() {
                VclType::Unit
            } else {
                VclType::Tuple(ts.iter().map(lower_val_type).collect())
            }
        }
        ValType::Option(t) => VclType::Option(Box::new(lower_val_type(t))),
        ValType::List(t) => VclType::List(Box::new(lower_val_type(t))),
        ValType::Map(k, v) => {
            VclType::Map(Box::new(lower_val_type(k)), Box::new(lower_val_type(v)))
        }
        ValType::Struct(FrontStructId(id), _) => VclType::Struct(StructId(*id)),
        ValType::Enum(FrontEnumId(id), _) => VclType::Enum(EnumId(*id)),
        ValType::Checked { inner, pred_id, .. } => VclType::Checked {
            inner: Box::new(lower_val_type(inner)),
            pred: DefId(pred_id.0),
        },
    }
}

fn collect_type_preds_in_module(ty: &ValType, module: &SirModule, out: &mut Vec<FnId>) {
    collect_type_predicates_with_decls(ty, &module.structs, &module.enums, out);
}

fn collect_pattern_preds_in_module(pat: &TypedPattern, module: &SirModule, out: &mut Vec<FnId>) {
    match pat {
        TypedPattern::Wildcard(_)
        | TypedPattern::BoolLit(_, _)
        | TypedPattern::IntLit(_, _)
        | TypedPattern::I64Lit(_, _)
        | TypedPattern::U64Lit(_, _)
        | TypedPattern::U32Lit(_, _)
        | TypedPattern::U8Lit(_, _)
        | TypedPattern::BytesLit(_, _)
        | TypedPattern::OptionNone(_) => {}
        TypedPattern::Bind { ty, .. } => collect_type_preds_in_module(ty, module, out),
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_preds_in_module(p, module, out);
            }
        }
        TypedPattern::OptionSome(p, _) => collect_pattern_preds_in_module(p, module, out),
        TypedPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_preds_in_module(p, module, out);
            }
        }
    }
}

fn collect_stmts_deps_in_module(stmts: &[TypedStmt], module: &SirModule, out: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            TypedStmt::Let { ty, value, .. } => {
                collect_type_preds_in_module(ty, module, out);
                collect_expr_deps_in_module(value, module, out);
            }
            TypedStmt::Assign { value, .. } => collect_expr_deps_in_module(value, module, out),
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                ..
            } => {
                collect_type_preds_in_module(elem_ty, module, out);
                collect_pattern_preds_in_module(pattern, module, out);
                collect_expr_deps_in_module(iter, module, out);
                collect_stmts_deps_in_module(body, module, out);
            }
            TypedStmt::Expr { expr, .. } => collect_expr_deps_in_module(expr, module, out),
        }
    }
}

fn collect_expr_deps_in_module(expr: &SirExpr, module: &SirModule, out: &mut Vec<FnId>) {
    if let Some(ty) = &expr.ty {
        collect_type_preds_in_module(ty, module, out);
    }
    match &expr.kind {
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
            collect_type_preds_in_module(from_ty, module, out);
            collect_type_preds_in_module(to_ty, module, out);
            collect_expr_deps_in_module(inner, module, out);
        }
        TypedExprKind::OptionNone { elem_ty } => {
            collect_type_preds_in_module(elem_ty, module, out);
        }
        TypedExprKind::OptionSome { elem_ty, value } => {
            collect_type_preds_in_module(elem_ty, module, out);
            collect_expr_deps_in_module(value, module, out);
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            collect_type_preds_in_module(elem_ty, module, out);
            for x in items {
                collect_expr_deps_in_module(x, module, out);
            }
        }
        TypedExprKind::TupleLit(xs) | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_expr_deps_in_module(x, module, out);
            }
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_type_preds_in_module(key_ty, module, out);
            collect_type_preds_in_module(val_ty, module, out);
            for (k, v) in entries {
                collect_expr_deps_in_module(k, module, out);
                collect_expr_deps_in_module(v, module, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_expr_deps_in_module(inner, module, out);
        }
        TypedExprKind::CheckedCheck {
            inner_ty,
            pred_id,
            expr: inner,
            ..
        }
        | TypedExprKind::CheckedFromProved {
            inner_ty,
            pred_id,
            expr: inner,
            ..
        }
        | TypedExprKind::CheckedValue {
            inner_ty,
            pred_id,
            expr: inner,
            ..
        } => {
            out.push(*pred_id);
            collect_type_preds_in_module(inner_ty, module, out);
            collect_expr_deps_in_module(inner, module, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_expr_deps_in_module(p, module, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_deps_in_module(lhs, module, out);
            collect_expr_deps_in_module(rhs, module, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_deps_in_module(cond, module, out);
            collect_expr_deps_in_module(then_branch, module, out);
            if let Some(eb) = else_branch {
                collect_expr_deps_in_module(eb, module, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_expr_deps_in_module(scrutinee, module, out);
            for a in arms {
                collect_pattern_preds_in_module(&a.pattern, module, out);
                if let Some(g) = &a.guard {
                    collect_expr_deps_in_module(g, module, out);
                }
                collect_expr_deps_in_module(&a.body, module, out);
            }
        }
        TypedExprKind::Call { target, args, .. } => {
            if let CallTarget::Function(fid) = target {
                out.push(*fid);
            }
            for a in args {
                collect_expr_deps_in_module(&a.expr, module, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a) => collect_expr_deps_in_module(a, module, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b } => {
                collect_expr_deps_in_module(a, module, out);
                collect_expr_deps_in_module(b, module, out);
            }
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_expr_deps_in_module(map, module, out);
                collect_expr_deps_in_module(key, module, out);
                collect_expr_deps_in_module(val, module, out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_type_preds_in_module(&param.ty, module, out);
                collect_expr_deps_in_module(list, module, out);
                collect_expr_deps_in_module(body, module, out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_type_preds_in_module(&acc_param.ty, module, out);
                collect_type_preds_in_module(&elem_param.ty, module, out);
                collect_expr_deps_in_module(list, module, out);
                collect_expr_deps_in_module(init, module, out);
                collect_expr_deps_in_module(body, module, out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_type_preds_in_module(&key_param.ty, module, out);
                collect_type_preds_in_module(&val_param.ty, module, out);
                collect_expr_deps_in_module(map, module, out);
                collect_expr_deps_in_module(body, module, out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            elem_ty,
            coll,
            body,
            ..
        } => {
            collect_type_preds_in_module(elem_ty, module, out);
            collect_pattern_preds_in_module(pattern, module, out);
            collect_expr_deps_in_module(coll, module, out);
            collect_expr_deps_in_module(body, module, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_stmts_deps_in_module(stmts, module, out);
            if let Some(t) = tail {
                collect_expr_deps_in_module(t, module, out);
            }
        }
    }
}

fn collect_fn_deps_in_module(
    func: &SirFunction,
    include_via: bool,
    module: &SirModule,
    out: &mut Vec<FnId>,
) {
    for p in &func.params {
        collect_type_preds_in_module(&p.ty, module, out);
    }
    collect_type_preds_in_module(&func.ret_ty, module, out);
    for r in &func.requires {
        collect_expr_deps_in_module(&r.expr, module, out);
    }
    collect_expr_deps_in_module(&func.body, module, out);
    if include_via && let Some(via) = &func.via {
        if let Some(c) = module.contract(via.contract_id) {
            for cp in &c.params {
                collect_type_preds_in_module(&cp.ty, module, out);
            }
            collect_type_preds_in_module(&c.ret_ty, module, out);
        }
        for arm in &via.arms {
            collect_pattern_preds_in_module(&arm.pattern, module, out);
            if let Some(g) = &arm.guard {
                collect_expr_deps_in_module(g, module, out);
            }
            collect_expr_deps_in_module(&arm.body, module, out);
        }
    }
}

fn collect_contract_sig_preds(contract: &SirContract, module: &SirModule, out: &mut Vec<FnId>) {
    for p in &contract.params {
        collect_type_preds_in_module(&p.ty, module, out);
    }
    collect_type_preds_in_module(&contract.ret_ty, module, out);
}

fn collect_module_decl_preds(module: &SirModule, out: &mut Vec<FnId>) {
    for s in &module.structs {
        for (_, fty) in &s.fields {
            collect_type_preds_in_module(fty, module, out);
        }
    }
    for e in &module.enums {
        for (_, vty) in &e.variants {
            if let Some(t) = vty {
                collect_type_preds_in_module(t, module, out);
            }
        }
    }
}

pub fn lower_function_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
) -> Result<LoweredEnv, LowerError> {
    lower_function_env_with_fault(module, sm, target_fn_id, LowerFault::None)
}

pub fn lower_function_env_with_fault(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
    fault: LowerFault,
) -> Result<LoweredEnv, LowerError> {
    lower_function_env_inner(module, sm, target_fn_id, fault, IdLimits::default())
}

fn lower_function_env_inner(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
    fault: LowerFault,
    limits: IdLimits,
) -> Result<LoweredEnv, LowerError> {
    let mut reachable = BTreeSet::new();
    let mut queue = vec![target_fn_id];
    while let Some(fid) = queue.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            collect_fn_deps_in_module(func, fid == target_fn_id, module, &mut queue);
        }
    }

    let max_fn_id = module.functions.iter().map(|f| f.id.0).max().unwrap_or(0);
    let max_param_local = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .max()
        .unwrap_or(0);

    let structs: Vec<VclStructDecl> = module
        .structs
        .iter()
        .map(|s| VclStructDecl {
            id: StructId(s.id.0),
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|(n, t)| (n.clone(), lower_val_type(t)))
                .collect(),
        })
        .collect();

    let enums: Vec<VclEnumDecl> = module
        .enums
        .iter()
        .map(|e| VclEnumDecl {
            id: EnumId(e.id.0),
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|(n, t)| (n.clone(), t.as_ref().map(lower_val_type)))
                .collect(),
        })
        .collect();

    let used_defs: BTreeSet<u32> = module.functions.iter().map(|f| f.id.0).collect();
    let used_vars: BTreeSet<u32> = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .collect();
    let used_locals = collect_all_module_local_ids(module);
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault,
        contract_call_subst: None,
        def_alloc: IdAllocator::new(
            "DefId",
            used_defs,
            max_fn_id.checked_add(1000).unwrap_or(1000),
            limits.max_def_id,
        ),
        var_alloc: IdAllocator::new(
            "VarId",
            used_vars,
            max_param_local
                .max(100_000)
                .checked_add(1)
                .unwrap_or(100_001),
            limits.max_var_id,
        ),
        synth_local_alloc: IdAllocator::new(
            "LocalId",
            used_locals,
            0x8000_0000,
            limits.max_local_id,
        ),
        lifted_prefix: "lifted",
        lifted_defs: Vec::new(),
        next_checked_site_id: 0,
    };

    let mut user_defs = Vec::with_capacity(reachable.len());
    for &fid in &reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    // Ensure any `Checked<T, P>` predicates referenced by other `module.structs` / `module.enums`
    // declarations in `VclEnv` are lowered AFTER `reachable` (preserving target `@lifted` indices).
    let mut decl_queue = Vec::new();
    collect_module_decl_preds(module, &mut decl_queue);
    let mut extra_decl_fns = BTreeSet::new();
    while let Some(fid) = decl_queue.pop() {
        if reachable.contains(&fid) || !extra_decl_fns.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            collect_fn_deps_in_module(func, false, module, &mut decl_queue);
        }
    }
    for fid in extra_decl_fns {
        let func = module
            .function(fid)
            .expect("type-declaration predicate FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    let target_fn = module
        .function(target_fn_id)
        .expect("target FnId must exist in SirModule");

    let mut via_defs = Vec::new();
    let (via_adapter_ok_def, via_obs_def, via_dec_eval_def) = if let Some(via) = &target_fn.via {
        let lowered_via = ctx.lower_via_defs(target_fn, via)?;
        let adapter_id = lowered_via.adapter_ok.id;
        let obs_id = lowered_via.obs.id;
        let dec_eval_id = lowered_via.dec_eval.id;
        via_defs.push(lowered_via.adapter_ok);
        via_defs.push(lowered_via.obs);
        via_defs.push(lowered_via.dec_eval);
        (Some(adapter_id), Some(obs_id), Some(dec_eval_id))
    } else {
        (None, None, None)
    };

    let lifted_by_kind = collect_lifted_by_kind(&ctx.lifted_defs);
    let mut all_defs = ctx.lifted_defs;
    all_defs.extend(user_defs);
    all_defs.extend(via_defs);

    Ok(LoweredEnv {
        env: VclEnv {
            source_policy_digest: target_fn
                .verify_policy
                .as_ref()
                .map(|_| target_fn.semantic_digest.clone()),
            structs,
            enums,
            defs: all_defs,
        },
        target_def: DefId(target_fn_id.0),
        lifted_by_kind,
        via_adapter_ok_def,
        via_obs_def,
        via_dec_eval_def,
    })
}

/// Independently lower `target_fn_id`, its reachable dependencies, any additional helper
/// functions referenced only by contract/law preconditions or bodies, and every eligible
/// deterministic single-point `SirLaw` into closed `ProofObligation` goals.
pub fn lower_function_env_with_obligations(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
) -> Result<LoweredTargetWithObligations, LowerError> {
    lower_function_env_with_obligations_inner(module, sm, target_fn_id, IdLimits::default())
}

fn lower_function_env_with_obligations_inner(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
    limits: IdLimits,
) -> Result<LoweredTargetWithObligations, LowerError> {
    let mut target_reachable = BTreeSet::new();
    let mut queue = vec![target_fn_id];
    while let Some(fid) = queue.pop() {
        if !target_reachable.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            collect_fn_deps_in_module(func, fid == target_fn_id, module, &mut queue);
        }
    }

    let max_fn_id = module.functions.iter().map(|f| f.id.0).max().unwrap_or(0);
    let max_param_local = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .max()
        .unwrap_or(0);

    let structs: Vec<VclStructDecl> = module
        .structs
        .iter()
        .map(|s| VclStructDecl {
            id: StructId(s.id.0),
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|(n, t)| (n.clone(), lower_val_type(t)))
                .collect(),
        })
        .collect();

    let enums: Vec<VclEnumDecl> = module
        .enums
        .iter()
        .map(|e| VclEnumDecl {
            id: EnumId(e.id.0),
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|(n, t)| (n.clone(), t.as_ref().map(lower_val_type)))
                .collect(),
        })
        .collect();

    let used_defs: BTreeSet<u32> = module.functions.iter().map(|f| f.id.0).collect();
    let used_vars: BTreeSet<u32> = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .collect();
    let used_locals = collect_all_module_local_ids(module);
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault: LowerFault::None,
        contract_call_subst: None,
        def_alloc: IdAllocator::new(
            "DefId",
            used_defs,
            max_fn_id.checked_add(1000).unwrap_or(1000),
            limits.max_def_id,
        ),
        var_alloc: IdAllocator::new(
            "VarId",
            used_vars,
            max_param_local
                .max(100_000)
                .checked_add(1)
                .unwrap_or(100_001),
            limits.max_var_id,
        ),
        synth_local_alloc: IdAllocator::new(
            "LocalId",
            used_locals,
            0x8000_0000,
            limits.max_local_id,
        ),
        lifted_prefix: "lifted",
        lifted_defs: Vec::new(),
        next_checked_site_id: 0,
    };

    // Lower `target_fn` and its reachable callees/predicates FIRST to preserve exact lifted-def indices.
    let mut user_defs = Vec::with_capacity(target_reachable.len());
    for &fid in &target_reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    let target_fn = module
        .function(target_fn_id)
        .expect("target FnId must exist in SirModule");

    let mut via_defs = Vec::new();
    let (via_adapter_ok_def, via_obs_def, via_dec_eval_def) = if let Some(via) = &target_fn.via {
        let lowered_via = ctx.lower_via_defs(target_fn, via)?;
        let adapter_id = lowered_via.adapter_ok.id;
        let obs_id = lowered_via.obs.id;
        let dec_eval_id = lowered_via.dec_eval.id;
        via_defs.push(lowered_via.adapter_ok);
        via_defs.push(lowered_via.obs);
        via_defs.push(lowered_via.dec_eval);
        (Some(adapter_id), Some(obs_id), Some(dec_eval_id))
    } else {
        (None, None, None)
    };

    // Independently enumerate and lower K2 source obligations STRICTLY AFTER `target_fn`,
    // its reachable callees, and `via_defs` so target `@lifted(kind, index)` ordering and
    // `target_digest` never change.
    let mut lowered_fn_ids = target_reachable;
    let mut extra_user_defs: Vec<VclDef> = Vec::new();

    // Ensure any `Checked<T, P>` predicates referenced by other `module.structs` / `module.enums`
    // declarations in `VclEnv` are lowered strictly after target + via definitions.
    {
        let mut decl_queue = Vec::new();
        collect_module_decl_preds(module, &mut decl_queue);
        let mut extra_decl_fns = BTreeSet::new();
        while let Some(fid) = decl_queue.pop() {
            if lowered_fn_ids.contains(&fid) || !extra_decl_fns.insert(fid) {
                continue;
            }
            if let Some(func) = module.function(fid) {
                collect_fn_deps_in_module(func, false, module, &mut decl_queue);
            }
        }
        for fid in extra_decl_fns {
            let func = module
                .function(fid)
                .expect("type-declaration predicate FnId must exist in SirModule");
            extra_user_defs.push(ctx.lower_single_fn(func)?);
            lowered_fn_ids.insert(fid);
        }
    }

    let mut obligations: Vec<ProofObligation> = Vec::new();
    let mut unsupported_obligations: Vec<UnsupportedObligation> = Vec::new();

    if let FnRole::Candidate(cid) | FnRole::SpecBody(cid) = target_fn.role
        && let Some(contract) = module.contract(cid)
    {
        let push_unsupported =
            |out: &mut Vec<UnsupportedObligation>, law_name: String, reason: String| {
                out.push(UnsupportedObligation {
                    contract_name: contract.name.clone(),
                    contract_version: contract.version.clone(),
                    law_name,
                    target_name: target_fn.name.clone(),
                    reason,
                });
            };

        let same_sig = target_fn.params.len() == contract.params.len()
            && target_fn
                .params
                .iter()
                .zip(&contract.params)
                .all(|(a, b)| a.ty == b.ty)
            && target_fn.ret_ty == contract.ret_ty;
        let direct_compatible = target_fn.via.is_none() && !fn_has_inout(target_fn) && same_sig;
        let via_compatible = target_fn.via.is_some() && via_dec_eval_def.is_some();

        // Helper closure to transactionally lower missing transitive helper functions into
        // `extra_user_defs` strictly after target + via definitions.
        let lower_missing_helpers = |ctx: &mut LowerBuilder<'_>,
                                     roots: Vec<FnId>,
                                     lowered_fn_ids: &mut BTreeSet<FnId>,
                                     extra_user_defs: &mut Vec<VclDef>|
         -> Result<(), LowerError> {
            let mut fn_queue = roots;
            let mut new_reachable = BTreeSet::new();
            while let Some(fid) = fn_queue.pop() {
                if lowered_fn_ids.contains(&fid) || !new_reachable.insert(fid) {
                    continue;
                }
                if let Some(func) = module.function(fid) {
                    collect_fn_deps_in_module(func, false, module, &mut fn_queue);
                }
            }
            for fid in new_reachable {
                let func = module
                    .function(fid)
                    .expect("obligation-reachable FnId must exist in SirModule");
                extra_user_defs.push(ctx.lower_single_fn(func)?);
                lowered_fn_ids.insert(fid);
            }
            Ok(())
        };

        // 1. `ContractEnsures` obligations (direct and `via`, deterministic and `@nondet`).
        for (idx, ens) in contract.ensures.iter().enumerate() {
            let ens_name = format!("ensures_{idx}");
            if !direct_compatible && !via_compatible {
                let reason = if fn_has_inout(target_fn) {
                    "candidates with `inout` parameters without `via` cannot be lowered for ContractEnsures obligations"
                        .to_string()
                } else {
                    "candidate signature differs from target contract signature".to_string()
                };
                push_unsupported(&mut unsupported_obligations, ens_name, reason);
                continue;
            }

            let lifted_checkpoint = ctx.lifted_defs.len();
            let extra_defs_checkpoint = extra_user_defs.len();
            let fn_ids_checkpoint = lowered_fn_ids.clone();
            let site_checkpoint = ctx.next_checked_site_id;

            let lower_result: Result<ProofObligation, LowerError> = (|| {
                let mut roots = Vec::new();
                collect_contract_sig_preds(contract, module, &mut roots);
                for r in &contract.requires {
                    collect_expr_deps_in_module(&r.expr, module, &mut roots);
                }
                collect_expr_deps_in_module(&ens.expr, module, &mut roots);
                lower_missing_helpers(&mut ctx, roots, &mut lowered_fn_ids, &mut extra_user_defs)?;
                ctx.next_checked_site_id = 0;
                ctx.lower_contract_ensures_obligation(
                    contract,
                    idx,
                    ens,
                    target_fn,
                    via_dec_eval_def,
                )
            })();

            match lower_result {
                Ok(ob) => obligations.push(ob),
                Err(err @ LowerError::IdSpaceExhausted { .. }) => return Err(err),
                Err(err) => {
                    ctx.lifted_defs.truncate(lifted_checkpoint);
                    extra_user_defs.truncate(extra_defs_checkpoint);
                    lowered_fn_ids = fn_ids_checkpoint;
                    ctx.next_checked_site_id = site_checkpoint;
                    ctx.contract_call_subst = None;
                    push_unsupported(
                        &mut unsupported_obligations,
                        ens_name,
                        format!("contract ensures could not be lowered to VCL obligation: {err}"),
                    );
                }
            }
        }

        // 2. `AdapterOk` obligation (for every `via` candidate).
        if let Some(dec_eval_def) = via_dec_eval_def {
            let lifted_checkpoint = ctx.lifted_defs.len();
            let extra_defs_checkpoint = extra_user_defs.len();
            let fn_ids_checkpoint = lowered_fn_ids.clone();
            let site_checkpoint = ctx.next_checked_site_id;

            let lower_result: Result<ProofObligation, LowerError> = (|| {
                let mut roots = Vec::new();
                collect_contract_sig_preds(contract, module, &mut roots);
                for r in &contract.requires {
                    collect_expr_deps_in_module(&r.expr, module, &mut roots);
                }
                lower_missing_helpers(&mut ctx, roots, &mut lowered_fn_ids, &mut extra_user_defs)?;
                ctx.next_checked_site_id = 0;
                ctx.lower_adapter_ok_obligation(contract, target_fn, dec_eval_def)
            })();

            match lower_result {
                Ok(ob) => obligations.push(ob),
                Err(err @ LowerError::IdSpaceExhausted { .. }) => return Err(err),
                Err(err) => {
                    ctx.lifted_defs.truncate(lifted_checkpoint);
                    extra_user_defs.truncate(extra_defs_checkpoint);
                    lowered_fn_ids = fn_ids_checkpoint;
                    ctx.next_checked_site_id = site_checkpoint;
                    ctx.contract_call_subst = None;
                    push_unsupported(
                        &mut unsupported_obligations,
                        "adapter_ok".to_string(),
                        format!("adapter_ok could not be lowered to VCL obligation: {err}"),
                    );
                }
            }
        }

        // 3. `CheckerSoundness` obligations (for `@verify(witness = ..., fallback = ...)` candidates).
        if let Some(policy) = &target_fn.verify_policy
            && policy.contract_id == cid
        {
            for (idx, ens) in contract.ensures.iter().enumerate() {
                let ens_name = format!("ensures_{idx}");
                let lifted_checkpoint = ctx.lifted_defs.len();
                let extra_defs_checkpoint = extra_user_defs.len();
                let fn_ids_checkpoint = lowered_fn_ids.clone();
                let site_checkpoint = ctx.next_checked_site_id;

                let lower_result: Result<ProofObligation, LowerError> = (|| {
                    let mut roots = vec![policy.witness_fn];
                    collect_contract_sig_preds(contract, module, &mut roots);
                    for r in &contract.requires {
                        collect_expr_deps_in_module(&r.expr, module, &mut roots);
                    }
                    collect_expr_deps_in_module(&ens.expr, module, &mut roots);
                    lower_missing_helpers(
                        &mut ctx,
                        roots,
                        &mut lowered_fn_ids,
                        &mut extra_user_defs,
                    )?;
                    ctx.next_checked_site_id = 0;
                    ctx.lower_checker_soundness_ensures_obligation(
                        contract,
                        idx,
                        ens,
                        target_fn,
                        policy.witness_fn,
                        policy.span,
                    )
                })();

                match lower_result {
                    Ok(ob) => obligations.push(ob),
                    Err(err @ LowerError::IdSpaceExhausted { .. }) => return Err(err),
                    Err(err) => {
                        ctx.lifted_defs.truncate(lifted_checkpoint);
                        extra_user_defs.truncate(extra_defs_checkpoint);
                        lowered_fn_ids = fn_ids_checkpoint;
                        ctx.next_checked_site_id = site_checkpoint;
                        ctx.contract_call_subst = None;
                        push_unsupported(
                            &mut unsupported_obligations,
                            format!("checker_soundness::{ens_name}"),
                            format!(
                                "checker soundness ensures could not be lowered to VCL obligation: {err}"
                            ),
                        );
                    }
                }
            }

            for law in module.laws.iter().filter(|l| l.target_contract == cid) {
                if law.target_version.is_some() && law.target_version != contract.version {
                    continue;
                }
                let NormalizedLawKind::Pointwise {
                    slot_bindings,
                    result_binder,
                    requires: law_reqs,
                    predicate,
                } = &law.kind
                else {
                    continue;
                };
                if slot_bindings.len() != contract.params.len()
                    || law.call_events.iter().any(|ev| ev.in_repeated_context)
                {
                    continue;
                }

                let lifted_checkpoint = ctx.lifted_defs.len();
                let extra_defs_checkpoint = extra_user_defs.len();
                let fn_ids_checkpoint = lowered_fn_ids.clone();
                let site_checkpoint = ctx.next_checked_site_id;

                let lower_result: Result<ProofObligation, LowerError> = (|| {
                    let mut roots = vec![policy.witness_fn];
                    collect_contract_sig_preds(contract, module, &mut roots);
                    for lp in &law.params {
                        collect_type_preds_in_module(&lp.ty, module, &mut roots);
                    }
                    for r in &contract.requires {
                        collect_expr_deps_in_module(&r.expr, module, &mut roots);
                    }
                    for r in law_reqs {
                        collect_expr_deps_in_module(&r.expr, module, &mut roots);
                    }
                    collect_expr_deps_in_module(predicate, module, &mut roots);
                    for slot in slot_bindings {
                        if let SlotPattern::ClosedConst(e) = slot {
                            collect_expr_deps_in_module(e, module, &mut roots);
                        }
                    }
                    lower_missing_helpers(
                        &mut ctx,
                        roots,
                        &mut lowered_fn_ids,
                        &mut extra_user_defs,
                    )?;
                    ctx.next_checked_site_id = 0;
                    ctx.lower_checker_soundness_pointwise_law_obligation(
                        contract,
                        law,
                        target_fn,
                        policy.witness_fn,
                        policy.span,
                        slot_bindings,
                        *result_binder,
                        law_reqs,
                        predicate,
                    )
                })();

                match lower_result {
                    Ok(ob) => obligations.push(ob),
                    Err(err @ LowerError::IdSpaceExhausted { .. }) => return Err(err),
                    Err(err) => {
                        ctx.lifted_defs.truncate(lifted_checkpoint);
                        extra_user_defs.truncate(extra_defs_checkpoint);
                        lowered_fn_ids = fn_ids_checkpoint;
                        ctx.next_checked_site_id = site_checkpoint;
                        ctx.contract_call_subst = None;
                        push_unsupported(
                            &mut unsupported_obligations,
                            format!("checker_soundness::{}", law.name),
                            format!(
                                "checker soundness pointwise law could not be lowered to VCL obligation: {err}"
                            ),
                        );
                    }
                }
            }
        }

        // 4. `ContractLaw` obligations (pointwise direct & `via`; deterministic cross-input direct & `via`).
        for law in module.laws.iter().filter(|l| l.target_contract == cid) {
            if !direct_compatible && !via_compatible {
                let reason = if fn_has_inout(target_fn) {
                    "candidates with `inout` parameters without `via` are not supported for universal VCL obligations"
                        .to_string()
                } else {
                    "candidate signature differs from target contract signature".to_string()
                };
                push_unsupported(&mut unsupported_obligations, law.name.clone(), reason);
                continue;
            }
            if law.target_version.is_some() && law.target_version != contract.version {
                push_unsupported(
                    &mut unsupported_obligations,
                    law.name.clone(),
                    format!(
                        "law target version {:?} does not match contract version {:?}",
                        law.target_version, contract.version
                    ),
                );
                continue;
            }

            enum LawLowerMode<'m> {
                Pointwise(&'m [SlotPattern]),
                CrossInput,
            }

            let mode = match &law.kind {
                NormalizedLawKind::Pointwise { slot_bindings, .. } => {
                    if slot_bindings.len() != contract.params.len()
                        || law.call_events.iter().any(|ev| ev.in_repeated_context)
                    {
                        push_unsupported(
                            &mut unsupported_obligations,
                            law.name.clone(),
                            "law call pattern does not match single-point contract slots"
                                .to_string(),
                        );
                        continue;
                    }
                    LawLowerMode::Pointwise(slot_bindings)
                }
                NormalizedLawKind::SingleCallUninverted => {
                    push_unsupported(
                        &mut unsupported_obligations,
                        law.name.clone(),
                        "non-bijective single-call law pattern is not supported for universal VCL obligations"
                            .to_string(),
                    );
                    continue;
                }
                NormalizedLawKind::CrossInput => {
                    if contract.determinism != Determinism::Deterministic {
                        push_unsupported(
                            &mut unsupported_obligations,
                            law.name.clone(),
                            "@nondet multi-call laws are not supported for universal VCL obligations"
                                .to_string(),
                        );
                        continue;
                    }
                    if law.call_events.is_empty()
                        || law.call_events.iter().any(|ev| ev.in_repeated_context)
                    {
                        push_unsupported(
                            &mut unsupported_obligations,
                            law.name.clone(),
                            "cross-input law with repeated-context contract calls is not supported for universal VCL obligations"
                                .to_string(),
                        );
                        continue;
                    }
                    LawLowerMode::CrossInput
                }
            };

            // Transactionally lower extra Law-only helper definitions + obligation goal.
            let lifted_checkpoint = ctx.lifted_defs.len();
            let extra_defs_checkpoint = extra_user_defs.len();
            let fn_ids_checkpoint = lowered_fn_ids.clone();
            let site_checkpoint = ctx.next_checked_site_id;

            let lower_result: Result<ProofObligation, LowerError> = (|| {
                let mut roots = Vec::new();
                collect_contract_sig_preds(contract, module, &mut roots);
                for lp in &law.params {
                    collect_type_preds_in_module(&lp.ty, module, &mut roots);
                }
                for r in &contract.requires {
                    collect_expr_deps_in_module(&r.expr, module, &mut roots);
                }
                for r in &law.requires {
                    collect_expr_deps_in_module(&r.expr, module, &mut roots);
                }
                collect_expr_deps_in_module(&law.raw_body, module, &mut roots);
                if let LawLowerMode::Pointwise(slot_bindings) = mode {
                    for slot in slot_bindings {
                        if let SlotPattern::ClosedConst(e) = slot {
                            collect_expr_deps_in_module(e, module, &mut roots);
                        }
                    }
                }
                lower_missing_helpers(&mut ctx, roots, &mut lowered_fn_ids, &mut extra_user_defs)?;
                ctx.next_checked_site_id = 0;

                match mode {
                    LawLowerMode::Pointwise(slot_bindings) => ctx.lower_pointwise_law_obligation(
                        contract,
                        law,
                        target_fn,
                        slot_bindings,
                        via_dec_eval_def,
                    ),
                    LawLowerMode::CrossInput => ctx.lower_cross_input_law_obligation(
                        contract,
                        law,
                        target_fn,
                        via_dec_eval_def,
                    ),
                }
            })();

            match lower_result {
                Ok(ob) => obligations.push(ob),
                Err(err @ LowerError::IdSpaceExhausted { .. }) => {
                    return Err(err);
                }
                Err(err) => {
                    ctx.lifted_defs.truncate(lifted_checkpoint);
                    extra_user_defs.truncate(extra_defs_checkpoint);
                    lowered_fn_ids = fn_ids_checkpoint;
                    ctx.next_checked_site_id = site_checkpoint;
                    ctx.contract_call_subst = None;
                    push_unsupported(
                        &mut unsupported_obligations,
                        law.name.clone(),
                        format!("law could not be lowered to VCL obligation: {err}"),
                    );
                }
            }
        }
    }

    let lifted_by_kind = collect_lifted_by_kind(&ctx.lifted_defs);
    let mut all_defs = ctx.lifted_defs;
    all_defs.extend(user_defs);
    all_defs.extend(extra_user_defs);
    all_defs.extend(via_defs);

    let vcl_env = VclEnv {
        source_policy_digest: target_fn
            .verify_policy
            .as_ref()
            .map(|_| target_fn.semantic_digest.clone()),
        structs,
        enums,
        defs: all_defs,
    };

    if let Ok(unproved_sites) = unproved_checked_sites_in_env(&vcl_env)
        && !unproved_sites.is_empty()
    {
        let def_versions: BTreeMap<DefId, Option<String>> = vcl_env
            .defs
            .iter()
            .map(|d| (d.id, d.version.clone()))
            .collect();
        let mut checked_obs = Vec::with_capacity(unproved_sites.len() + obligations.len());
        for (def_id, def_name, site_id, _pred_id, vc_prop) in unproved_sites {
            let target_version = def_versions.get(&def_id).cloned().flatten();
            checked_obs.push(ProofObligation {
                id: ObligationId {
                    property_kind: PropertyKind::CheckedConstruct,
                    target_name: def_name.clone(),
                    target_version,
                    contract_name: def_name,
                    contract_version: None,
                    law_name: format!("checked_{site_id}"),
                },
                target_def: def_id,
                goal: vc_prop,
            });
        }
        checked_obs.append(&mut obligations);
        obligations = checked_obs;
    }

    Ok(LoweredTargetWithObligations {
        lowered: LoweredEnv {
            env: vcl_env,
            target_def: DefId(target_fn_id.0),
            lifted_by_kind,
            via_adapter_ok_def,
            via_obs_def,
            via_dec_eval_def,
        },
        obligations,
        unsupported_obligations,
    })
}

/// Construct a closed VCL `EvalEq` goal for an `expect:` `DecisionCase` against `target_fn`
/// without ever injecting `decision.expect` into `lhs`. Returns `Err` for `expect_where:` decisions
/// (use [`lower_decision_goal_any`] to handle both `Exact` and `Where`).
pub fn lower_decision_goal(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
) -> Result<VclGoal, LowerError> {
    match lower_decision_goal_any(module, sm, target_fn, decision, env)? {
        LoweredDecisionGoal::EvalEq(goal) => Ok(goal),
        LoweredDecisionGoal::EvalPred(_) => Err(LowerError::UnsupportedImperativeControlFlow {
            reason: format!(
                "decision '{}' uses `expect_where`; use `lower_decision_goal_any` instead of `lower_decision_goal`",
                decision.name
            ),
            span: decision.span,
        }),
    }
}

/// Companion helper to [`lower_decision_goal`] that reads `via_dec_eval_def` directly from [`LoweredEnv`].
pub fn lower_decision_goal_for_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    lowered: &mut LoweredEnv,
) -> Result<VclGoal, LowerError> {
    match lower_decision_goal_any_for_env(module, sm, target_fn, decision, lowered)? {
        LoweredDecisionGoal::EvalEq(goal) => Ok(goal),
        LoweredDecisionGoal::EvalPred(_) => Err(LowerError::UnsupportedImperativeControlFlow {
            reason: format!(
                "decision '{}' uses `expect_where`; use `lower_decision_goal_any_for_env` instead of `lower_decision_goal_for_env`",
                decision.name
            ),
            span: decision.span,
        }),
    }
}

/// Construct a closed VCL decision goal (`EvalEq` for `expect:` or `EvalPred` for `expect_where:`)
/// against `target_fn` without ever injecting the expected expression/predicate into `lhs`.
pub fn lower_decision_goal_any(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
) -> Result<LoweredDecisionGoal, LowerError> {
    let via_dec_eval_def = if target_fn.via.is_some() {
        let dec_eval_name = format!("{}$dec_eval", target_fn.name);
        let id = env
            .defs
            .iter()
            .find(|d| d.name == dec_eval_name)
            .map(|d| d.id)
            .ok_or_else(|| LowerError::UnsupportedImperativeControlFlow {
                reason: format!(
                    "missing lowered `via` evaluation wrapper '{dec_eval_name}' in VCL environment"
                ),
                span: target_fn.span,
            })?;
        Some(id)
    } else {
        None
    };

    lower_decision_goal_any_inner(
        module,
        sm,
        target_fn,
        decision,
        env,
        via_dec_eval_def,
        IdLimits::default(),
    )
}

/// Companion helper to [`lower_decision_goal_any`] that reads `via_dec_eval_def` directly from [`LoweredEnv`].
pub fn lower_decision_goal_any_for_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    lowered: &mut LoweredEnv,
) -> Result<LoweredDecisionGoal, LowerError> {
    if target_fn.via.is_some() && lowered.via_dec_eval_def.is_none() {
        return Err(LowerError::UnsupportedImperativeControlFlow {
            reason: format!(
                "missing `via_dec_eval_def` for `via` candidate '{}'",
                target_fn.name
            ),
            span: target_fn.span,
        });
    }
    lower_decision_goal_any_inner(
        module,
        sm,
        target_fn,
        decision,
        &mut lowered.env,
        lowered.via_dec_eval_def,
        IdLimits::default(),
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn lower_decision_goal_inner(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
    via_dec_eval_def: Option<DefId>,
    limits: IdLimits,
) -> Result<VclGoal, LowerError> {
    match lower_decision_goal_any_inner(
        module,
        sm,
        target_fn,
        decision,
        env,
        via_dec_eval_def,
        limits,
    )? {
        LoweredDecisionGoal::EvalEq(goal) => Ok(goal),
        LoweredDecisionGoal::EvalPred(_) => Err(LowerError::UnsupportedImperativeControlFlow {
            reason: format!(
                "decision '{}' uses `expect_where`; use `lower_decision_goal_any` instead of `lower_decision_goal`",
                decision.name
            ),
            span: decision.span,
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_decision_goal_any_inner(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
    via_dec_eval_def: Option<DefId>,
    limits: IdLimits,
) -> Result<LoweredDecisionGoal, LowerError> {
    // Reserve EVERY `FnId` in `module.functions` as well as every `DefId` already in `env.defs`,
    // so DEC-lifted closures can never collide with module functions referenced by `input`/`expect`.
    let mut used_defs: BTreeSet<u32> = env.defs.iter().map(|d| d.id.0).collect();
    used_defs.extend(module.functions.iter().map(|f| f.id.0));
    let max_def = used_defs.iter().copied().max().unwrap_or(1000);

    let mut used_vars = collect_all_vcl_vars(&env.defs);
    used_vars.extend(
        module
            .functions
            .iter()
            .flat_map(|f| f.params.iter().map(|p| p.id.0)),
    );
    let max_var = used_vars.iter().copied().max().unwrap_or(0);
    let used_locals = collect_all_module_local_ids(module);
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault: LowerFault::None,
        contract_call_subst: None,
        def_alloc: IdAllocator::new(
            "DefId",
            used_defs,
            max_def.checked_add(100).unwrap_or(1000),
            limits.max_def_id,
        ),
        var_alloc: IdAllocator::new(
            "VarId",
            used_vars,
            max_var.max(500_000).checked_add(1).unwrap_or(500_001),
            limits.max_var_id,
        ),
        synth_local_alloc: IdAllocator::new(
            "LocalId",
            used_locals,
            0x8000_0000,
            limits.max_local_id,
        ),
        // Use a dedicated prefix for decision-only lifted closures so neither `lower_decision_goal*`
        // nor `lower_decision_goal_any*` can leave `LoweredEnv.lifted_by_kind` out of sync or
        // shift target/law `@lifted(kind, index)` proof indices.
        lifted_prefix: "dec_lifted",
        lifted_defs: Vec::new(),
        next_checked_site_id: 0,
    };

    // Recursively collect and lower any helper functions (and their `requires`/body callees & type predicates)
    // referenced by `decision.inputs` or `decision.expect` that are not yet present in `env.defs`.
    let existing_def_ids: BTreeSet<DefId> = env.defs.iter().map(|d| d.id).collect();
    let mut queue = Vec::new();
    collect_type_preds_in_module(&target_fn.ret_ty, module, &mut queue);
    if let Some(c) = module.contract(decision.target_contract) {
        collect_contract_sig_preds(c, module, &mut queue);
    }
    for inp in &decision.inputs {
        collect_expr_deps_in_module(inp, module, &mut queue);
    }
    match &decision.expect {
        DecisionExpect::Exact(exp_expr) => {
            collect_expr_deps_in_module(exp_expr, module, &mut queue);
        }
        DecisionExpect::Where { predicate, .. } => {
            collect_expr_deps_in_module(predicate, module, &mut queue);
        }
    }

    let mut missing_fns = BTreeSet::new();
    while let Some(fid) = queue.pop() {
        if existing_def_ids.contains(&DefId(fid.0)) || !missing_fns.insert(fid) {
            continue;
        }
        let func =
            module
                .function(fid)
                .ok_or_else(|| LowerError::UnsupportedImperativeControlFlow {
                    reason: format!(
                        "decision '{}' references unknown function FnId({})",
                        decision.name, fid.0
                    ),
                    span: decision.span,
                })?;
        collect_fn_deps_in_module(func, false, module, &mut queue);
    }

    let mut extra_defs = Vec::with_capacity(missing_fns.len());
    for fid in missing_fns {
        let func = module
            .function(fid)
            .expect("collected decision helper FnId must exist in SirModule");
        extra_defs.push(ctx.lower_single_fn(func)?);
    }

    ctx.next_checked_site_id = 0;

    let empty_map = BTreeMap::new();
    let empty_muts = BTreeSet::new();
    let mut args = Vec::with_capacity(decision.inputs.len());
    for inp in &decision.inputs {
        let mut m = empty_map.clone();
        let (lets, term) = ctx.lower_expr_effects(inp, &mut m, &empty_muts, None)?;
        args.push(wrap_lets(lets, term));
    }

    match &decision.expect {
        DecisionExpect::Exact(exp_expr) => {
            let mut m = empty_map.clone();
            let (exp_lets, exp_term) =
                ctx.lower_expr_effects(exp_expr, &mut m, &empty_muts, None)?;
            let expect_vcl = wrap_lets(exp_lets, exp_term);
            env.defs.extend(ctx.lifted_defs);
            env.defs.extend(extra_defs);

            if let Some(dec_eval_def) = via_dec_eval_def {
                let lhs = VclTerm::Call {
                    callee: dec_eval_def,
                    args,
                    origin: span_to_origin(sm, decision.span),
                };
                let rhs = VclTerm::TupleLit {
                    items: vec![VclTerm::bool_lit(true), expect_vcl],
                    origin: span_to_origin(sm, exp_expr.span),
                };
                Ok(LoweredDecisionGoal::EvalEq(VclGoal {
                    goal_id: format!("{}::{}", target_fn.name, decision.name),
                    target_def: dec_eval_def,
                    expected_target_version: target_fn.version.clone(),
                    expected_target_digest: None,
                    lhs,
                    rhs,
                }))
            } else {
                let lhs = VclTerm::Call {
                    callee: DefId(target_fn.id.0),
                    args,
                    origin: span_to_origin(sm, decision.span),
                };
                Ok(LoweredDecisionGoal::EvalEq(VclGoal {
                    goal_id: format!("{}::{}", target_fn.name, decision.name),
                    target_def: DefId(target_fn.id.0),
                    expected_target_version: target_fn.version.clone(),
                    expected_target_digest: None,
                    lhs,
                    rhs: expect_vcl,
                }))
            }
        }
        DecisionExpect::Where {
            binder_id,
            predicate,
            span,
            ..
        } => {
            let pred_origin = span_to_origin(sm, *span);
            if let Some(dec_eval_def) = via_dec_eval_def {
                let c_ret_vcl_ty = module
                    .contract(decision.target_contract)
                    .map(|c| lower_val_type(&c.ret_ty))
                    .or_else(|| {
                        env.defs.iter().find_map(|d| {
                            if d.id == dec_eval_def
                                && let VclType::Tuple(items) = &d.ret_ty
                                && items.len() == 2
                            {
                                Some(items[1].clone())
                            } else {
                                None
                            }
                        })
                    })
                    .unwrap_or_else(|| lower_val_type(&target_fn.ret_ty));
                let result_var = ctx.alloc_var(*span)?;
                let obs_var = ctx.alloc_var(*span)?;
                let mut m = empty_map.clone();
                m.insert(*binder_id, (obs_var, c_ret_vcl_ty.clone()));
                let (pred_lets, pred_term) =
                    ctx.lower_expr_effects(predicate, &mut m, &empty_muts, None)?;
                let pred_vcl = wrap_lets(pred_lets, pred_term);
                let adapter_ok_proj = VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::Var {
                        id: result_var,
                        origin: pred_origin.clone(),
                    }),
                    index: 0,
                    origin: pred_origin.clone(),
                };
                let obs_proj = VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::Var {
                        id: result_var,
                        origin: pred_origin.clone(),
                    }),
                    index: 1,
                    origin: pred_origin.clone(),
                };
                let wrapped_pred = VclTerm::Let {
                    var: obs_var,
                    ty: c_ret_vcl_ty,
                    val: Box::new(obs_proj),
                    body: Box::new(VclTerm::and_short_circuit(
                        adapter_ok_proj,
                        pred_vcl,
                        pred_origin.clone(),
                    )),
                    origin: pred_origin,
                };
                env.defs.extend(ctx.lifted_defs);
                env.defs.extend(extra_defs);
                let lhs = VclTerm::Call {
                    callee: dec_eval_def,
                    args,
                    origin: span_to_origin(sm, decision.span),
                };
                Ok(LoweredDecisionGoal::EvalPred(VclPredGoal {
                    goal_id: format!("{}::{}", target_fn.name, decision.name),
                    target_def: dec_eval_def,
                    expected_target_version: target_fn.version.clone(),
                    expected_target_digest: None,
                    lhs,
                    result_var,
                    predicate: wrapped_pred,
                }))
            } else {
                let ret_vcl_ty = lower_val_type(&target_fn.ret_ty);
                let result_var = ctx.alloc_var(*span)?;
                let mut m = empty_map.clone();
                m.insert(*binder_id, (result_var, ret_vcl_ty));
                let (pred_lets, pred_term) =
                    ctx.lower_expr_effects(predicate, &mut m, &empty_muts, None)?;
                let pred_vcl = wrap_lets(pred_lets, pred_term);
                env.defs.extend(ctx.lifted_defs);
                env.defs.extend(extra_defs);
                let lhs = VclTerm::Call {
                    callee: DefId(target_fn.id.0),
                    args,
                    origin: span_to_origin(sm, decision.span),
                };
                Ok(LoweredDecisionGoal::EvalPred(VclPredGoal {
                    goal_id: format!("{}::{}", target_fn.name, decision.name),
                    target_def: DefId(target_fn.id.0),
                    expected_target_version: target_fn.version.clone(),
                    expected_target_digest: None,
                    lhs,
                    result_var,
                    predicate: pred_vcl,
                }))
            }
        }
    }
}

pub fn make_closed_value_goal(
    goal_id: impl Into<String>,
    target_fn: &SirFunction,
    inputs: &[VclValue],
    expected: VclValue,
) -> VclGoal {
    let args = inputs
        .iter()
        .cloned()
        .map(|v| VclTerm::Lit {
            value: v,
            origin: None,
        })
        .collect();
    VclGoal {
        goal_id: goal_id.into(),
        target_def: DefId(target_fn.id.0),
        expected_target_version: target_fn.version.clone(),
        expected_target_digest: None,
        lhs: VclTerm::Call {
            callee: DefId(target_fn.id.0),
            args,
            origin: None,
        },
        rhs: VclTerm::Lit {
            value: expected,
            origin: None,
        },
    }
}

/// Construct a closed point-level dual-evaluation goal targeting `f$dec_eval` (`via` candidate).
pub fn make_closed_via_goal(
    goal_id: String,
    target_def: DefId,
    target_version: Option<String>,
    contract_args: &[VclValue],
    expected_adapter_ok: bool,
    expected_obs: VclValue,
) -> VclGoal {
    let args = contract_args
        .iter()
        .cloned()
        .map(|v| VclTerm::Lit {
            value: v,
            origin: None,
        })
        .collect();
    VclGoal {
        goal_id,
        target_def,
        expected_target_version: target_version,
        expected_target_digest: None,
        lhs: VclTerm::Call {
            callee: target_def,
            args,
            origin: None,
        },
        rhs: VclTerm::TupleLit {
            items: vec![
                VclTerm::Lit {
                    value: VclValue::Bool(expected_adapter_ok),
                    origin: None,
                },
                VclTerm::Lit {
                    value: expected_obs,
                    origin: None,
                },
            ],
            origin: None,
        },
    }
}

#[derive(Clone)]
struct PendingLet {
    var: VarId,
    ty: VclType,
    val: VclTerm,
    origin: Option<SourceOrigin>,
}

fn wrap_lets(lets: Vec<PendingLet>, mut body: VclTerm) -> VclTerm {
    for b in lets.into_iter().rev() {
        body = VclTerm::Let {
            var: b.var,
            ty: b.ty,
            val: Box::new(b.val),
            body: Box::new(body),
            origin: b.origin,
        };
    }
    body
}

#[derive(Clone)]
struct FnReturnCtx {
    /// The lowered VCL return type of the enclosing function:
    /// `R` for non-`inout` functions, or `(R, S_1, ..., S_k)` for `inout` functions.
    vcl_ret_ty: VclType,
    /// `LocalId`s of `inout` parameters packed into the return tuple (empty if non-`inout`).
    /// Under `LowerFault::DropInOutFinalBinding`, holds synthetic entry-parameter `LocalId`s.
    inout_pack_locals: Vec<LocalId>,
}

#[derive(Clone, Copy)]
enum BlockMode<'a> {
    FnTail,
    Value,
    ValueExport(&'a [LocalId]),
}

struct LoweredViaDefs {
    adapter_ok: VclDef,
    obs: VclDef,
    dec_eval: VclDef,
}

#[derive(Clone, Copy, Debug)]
struct IdLimits {
    max_def_id: u32,
    max_var_id: u32,
    max_local_id: u32,
}

impl Default for IdLimits {
    fn default() -> Self {
        Self {
            max_def_id: u32::MAX,
            max_var_id: u32::MAX,
            max_local_id: u32::MAX,
        }
    }
}

#[derive(Clone, Debug)]
struct IdAllocator {
    kind: &'static str,
    used: BTreeSet<u32>,
    cursor: u32,
    max_id: u32,
}

impl IdAllocator {
    fn new(kind: &'static str, used: BTreeSet<u32>, start: u32, max_id: u32) -> Self {
        let cursor = if start <= max_id {
            start
        } else {
            // `max_id < u32::MAX` here, so `max_id + 1` cannot overflow.
            start % (max_id + 1)
        };
        Self {
            kind,
            used,
            cursor,
            max_id,
        }
    }

    fn alloc(&mut self, span: Span) -> Result<u32, LowerError> {
        let capacity = u64::from(self.max_id) + 1;
        let used_in_range = if self.max_id == u32::MAX {
            self.used.len() as u64
        } else {
            self.used.range(..=self.max_id).count() as u64
        };
        if used_in_range >= capacity {
            return Err(LowerError::IdSpaceExhausted {
                kind: self.kind,
                span,
            });
        }
        let start = self.cursor;
        let mut cand = start;
        loop {
            if self.used.insert(cand) {
                self.cursor = if cand == self.max_id { 0 } else { cand + 1 };
                return Ok(cand);
            }
            cand = if cand == self.max_id { 0 } else { cand + 1 };
            if cand == start {
                return Err(LowerError::IdSpaceExhausted {
                    kind: self.kind,
                    span,
                });
            }
        }
    }
}

#[derive(Clone)]
enum StepTarget<'a> {
    /// Continuation directly returns `ret_ctx.vcl_ret_ty` (`FnTail` position).
    FnTail,
    /// Continuation returns `Step<ret_ctx.vcl_ret_ty, state_ty>` (nested Step context).
    Step(&'a VclType),
}

enum EvalListFrame {
    Lets(Vec<PendingLet>),
    StepMatch {
        step_term: VclTerm,
        ret_vid: VarId,
        payload_vid: VarId,
        unpack_lets: Vec<PendingLet>,
        origin: Option<SourceOrigin>,
    },
}

#[derive(Clone, Copy)]
enum ContractCallSubst {
    Direct(DefId),
    ViaDecEval(DefId),
}

struct LowerBuilder<'a> {
    module: &'a SirModule,
    sm: &'a SourceMap,
    fault: LowerFault,
    contract_call_subst: Option<(vouch_sir::SirContractId, ContractCallSubst)>,
    def_alloc: IdAllocator,
    var_alloc: IdAllocator,
    synth_local_alloc: IdAllocator,
    lifted_prefix: &'static str,
    lifted_defs: Vec<VclDef>,
    next_checked_site_id: u32,
}

impl<'a> LowerBuilder<'a> {
    fn alloc_def(&mut self, span: Span) -> Result<DefId, LowerError> {
        self.def_alloc.alloc(span).map(DefId)
    }

    fn alloc_var(&mut self, span: Span) -> Result<VarId, LowerError> {
        self.var_alloc.alloc(span).map(VarId)
    }

    fn alloc_synth_local(&mut self, span: Span) -> Result<LocalId, LowerError> {
        self.synth_local_alloc.alloc(span).map(LocalId)
    }

    fn alloc_checked_site_id(&mut self, span: Span) -> Result<u32, LowerError> {
        let id = self.next_checked_site_id;
        self.next_checked_site_id = id.checked_add(1).ok_or(LowerError::IdSpaceExhausted {
            kind: "CheckedSiteId",
            span,
        })?;
        Ok(id)
    }

    /// Discard a non-Unit expression result while preserving strict evaluation of `term`.
    fn discard_to_unit_if_needed(
        &mut self,
        expr: &SirExpr,
        term: VclTerm,
        span: Span,
    ) -> Result<VclTerm, LowerError> {
        if let Some(ty) = &expr.ty {
            let vty = lower_val_type(ty);
            if vty != VclType::Unit {
                let dummy = self.alloc_var(span)?;
                let origin = span_to_origin(self.sm, span);
                return Ok(VclTerm::Let {
                    var: dummy,
                    ty: vty,
                    val: Box::new(term),
                    body: Box::new(VclTerm::Lit {
                        value: VclValue::Unit,
                        origin: origin.clone(),
                    }),
                    origin,
                });
            }
        }
        Ok(term)
    }

    /// Lower a `match` (or `via`) arm guard, failing closed if the guard may early-return or
    /// mutate any outer mutable local / `inout` parameter (which VCL `match` guards cannot thread
    /// into arm bodies or subsequent fallthrough arms).
    fn lower_match_guard(
        &mut self,
        guard: &SirExpr,
        arm_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<VclTerm, LowerError> {
        if expr_may_return(guard) {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason: "early `return` inside `match` guard is not supported in VCL lowering"
                    .to_string(),
                span: guard.span,
            });
        }
        let mut guard_writes = BTreeSet::new();
        collect_assigned_locals_expr(guard, mut_locals, &mut guard_writes);
        if !guard_writes.is_empty() {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason:
                    "mutating outer state inside a `match` guard is not supported in VCL lowering"
                        .to_string(),
                span: guard.span,
            });
        }
        let mut g_map = arm_map.clone();
        let (g_lets, g_term) = self.lower_expr_effects(guard, &mut g_map, mut_locals, ret_ctx)?;
        Ok(wrap_lets(g_lets, g_term))
    }

    fn lower_single_fn(&mut self, func: &SirFunction) -> Result<VclDef, LowerError> {
        if func.flavor == FnFlavor::Plain {
            return Err(LowerError::PlainFunctionNotAdmissible {
                fn_name: func.name.clone(),
                span: func.span,
            });
        }

        let mut var_map = BTreeMap::new();
        let mut params = Vec::with_capacity(func.params.len());
        let mut mut_locals = BTreeSet::new();
        let mut inout_pack_locals = Vec::new();

        for p in &func.params {
            let vid = VarId(p.id.0);
            let vty = lower_val_type(&p.ty);
            var_map.insert(p.id, (vid, vty.clone()));
            params.push((vid, p.name.clone(), vty.clone()));
            if p.mode == ParamMode::InOut {
                mut_locals.insert(p.id);
                if self.fault == LowerFault::DropInOutFinalBinding {
                    let entry_lid = self.alloc_synth_local(p.span)?;
                    var_map.insert(entry_lid, (vid, vty));
                    inout_pack_locals.push(entry_lid);
                } else {
                    inout_pack_locals.push(p.id);
                }
            }
        }

        let fn_ret_ty = lowered_fn_ret_type(func);
        let ret_ctx = FnReturnCtx {
            vcl_ret_ty: fn_ret_ty.clone(),
            inout_pack_locals,
        };

        let prev_site_id = std::mem::replace(&mut self.next_checked_site_id, 0);
        let res = (|| {
            let requires = self.lower_requires_clauses(&func.requires, &var_map)?;
            let body = self.lower_expr_fn_tail(&func.body, &var_map, &mut_locals, &ret_ctx)?;

            Ok(VclDef {
                id: DefId(func.id.0),
                name: func.name.clone(),
                version: func.version.clone(),
                params,
                ret_ty: fn_ret_ty,
                requires,
                body,
                origin: span_to_origin(self.sm, func.span),
            })
        })();
        self.next_checked_site_id = prev_site_id;
        res
    }

    fn lower_requires_clauses(
        &mut self,
        clauses: &[vouch_sir::SirClause],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    ) -> Result<Option<VclTerm>, LowerError> {
        if clauses.is_empty() {
            return Ok(None);
        }
        let empty_muts = BTreeSet::new();
        let mut iter = clauses.iter();
        let first = iter.next().unwrap();
        let mut m = var_map.clone();
        let (lets, first_term) = self.lower_expr_effects(&first.expr, &mut m, &empty_muts, None)?;
        let mut acc = wrap_lets(lets, first_term);
        for clause in iter {
            let mut cm = var_map.clone();
            let (clets, rhs) = self.lower_expr_effects(&clause.expr, &mut cm, &empty_muts, None)?;
            acc = VclTerm::and_short_circuit(
                acc,
                wrap_lets(clets, rhs),
                span_to_origin(self.sm, clause.span),
            );
        }
        Ok(Some(acc))
    }

    fn build_substituted_contract_call(
        subst: ContractCallSubst,
        args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    ) -> VclTerm {
        match subst {
            ContractCallSubst::Direct(callee) => VclTerm::Call {
                callee,
                args,
                origin,
            },
            ContractCallSubst::ViaDecEval(dec_eval_def) => VclTerm::TupleProj {
                tuple: Box::new(VclTerm::Call {
                    callee: dec_eval_def,
                    args,
                    origin: origin.clone(),
                }),
                index: 1,
                origin,
            },
        }
    }

    fn lower_contract_ensures_obligation(
        &mut self,
        contract: &SirContract,
        idx: usize,
        ens: &SirEnsures,
        target_fn: &SirFunction,
        via_dec_eval_def: Option<DefId>,
    ) -> Result<ProofObligation, LowerError> {
        let mut c_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut c_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(contract.params.len());
        let mut c_arg_terms: Vec<VclTerm> = Vec::with_capacity(contract.params.len());
        for p in &contract.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            c_var_map.insert(p.id, (vid, vty.clone()));
            c_param_vids.push((vid, vty));
            c_arg_terms.push(VclTerm::Var {
                id: vid,
                origin: span_to_origin(self.sm, p.span),
            });
        }

        let empty_muts = BTreeSet::new();
        let mut antecedents: Vec<VclProp> = Vec::with_capacity(contract.requires.len());
        for c_req in &contract.requires {
            let mut cmap = c_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            antecedents.push(bool_term_to_prop(wrap_lets(lets, term)));
        }

        let ens_origin = span_to_origin(self.sm, ens.span);
        let ret_ty = lower_val_type(&contract.ret_ty);
        let res_vid = self.alloc_var(ens.span)?;
        let mut ens_map = c_var_map;
        ens_map.insert(ens.binder_id, (res_vid, ret_ty.clone()));
        let (ens_lets, ens_term_raw) =
            self.lower_expr_effects(&ens.expr, &mut ens_map, &empty_muts, None)?;
        let ens_term = wrap_lets(ens_lets, ens_term_raw);

        let body_prop = if let Some(dec_eval_def) = via_dec_eval_def {
            let dec_call = VclTerm::Call {
                callee: dec_eval_def,
                args: c_arg_terms,
                origin: ens_origin.clone(),
            };
            let adapter_ok_term = VclTerm::TupleProj {
                tuple: Box::new(dec_call.clone()),
                index: 0,
                origin: ens_origin.clone(),
            };
            let obs_term = VclTerm::TupleProj {
                tuple: Box::new(dec_call),
                index: 1,
                origin: ens_origin.clone(),
            };
            let bound_ens =
                bind_or_subst_single_use(res_vid, ret_ty, obs_term, ens_term, ens_origin);
            VclProp::And(
                Box::new(bool_term_to_prop(adapter_ok_term)),
                Box::new(bool_term_to_prop(bound_ens)),
            )
        } else {
            let call_term = VclTerm::Call {
                callee: DefId(target_fn.id.0),
                args: c_arg_terms,
                origin: ens_origin.clone(),
            };
            let bound_ens =
                bind_or_subst_single_use(res_vid, ret_ty, call_term, ens_term, ens_origin);
            bool_term_to_prop(bound_ens)
        };

        let mut goal = body_prop;
        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        for (vid, vty) in c_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::ContractEnsures,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: format!("ensures_{idx}"),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_adapter_ok_obligation(
        &mut self,
        contract: &SirContract,
        target_fn: &SirFunction,
        dec_eval_def: DefId,
    ) -> Result<ProofObligation, LowerError> {
        let mut c_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut c_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(contract.params.len());
        let mut c_arg_terms: Vec<VclTerm> = Vec::with_capacity(contract.params.len());
        for p in &contract.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            c_var_map.insert(p.id, (vid, vty.clone()));
            c_param_vids.push((vid, vty));
            c_arg_terms.push(VclTerm::Var {
                id: vid,
                origin: span_to_origin(self.sm, p.span),
            });
        }

        let empty_muts = BTreeSet::new();
        let mut antecedents: Vec<VclProp> = Vec::with_capacity(contract.requires.len());
        for c_req in &contract.requires {
            let mut cmap = c_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            antecedents.push(bool_term_to_prop(wrap_lets(lets, term)));
        }

        let via_span = target_fn
            .via
            .as_ref()
            .map(|v| v.span)
            .unwrap_or(target_fn.span);
        let via_origin = span_to_origin(self.sm, via_span);
        let adapter_ok_term = VclTerm::TupleProj {
            tuple: Box::new(VclTerm::Call {
                callee: dec_eval_def,
                args: c_arg_terms,
                origin: via_origin.clone(),
            }),
            index: 0,
            origin: via_origin,
        };

        let mut goal = bool_term_to_prop(adapter_ok_term);
        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        for (vid, vty) in c_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::AdapterOk,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: String::new(),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_checker_soundness_ensures_obligation(
        &mut self,
        contract: &SirContract,
        idx: usize,
        ens: &SirEnsures,
        target_fn: &SirFunction,
        witness_fn: FnId,
        policy_span: Span,
    ) -> Result<ProofObligation, LowerError> {
        let mut c_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut c_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(contract.params.len());
        let mut witness_args: Vec<VclTerm> = Vec::with_capacity(contract.params.len() + 1);
        for p in &contract.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            c_var_map.insert(p.id, (vid, vty.clone()));
            c_param_vids.push((vid, vty));
            witness_args.push(VclTerm::Var {
                id: vid,
                origin: span_to_origin(self.sm, p.span),
            });
        }

        let ret_ty = lower_val_type(&contract.ret_ty);
        let y_vid = self.alloc_var(ens.span)?;
        witness_args.push(VclTerm::Var {
            id: y_vid,
            origin: span_to_origin(self.sm, ens.span),
        });

        let empty_muts = BTreeSet::new();
        let mut antecedents: Vec<VclProp> = Vec::with_capacity(contract.requires.len() + 1);
        for c_req in &contract.requires {
            let mut cmap = c_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            antecedents.push(bool_term_to_prop(wrap_lets(lets, term)));
        }

        let witness_call = VclTerm::Call {
            callee: DefId(witness_fn.0),
            args: witness_args,
            origin: span_to_origin(self.sm, policy_span),
        };
        antecedents.push(bool_term_to_prop(witness_call));

        let mut ens_map = c_var_map;
        ens_map.insert(ens.binder_id, (y_vid, ret_ty.clone()));
        let (ens_lets, ens_term) =
            self.lower_expr_effects(&ens.expr, &mut ens_map, &empty_muts, None)?;
        let mut goal = bool_term_to_prop(wrap_lets(ens_lets, ens_term));

        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        goal = VclProp::Forall {
            var: y_vid,
            ty: ret_ty,
            body: Box::new(goal),
        };
        for (vid, vty) in c_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::CheckerSoundness,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: format!("ensures_{idx}"),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_checker_soundness_pointwise_law_obligation(
        &mut self,
        contract: &SirContract,
        law: &SirLaw,
        target_fn: &SirFunction,
        witness_fn: FnId,
        policy_span: Span,
        slot_bindings: &[SlotPattern],
        result_binder: LocalId,
        law_reqs: &[vouch_sir::SirClause],
        predicate: &SirExpr,
    ) -> Result<ProofObligation, LowerError> {
        let mut law_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut law_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(law.params.len());
        for p in &law.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            law_var_map.insert(p.id, (vid, vty.clone()));
            law_param_vids.push((vid, vty));
        }

        let ret_ty = lower_val_type(&contract.ret_ty);
        let y_vid = self.alloc_var(law.span)?;
        law_var_map.insert(result_binder, (y_vid, ret_ty.clone()));

        let empty_muts = BTreeSet::new();
        let mut contract_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut const_slot_lets: BTreeMap<LocalId, Vec<PendingLet>> = BTreeMap::new();
        let mut witness_args: Vec<VclTerm> = Vec::with_capacity(contract.params.len() + 1);
        let mut witness_prefix_lets: Vec<PendingLet> = Vec::new();

        for (c_param, slot) in contract.params.iter().zip(slot_bindings) {
            match slot {
                SlotPattern::BindParam(lp_id) => {
                    let bound = law_var_map.get(lp_id).cloned().ok_or_else(|| {
                        LowerError::UnsupportedImperativeControlFlow {
                            reason: format!(
                                "law '{}' slot binding LocalId({}) not found in law parameters",
                                law.name, lp_id.0
                            ),
                            span: law.span,
                        }
                    })?;
                    witness_args.push(VclTerm::Var {
                        id: bound.0,
                        origin: span_to_origin(self.sm, law.span),
                    });
                    contract_var_map.insert(c_param.id, bound);
                }
                SlotPattern::ClosedConst(const_expr) => {
                    let mut empty_map = BTreeMap::new();
                    let (mut lets, cterm) =
                        self.lower_expr_effects(const_expr, &mut empty_map, &empty_muts, None)?;
                    witness_prefix_lets.extend(lets.iter().cloned());
                    witness_args.push(cterm.clone());

                    let c_vid = self.alloc_var(const_expr.span)?;
                    let c_ty = lower_val_type(&c_param.ty);
                    lets.push(PendingLet {
                        var: c_vid,
                        ty: c_ty.clone(),
                        val: cterm,
                        origin: span_to_origin(self.sm, const_expr.span),
                    });
                    contract_var_map.insert(c_param.id, (c_vid, c_ty));
                    const_slot_lets.insert(c_param.id, lets);
                }
            }
        }
        witness_args.push(VclTerm::Var {
            id: y_vid,
            origin: span_to_origin(self.sm, law.span),
        });

        let mut antecedents: Vec<VclProp> = Vec::new();
        for c_req in &contract.requires {
            let mut free = BTreeSet::new();
            collect_free_in_expr(&c_req.expr, &BTreeSet::new(), &[], &mut free);
            let mut prefix_lets = Vec::new();
            for c_param in &contract.params {
                if free.contains(&c_param.id)
                    && let Some(clets) = const_slot_lets.get(&c_param.id)
                {
                    prefix_lets.extend(clets.iter().cloned());
                }
            }
            let mut cmap = contract_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            prefix_lets.extend(lets);
            antecedents.push(bool_term_to_prop(wrap_lets(prefix_lets, term)));
        }

        for l_req in law_reqs {
            let mut lmap = law_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&l_req.expr, &mut lmap, &empty_muts, None)?;
            antecedents.push(bool_term_to_prop(wrap_lets(lets, term)));
        }

        let witness_term = wrap_lets(
            witness_prefix_lets,
            VclTerm::Call {
                callee: DefId(witness_fn.0),
                args: witness_args,
                origin: span_to_origin(self.sm, policy_span),
            },
        );
        antecedents.push(bool_term_to_prop(witness_term));

        let mut pmap = law_var_map;
        let (plets, pterm) = self.lower_expr_effects(predicate, &mut pmap, &empty_muts, None)?;
        let mut goal = bool_term_to_prop(wrap_lets(plets, pterm));

        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        goal = VclProp::Forall {
            var: y_vid,
            ty: ret_ty,
            body: Box::new(goal),
        };
        for (vid, vty) in law_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::CheckerSoundness,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                // `ensures_N` is generated for postconditions. A source identifier
                // cannot contain ::, so this escape is injective and keeps existing
                // non-conflicting VPF paths and display IDs stable.
                law_name: if law.name.strip_prefix("ensures_").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
                }) {
                    format!("law::{}", law.name)
                } else {
                    law.name.clone()
                },
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_pointwise_law_obligation(
        &mut self,
        contract: &SirContract,
        law: &SirLaw,
        target_fn: &SirFunction,
        slot_bindings: &[SlotPattern],
        via_dec_eval_def: Option<DefId>,
    ) -> Result<ProofObligation, LowerError> {
        let mut law_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut law_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(law.params.len());
        for p in &law.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            law_var_map.insert(p.id, (vid, vty.clone()));
            law_param_vids.push((vid, vty));
        }

        let empty_muts = BTreeSet::new();
        let mut contract_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut const_slot_lets: BTreeMap<LocalId, Vec<PendingLet>> = BTreeMap::new();
        let mut slot_arg_terms: Vec<VclTerm> = Vec::with_capacity(contract.params.len());
        let mut adapter_prefix_lets: Vec<PendingLet> = Vec::new();
        for (c_param, slot) in contract.params.iter().zip(slot_bindings) {
            match slot {
                SlotPattern::BindParam(lp_id) => {
                    let bound = law_var_map.get(lp_id).cloned().ok_or_else(|| {
                        LowerError::UnsupportedImperativeControlFlow {
                            reason: format!(
                                "law '{}' slot binding LocalId({}) not found in law parameters",
                                law.name, lp_id.0
                            ),
                            span: law.span,
                        }
                    })?;
                    slot_arg_terms.push(VclTerm::Var {
                        id: bound.0,
                        origin: span_to_origin(self.sm, law.span),
                    });
                    contract_var_map.insert(c_param.id, bound);
                }
                SlotPattern::ClosedConst(const_expr) => {
                    let mut empty_map = BTreeMap::new();
                    let (mut lets, cterm) =
                        self.lower_expr_effects(const_expr, &mut empty_map, &empty_muts, None)?;
                    adapter_prefix_lets.extend(lets.iter().cloned());
                    slot_arg_terms.push(cterm.clone());

                    let c_vid = self.alloc_var(const_expr.span)?;
                    let c_ty = lower_val_type(&c_param.ty);
                    lets.push(PendingLet {
                        var: c_vid,
                        ty: c_ty.clone(),
                        val: cterm,
                        origin: span_to_origin(self.sm, const_expr.span),
                    });
                    contract_var_map.insert(c_param.id, (c_vid, c_ty));
                    const_slot_lets.insert(c_param.id, lets);
                }
            }
        }

        let mut antecedents: Vec<VclProp> = Vec::new();
        // 1. Contract preconditions (in declaration order)
        for c_req in &contract.requires {
            let mut free = BTreeSet::new();
            collect_free_in_expr(&c_req.expr, &BTreeSet::new(), &[], &mut free);
            let mut prefix_lets = Vec::new();
            for c_param in &contract.params {
                if free.contains(&c_param.id)
                    && let Some(clets) = const_slot_lets.get(&c_param.id)
                {
                    prefix_lets.extend(clets.iter().cloned());
                }
            }
            let mut cmap = contract_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            prefix_lets.extend(lets);
            antecedents.push(bool_term_to_prop(wrap_lets(prefix_lets, term)));
        }

        // 2. Law preconditions & body (with abstract contract calls bound to `target_fn` or `via_dec_eval_def`)
        let subst_mode = match via_dec_eval_def {
            Some(dec_eval_def) => ContractCallSubst::ViaDecEval(dec_eval_def),
            None => ContractCallSubst::Direct(DefId(target_fn.id.0)),
        };
        let prev_subst = self.contract_call_subst.replace((contract.id, subst_mode));
        let law_res: Result<(Vec<VclProp>, VclProp), LowerError> = (|| {
            let mut law_ants = Vec::with_capacity(law.requires.len());
            for l_req in &law.requires {
                let mut lmap = law_var_map.clone();
                let (lets, term) =
                    self.lower_expr_effects(&l_req.expr, &mut lmap, &empty_muts, None)?;
                law_ants.push(bool_term_to_prop(wrap_lets(lets, term)));
            }
            let mut bmap = law_var_map.clone();
            let (blets, bterm) =
                self.lower_expr_effects(&law.raw_body, &mut bmap, &empty_muts, None)?;
            Ok((law_ants, bool_term_to_prop(wrap_lets(blets, bterm))))
        })();
        self.contract_call_subst = prev_subst;
        let (law_ants, law_concl) = law_res?;
        antecedents.extend(law_ants);

        let body_prop = if let Some(dec_eval_def) = via_dec_eval_def {
            let law_origin = span_to_origin(self.sm, law.span);
            let adapter_term = wrap_lets(
                adapter_prefix_lets,
                VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::Call {
                        callee: dec_eval_def,
                        args: slot_arg_terms,
                        origin: law_origin.clone(),
                    }),
                    index: 0,
                    origin: law_origin,
                },
            );
            VclProp::And(
                Box::new(bool_term_to_prop(adapter_term)),
                Box::new(law_concl),
            )
        } else {
            law_concl
        };

        let mut goal = body_prop;
        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        for (vid, vty) in law_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::ContractLaw,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: law.name.clone(),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_cross_input_law_obligation(
        &mut self,
        contract: &SirContract,
        law: &SirLaw,
        target_fn: &SirFunction,
        via_dec_eval_def: Option<DefId>,
    ) -> Result<ProofObligation, LowerError> {
        let mut law_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut law_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(law.params.len());
        for p in &law.params {
            let vid = self.alloc_var(p.span)?;
            let vty = lower_val_type(&p.ty);
            law_var_map.insert(p.id, (vid, vty.clone()));
            law_param_vids.push((vid, vty));
        }

        let empty_muts = BTreeSet::new();
        let subst_mode = match via_dec_eval_def {
            Some(dec_eval_def) => ContractCallSubst::ViaDecEval(dec_eval_def),
            None => ContractCallSubst::Direct(DefId(target_fn.id.0)),
        };

        let prev_subst = self.contract_call_subst.replace((contract.id, subst_mode));
        let law_res: Result<(Vec<VclProp>, VclProp), LowerError> = (|| {
            let mut antecedents: Vec<VclProp> = Vec::new();
            let mut via_adapter_props: Vec<VclProp> = Vec::new();

            for ev in &law.call_events {
                if ev.args.len() != contract.params.len() {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: format!(
                            "law '{}' call event arity {} does not match contract '{}' arity {}",
                            law.name,
                            ev.args.len(),
                            contract.name,
                            contract.params.len()
                        ),
                        span: ev.span,
                    });
                }
                let mut ev_contract_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
                let mut ev_param_lets: BTreeMap<LocalId, Vec<PendingLet>> = BTreeMap::new();
                let mut ev_arg_terms: Vec<VclTerm> = Vec::with_capacity(ev.args.len());
                let mut ev_all_lets: Vec<PendingLet> = Vec::new();

                for (c_param, arg_expr) in contract.params.iter().zip(&ev.args) {
                    let mut amap = law_var_map.clone();
                    let (mut alets, aterm) =
                        self.lower_expr_effects(arg_expr, &mut amap, &empty_muts, None)?;
                    let c_ty = lower_val_type(&c_param.ty);
                    ev_all_lets.extend(alets.iter().cloned());
                    ev_arg_terms.push(aterm.clone());

                    if alets.is_empty()
                        && let VclTerm::Var {
                            id: existing_vid, ..
                        } = aterm
                    {
                        ev_contract_map.insert(c_param.id, (existing_vid, c_ty));
                    } else {
                        let c_vid = self.alloc_var(arg_expr.span)?;
                        alets.push(PendingLet {
                            var: c_vid,
                            ty: c_ty.clone(),
                            val: aterm,
                            origin: span_to_origin(self.sm, arg_expr.span),
                        });
                        ev_contract_map.insert(c_param.id, (c_vid, c_ty));
                        ev_param_lets.insert(c_param.id, alets);
                    }
                }

                for c_req in &contract.requires {
                    let mut free = BTreeSet::new();
                    collect_free_in_expr(&c_req.expr, &BTreeSet::new(), &[], &mut free);
                    let mut prefix_lets = Vec::new();
                    for c_param in &contract.params {
                        if free.contains(&c_param.id)
                            && let Some(plets) = ev_param_lets.get(&c_param.id)
                        {
                            prefix_lets.extend(plets.iter().cloned());
                        }
                    }
                    let mut cmap = ev_contract_map.clone();
                    let (lets, term) =
                        self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
                    prefix_lets.extend(lets);
                    let req_prop = bool_term_to_prop(wrap_lets(prefix_lets, term));
                    if !antecedents
                        .iter()
                        .any(|existing| props_alpha_eq(existing, &req_prop))
                    {
                        antecedents.push(req_prop);
                    }
                }

                if let Some(dec_eval_def) = via_dec_eval_def {
                    let ev_origin = span_to_origin(self.sm, ev.span);
                    let adapter_term = wrap_lets(
                        ev_all_lets,
                        VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::Call {
                                callee: dec_eval_def,
                                args: ev_arg_terms,
                                origin: ev_origin.clone(),
                            }),
                            index: 0,
                            origin: ev_origin,
                        },
                    );
                    let adapter_prop = bool_term_to_prop(adapter_term);
                    if !via_adapter_props
                        .iter()
                        .any(|existing| props_alpha_eq(existing, &adapter_prop))
                    {
                        via_adapter_props.push(adapter_prop);
                    }
                }
            }

            for l_req in &law.requires {
                let mut lmap = law_var_map.clone();
                let (lets, term) =
                    self.lower_expr_effects(&l_req.expr, &mut lmap, &empty_muts, None)?;
                antecedents.push(bool_term_to_prop(wrap_lets(lets, term)));
            }

            let mut bmap = law_var_map.clone();
            let (blets, bterm) =
                self.lower_expr_effects(&law.raw_body, &mut bmap, &empty_muts, None)?;
            let mut body_prop = bool_term_to_prop(wrap_lets(blets, bterm));
            for adapter_prop in via_adapter_props.into_iter().rev() {
                body_prop = VclProp::And(Box::new(adapter_prop), Box::new(body_prop));
            }
            Ok((antecedents, body_prop))
        })();
        self.contract_call_subst = prev_subst;

        let (antecedents, body_prop) = law_res?;
        let mut goal = body_prop;
        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        for (vid, vty) in law_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::ContractLaw,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: law.name.clone(),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_via_defs(
        &mut self,
        func: &SirFunction,
        via: &SirViaClause,
    ) -> Result<LoweredViaDefs, LowerError> {
        let via_origin = span_to_origin(self.sm, via.span);
        let z_ty = lowered_fn_ret_type(func);
        let raw_ret_ty = lower_val_type(&func.ret_ty);
        let has_inout = fn_has_inout(func);
        let contract = self
            .module
            .contract(via.contract_id)
            .expect("via target contract must exist in SirModule");
        let contract_ret_ty = lower_val_type(&contract.ret_ty);

        let prev_site_id = std::mem::replace(&mut self.next_checked_site_id, 0);
        let res = (|| {
            // 1. Emit `f$adapter_ok(p_0, ..., p_{n-1}, z: z_ty) -> Bool`
            self.next_checked_site_id = 0;
            let adapter_ok = {
                let (params, base_var_map, z_lets, ret_var) = self.build_via_helper_preamble(
                    func,
                    via,
                    &z_ty,
                    &raw_ret_ty,
                    has_inout,
                    &via_origin,
                )?;
                let empty_muts = BTreeSet::new();
                let mut varms = Vec::with_capacity(via.arms.len());
                for arm in &via.arms {
                    let arm_origin = span_to_origin(self.sm, arm.span);
                    let mut arm_map = base_var_map.clone();
                    let vpat = self.lower_pattern(&arm.pattern, &mut arm_map)?;
                    let mut conds = Vec::new();

                    if self.fault != LowerFault::DropViaFramePreserve {
                        for s_id in &arm.auto_preserve_inouts {
                            let (post_vid, _) = base_var_map[s_id];
                            let old_lid = via
                                .old_param_locals
                                .iter()
                                .find(|(pid, _)| pid == s_id)
                                .map(|(_, oid)| *oid)
                                .expect("auto_preserve inout must have old_param_local");
                            let (old_vid, _) = base_var_map[&old_lid];
                            conds.push(VclTerm::Binary {
                                op: VclBinOp::Eq,
                                lhs: Box::new(VclTerm::Var {
                                    id: post_vid,
                                    origin: arm_origin.clone(),
                                }),
                                rhs: Box::new(VclTerm::Var {
                                    id: old_vid,
                                    origin: arm_origin.clone(),
                                }),
                                origin: arm_origin.clone(),
                            });
                        }
                    }

                    if let Some(g) = &arm.guard {
                        conds.push(self.lower_match_guard(g, &arm_map, &empty_muts, None)?);
                    }

                    let arm_body = conjoin_terms(conds, arm_origin);
                    varms.push(VclMatchArm {
                        pattern: vpat,
                        guard: None,
                        body: arm_body,
                    });
                }

                let match_term = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(ret_var)),
                    arms: varms,
                    origin: via_origin.clone(),
                };
                VclDef {
                    id: self.alloc_def(via.span)?,
                    name: format!("{}$adapter_ok", func.name),
                    version: func.version.clone(),
                    params,
                    ret_ty: VclType::Bool,
                    requires: None,
                    body: wrap_lets(z_lets, match_term),
                    origin: via_origin.clone(),
                }
            };

            // 2. Emit `f$obs(p_0, ..., p_{n-1}, z: z_ty) -> ContractRet`
            self.next_checked_site_id = 0;
            let obs = {
                let (params, base_var_map, z_lets, ret_var) = self.build_via_helper_preamble(
                    func,
                    via,
                    &z_ty,
                    &raw_ret_ty,
                    has_inout,
                    &via_origin,
                )?;
                let empty_muts = BTreeSet::new();
                let mut varms = Vec::with_capacity(via.arms.len());
                for arm in &via.arms {
                    let mut arm_map = base_var_map.clone();
                    let vpat = self.lower_pattern(&arm.pattern, &mut arm_map)?;
                    let (b_lets, b_term) =
                        self.lower_expr_effects(&arm.body, &mut arm_map, &empty_muts, None)?;
                    varms.push(VclMatchArm {
                        pattern: vpat,
                        guard: None,
                        body: wrap_lets(b_lets, b_term),
                    });
                }
                let match_term = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(ret_var)),
                    arms: varms,
                    origin: via_origin.clone(),
                };
                VclDef {
                    id: self.alloc_def(via.span)?,
                    name: format!("{}$obs", func.name),
                    version: func.version.clone(),
                    params,
                    ret_ty: contract_ret_ty.clone(),
                    requires: None,
                    body: wrap_lets(z_lets, match_term),
                    origin: via_origin.clone(),
                }
            };

            // 3. Emit `f$dec_eval(c_0, ..., c_{m-1}) -> (Bool, ContractRet)` in contract parameter order.
            self.next_checked_site_id = 0;
            let dec_eval = {
                let mut c_params = Vec::with_capacity(via.contract_param_map.len());
                let mut c_param_vids = Vec::with_capacity(via.contract_param_map.len());
                for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
                    let p = &func.params[p_idx];
                    let vid = self.alloc_var(p.span)?;
                    let cname = contract
                        .params
                        .get(c_idx)
                        .map(|cp| cp.name.clone())
                        .unwrap_or_else(|| p.name.clone());
                    c_params.push((vid, cname, lower_val_type(&p.ty)));
                    c_param_vids.push(vid);
                }

                // Invert `contract_param_map` (`c_idx -> p_idx`) to build candidate argument order.
                let mut cand_arg_vids = vec![VarId(0); func.params.len()];
                for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
                    cand_arg_vids[p_idx] = c_param_vids[c_idx];
                }

                let mut req_var_map = BTreeMap::new();
                for (p_idx, p) in func.params.iter().enumerate() {
                    req_var_map.insert(p.id, (cand_arg_vids[p_idx], lower_val_type(&p.ty)));
                }
                let dec_requires = self.lower_requires_clauses(&func.requires, &req_var_map)?;

                let cand_args: Vec<VclTerm> = cand_arg_vids
                    .iter()
                    .map(|&vid| VclTerm::Var {
                        id: vid,
                        origin: via_origin.clone(),
                    })
                    .collect();

                let z_vid = self.alloc_var(via.span)?;
                let mut adapter_args = cand_args.clone();
                adapter_args.push(VclTerm::Var {
                    id: z_vid,
                    origin: via_origin.clone(),
                });
                let mut obs_args = cand_args.clone();
                obs_args.push(VclTerm::Var {
                    id: z_vid,
                    origin: via_origin.clone(),
                });

                let call_f = VclTerm::Call {
                    callee: DefId(func.id.0),
                    args: cand_args,
                    origin: via_origin.clone(),
                };
                let call_adapter = VclTerm::Call {
                    callee: adapter_ok.id,
                    args: adapter_args,
                    origin: via_origin.clone(),
                };
                let call_obs = VclTerm::Call {
                    callee: obs.id,
                    args: obs_args,
                    origin: via_origin.clone(),
                };

                let body = VclTerm::Let {
                    var: z_vid,
                    ty: z_ty,
                    val: Box::new(call_f),
                    body: Box::new(VclTerm::TupleLit {
                        items: vec![call_adapter, call_obs],
                        origin: via_origin.clone(),
                    }),
                    origin: via_origin.clone(),
                };

                VclDef {
                    id: self.alloc_def(via.span)?,
                    name: format!("{}$dec_eval", func.name),
                    version: func.version.clone(),
                    params: c_params,
                    ret_ty: VclType::Tuple(vec![VclType::Bool, contract_ret_ty]),
                    requires: dec_requires,
                    body,
                    origin: via_origin,
                }
            };

            Ok(LoweredViaDefs {
                adapter_ok,
                obs,
                dec_eval,
            })
        })();
        self.next_checked_site_id = prev_site_id;
        res
    }

    #[allow(clippy::type_complexity)]
    fn build_via_helper_preamble(
        &mut self,
        func: &SirFunction,
        via: &SirViaClause,
        z_ty: &VclType,
        raw_ret_ty: &VclType,
        has_inout: bool,
        origin: &Option<SourceOrigin>,
    ) -> Result<
        (
            Vec<(VarId, String, VclType)>,
            BTreeMap<LocalId, (VarId, VclType)>,
            Vec<PendingLet>,
            VarId,
        ),
        LowerError,
    > {
        let mut params = Vec::with_capacity(func.params.len() + 1);
        let mut entry_vids: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        for p in &func.params {
            let pvid = self.alloc_var(p.span)?;
            let pty = lower_val_type(&p.ty);
            let pname = if p.mode == ParamMode::InOut {
                format!("{}_old", p.name)
            } else {
                p.name.clone()
            };
            params.push((pvid, pname, pty.clone()));
            entry_vids.insert(p.id, (pvid, pty));
        }
        let z_vid = self.alloc_var(via.span)?;
        params.push((z_vid, "z".to_string(), z_ty.clone()));

        let mut base_var_map = BTreeMap::new();
        let mut z_lets = Vec::new();

        let ret_var = if has_inout {
            let rv = self.alloc_var(via.span)?;
            z_lets.push(PendingLet {
                var: rv,
                ty: raw_ret_ty.clone(),
                val: VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::Var {
                        id: z_vid,
                        origin: origin.clone(),
                    }),
                    index: 0,
                    origin: origin.clone(),
                },
                origin: origin.clone(),
            });
            rv
        } else {
            z_vid
        };
        base_var_map.insert(via.ret_binder_id, (ret_var, raw_ret_ty.clone()));

        let mut inout_idx = 0usize;
        for p in &func.params {
            let (entry_vid, vty) = entry_vids[&p.id].clone();
            if p.mode == ParamMode::InOut {
                let post_vid = self.alloc_var(p.span)?;
                z_lets.push(PendingLet {
                    var: post_vid,
                    ty: vty.clone(),
                    val: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::Var {
                            id: z_vid,
                            origin: origin.clone(),
                        }),
                        index: 1 + inout_idx,
                        origin: origin.clone(),
                    },
                    origin: origin.clone(),
                });
                base_var_map.insert(p.id, (post_vid, vty));
                inout_idx += 1;
            } else {
                base_var_map.insert(p.id, (entry_vid, vty));
            }
        }

        for &(s_id, old_id) in &via.old_param_locals {
            let (entry_vid, vty) = entry_vids[&s_id].clone();
            base_var_map.insert(old_id, (entry_vid, vty));
        }

        Ok((params, base_var_map, z_lets, ret_var))
    }

    fn lower_pattern(
        &mut self,
        pat: &TypedPattern,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
    ) -> Result<VclPattern, LowerError> {
        match pat {
            TypedPattern::Wildcard(_) => Ok(VclPattern::Wildcard),
            TypedPattern::Bind { id, ty, span, .. } => {
                let vid = self.alloc_var(*span)?;
                var_map.insert(*id, (vid, lower_val_type(ty)));
                Ok(VclPattern::Bind(vid))
            }
            TypedPattern::BoolLit(b, _) => Ok(VclPattern::Lit(VclValue::Bool(*b))),
            TypedPattern::IntLit(n, _) => Ok(VclPattern::Lit(VclValue::Int(n.clone()))),
            TypedPattern::I64Lit(i, _) => Ok(VclPattern::Lit(VclValue::I64(*i))),
            TypedPattern::U64Lit(u, _) => Ok(VclPattern::Lit(VclValue::U64(*u))),
            TypedPattern::U32Lit(u, _) => Ok(VclPattern::Lit(VclValue::U32(*u))),
            TypedPattern::U8Lit(u, _) => Ok(VclPattern::Lit(VclValue::U8(*u))),
            TypedPattern::BytesLit(b, _) => Ok(VclPattern::Lit(VclValue::Bytes(b.clone()))),
            TypedPattern::Tuple(ps, _) => {
                if ps.is_empty() {
                    Ok(VclPattern::Lit(VclValue::Unit))
                } else {
                    let mut out = Vec::with_capacity(ps.len());
                    for p in ps {
                        out.push(self.lower_pattern(p, var_map)?);
                    }
                    Ok(VclPattern::Tuple(out))
                }
            }
            TypedPattern::OptionSome(p, _) => Ok(VclPattern::OptionSome(Box::new(
                self.lower_pattern(p, var_map)?,
            ))),
            TypedPattern::OptionNone(_) => Ok(VclPattern::OptionNone),
            TypedPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload,
                ..
            } => {
                let vpayload = match payload {
                    Some(p) => Some(Box::new(self.lower_pattern(p, var_map)?)),
                    None => None,
                };
                Ok(VclPattern::EnumVariant {
                    enum_id: EnumId(enum_id.0),
                    variant_idx: *variant_idx,
                    payload: vpayload,
                })
            }
        }
    }

    /// Lift a non-escaping closure `(params...) -> body` into a top-level first-order `VclDef`,
    /// sorting captured locals deterministically by `LocalId`.
    fn lift_closure(
        &mut self,
        label: &str,
        closure_params: &[TypedParam],
        body: &SirExpr,
        outer_var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        origin_span: Span,
    ) -> Result<(DefId, Vec<VclTerm>), LowerError> {
        if expr_may_return(body) {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason: "`return` inside a closure body cannot cross closure boundary".to_string(),
                span: body.span,
            });
        }
        let mut bound = BTreeSet::new();
        for p in closure_params {
            bound.insert(p.id);
        }
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &bound, &[], &mut free_locals);

        let mut env_args = Vec::with_capacity(free_locals.len());
        let mut vcl_params = Vec::with_capacity(free_locals.len() + closure_params.len());
        let mut inner_var_map = BTreeMap::new();

        // Free locals are iterated in sorted `LocalId` order (`BTreeSet<LocalId>`).
        for lid in free_locals {
            let (outer_vid, vty) = outer_var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: span_to_origin(self.sm, origin_span),
            });
            let cap_vid = self.alloc_var(origin_span)?;
            inner_var_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        for (idx, p) in closure_params.iter().enumerate() {
            let pvid = self.alloc_var(p.span)?;
            let pty = lower_val_type(&p.ty);
            if self.fault == LowerFault::FreezeMapValuesKeyToOne
                && label == "map_values"
                && idx == 0
                && pty == VclType::U64
            {
                // Fault injection for T08: map `id` to a dummy constant `1u64` let-binding instead of `pvid`!
                let frozen_vid = self.alloc_var(p.span)?;
                inner_var_map.insert(p.id, (frozen_vid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            } else {
                inner_var_map.insert(p.id, (pvid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            }
        }

        let ret_ty = lower_val_type(body.ty.as_ref().expect("typed closure body has value type"));
        let empty_muts = BTreeSet::new();
        let mut body_map = inner_var_map.clone();
        let prev_site_id = std::mem::replace(&mut self.next_checked_site_id, 0);
        let body_res = self.lower_expr_effects(body, &mut body_map, &empty_muts, None);
        self.next_checked_site_id = prev_site_id;
        let (b_lets, b_term) = body_res?;
        let mut lowered_body = wrap_lets(b_lets, b_term);

        if self.fault == LowerFault::FreezeMapValuesKeyToOne
            && label == "map_values"
            && !closure_params.is_empty()
            && lower_val_type(&closure_params[0].ty) == VclType::U64
        {
            let (frozen_vid, _) = inner_var_map[&closure_params[0].id];
            lowered_body = VclTerm::Let {
                var: frozen_vid,
                ty: VclType::U64,
                val: Box::new(VclTerm::u64_lit(1)),
                body: Box::new(lowered_body),
                origin: None,
            };
        }

        let def_id = self.alloc_def(origin_span)?;
        self.lifted_defs.push(VclDef {
            id: def_id,
            name: format!("{}${label}${}", self.lifted_prefix, def_id.0),
            version: None,
            params: vcl_params,
            ret_ty,
            requires: None,
            body: lowered_body,
            origin: span_to_origin(self.sm, origin_span),
        });

        Ok((def_id, env_args))
    }

    /// Lower an expression in function-tail position, always returning a `VclTerm`
    /// of type `ret_ctx.vcl_ret_ty` (packing `inout` final bindings into the return tuple).
    fn lower_expr_fn_tail(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::Block { stmts, tail } => self.lower_block(
                stmts,
                tail.as_deref(),
                expr.span,
                var_map,
                mut_locals,
                Some(ret_ctx),
                BlockMode::FnTail,
            ),
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let Some(eb) = else_branch else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`if` without `else` in function tail position".to_string(),
                        span: expr.span,
                    });
                };
                self.eval_subexpr_and_then(
                    cond,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::FnTail,
                    |this, vcond, cond_map| {
                        let vt =
                            this.lower_expr_fn_tail(then_branch, cond_map, mut_locals, ret_ctx)?;
                        let ve = this.lower_expr_fn_tail(eb, cond_map, mut_locals, ret_ctx)?;
                        Ok(VclTerm::If {
                            cond: Box::new(vcond),
                            then_branch: Box::new(vt),
                            else_branch: Box::new(ve),
                            origin,
                        })
                    },
                )
            }
            TypedExprKind::Match { scrutinee, arms } => self.eval_subexpr_and_then(
                scrutinee,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::FnTail,
                |this, vscrut, s_map| {
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = s_map.clone();
                        let vpat = this.lower_pattern(&arm.pattern, &mut arm_map)?;
                        let vguard = match &arm.guard {
                            Some(g) => Some(this.lower_match_guard(
                                g,
                                &arm_map,
                                mut_locals,
                                Some(ret_ctx),
                            )?),
                            None => None,
                        };
                        let vbody =
                            this.lower_expr_fn_tail(&arm.body, &arm_map, mut_locals, ret_ctx)?;
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body: vbody,
                        });
                    }
                    Ok(VclTerm::Match {
                        scrutinee: Box::new(vscrut),
                        arms: varms,
                        origin,
                    })
                },
            ),
            TypedExprKind::Return { value } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::FnTail,
                |_, val_term, local_map| {
                    Ok(pack_return_value(
                        val_term,
                        local_map,
                        Some(ret_ctx),
                        origin,
                    ))
                },
            ),
            _ => self.eval_subexpr_and_then(
                expr,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::FnTail,
                |_, val_term, local_map| {
                    Ok(pack_return_value(
                        val_term,
                        local_map,
                        Some(ret_ctx),
                        origin,
                    ))
                },
            ),
        }
    }

    /// Lower a return-free expression in value position, threading any `inout` call mutations into
    /// `var_map` and returning pending `Let` bindings that must wrap uses of the returned term.
    ///
    /// Fail-closed invariant: any expression containing `return` MUST be lowered through
    /// `lower_value_to_step` / `eval_subexpr_and_then` and is rejected here.
    fn lower_expr_effects(
        &mut self,
        expr: &SirExpr,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        if expr_may_return(expr) {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason:
                    "early `return` inside value expression requires Step-mode lowering context"
                        .to_string(),
                span: expr.span,
            });
        }
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::IntLit(n) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::Int(n.clone()),
                    origin,
                },
            )),
            TypedExprKind::I64Lit(i) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::I64(*i),
                    origin,
                },
            )),
            TypedExprKind::U64Lit(u) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::U64(*u),
                    origin,
                },
            )),
            TypedExprKind::U32Lit(u) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::U32(*u),
                    origin,
                },
            )),
            TypedExprKind::U8Lit(u) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::U8(*u),
                    origin,
                },
            )),
            TypedExprKind::BytesLit(b) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::Bytes(b.clone()),
                    origin,
                },
            )),
            TypedExprKind::BoolLit(b) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::Bool(*b),
                    origin,
                },
            )),
            TypedExprKind::Local { id, .. } => {
                let (vid, _) = var_map[id];
                Ok((Vec::new(), VclTerm::Var { id: vid, origin }))
            }
            TypedExprKind::TupleLit(items) => {
                if items.is_empty() {
                    return Ok((
                        Vec::new(),
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin,
                        },
                    ));
                }
                let mut lets = Vec::new();
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    let (il, it) = self.lower_expr_effects(i, var_map, mut_locals, ret_ctx)?;
                    lets.extend(il);
                    vitems.push(it);
                }
                Ok((
                    lets,
                    VclTerm::TupleLit {
                        items: vitems,
                        origin,
                    },
                ))
            }
            TypedExprKind::TupleProj { tuple, index } => {
                let (lets, t) = self.lower_expr_effects(tuple, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::TupleProj {
                        tuple: Box::new(t),
                        index: *index,
                        origin,
                    },
                ))
            }
            TypedExprKind::OptionSome { elem_ty, value } => {
                let (lets, v) = self.lower_expr_effects(value, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::SomeLit {
                        elem_ty: lower_val_type(elem_ty),
                        value: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::OptionNone { elem_ty } => Ok((
                Vec::new(),
                VclTerm::NoneLit {
                    elem_ty: lower_val_type(elem_ty),
                    origin,
                },
            )),
            TypedExprKind::ListLit { elem_ty, items } => {
                let mut lets = Vec::new();
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    let (il, it) = self.lower_expr_effects(i, var_map, mut_locals, ret_ctx)?;
                    lets.extend(il);
                    vitems.push(it);
                }
                Ok((
                    lets,
                    VclTerm::ListLit {
                        elem_ty: lower_val_type(elem_ty),
                        items: vitems,
                        origin,
                    },
                ))
            }
            TypedExprKind::MapLit {
                key_ty,
                val_ty,
                entries,
            } => {
                let mut lets = Vec::new();
                let mut ventries = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let (kl, kt) = self.lower_expr_effects(k, var_map, mut_locals, ret_ctx)?;
                    lets.extend(kl);
                    let (vl, vt) = self.lower_expr_effects(v, var_map, mut_locals, ret_ctx)?;
                    lets.extend(vl);
                    ventries.push((kt, vt));
                }
                Ok((
                    lets,
                    VclTerm::MapLit {
                        key_ty: lower_val_type(key_ty),
                        val_ty: lower_val_type(val_ty),
                        entries: ventries,
                        origin,
                    },
                ))
            }
            TypedExprKind::StructLit { id, fields } => {
                let mut lets = Vec::new();
                let mut vfields = Vec::with_capacity(fields.len());
                for f in fields {
                    let (fl, ft) = self.lower_expr_effects(f, var_map, mut_locals, ret_ctx)?;
                    lets.extend(fl);
                    vfields.push(ft);
                }
                Ok((
                    lets,
                    VclTerm::StructLit {
                        id: StructId(id.0),
                        fields: vfields,
                        origin,
                    },
                ))
            }
            TypedExprKind::FieldProj {
                base, field_idx, ..
            } => {
                let (lets, b) = self.lower_expr_effects(base, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::FieldProj {
                        base: Box::new(b),
                        field_idx: *field_idx,
                        origin,
                    },
                ))
            }
            TypedExprKind::EnumLit {
                id,
                variant_idx,
                payload,
            } => {
                let mut lets = Vec::new();
                let vpayload = match payload {
                    Some(p) => {
                        let (pl, pt) = self.lower_expr_effects(p, var_map, mut_locals, ret_ctx)?;
                        lets.extend(pl);
                        Some(Box::new(pt))
                    }
                    None => None,
                };
                Ok((
                    lets,
                    VclTerm::EnumLit {
                        id: EnumId(id.0),
                        variant_idx: *variant_idx,
                        payload: vpayload,
                        origin,
                    },
                ))
            }
            TypedExprKind::Unary { op, expr: inner } => {
                let vop = match op {
                    UnaryOp::Neg => VclUnaryOp::Neg,
                    UnaryOp::Not => VclUnaryOp::Not,
                };
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Unary {
                        op: vop,
                        expr: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::CheckedCheck {
                inner_ty,
                pred_id,
                expr: inner,
                ..
            } => {
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::CheckedCheck {
                        inner_ty: lower_val_type(inner_ty),
                        pred: DefId(pred_id.0),
                        expr: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::CheckedFromProved {
                inner_ty,
                pred_id,
                expr: inner,
                ..
            } => {
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                let site_id = self.alloc_checked_site_id(expr.span)?;
                Ok((
                    lets,
                    VclTerm::CheckedFromProved {
                        site_id,
                        inner_ty: lower_val_type(inner_ty),
                        pred: DefId(pred_id.0),
                        expr: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::CheckedValue { expr: inner, .. } => {
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::CheckedValue {
                        expr: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::IntCast {
                expr: inner,
                from_ty,
                to_ty,
                checked,
            } => {
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::IntCast {
                        expr: Box::new(v),
                        from_ty: lower_val_type(from_ty),
                        to_ty: lower_val_type(to_ty),
                        checked: *checked,
                        origin,
                    },
                ))
            }
            TypedExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::And | BinOp::Or => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let mut rhs_muts = BTreeSet::new();
                    collect_assigned_locals_expr(rhs, mut_locals, &mut rhs_muts);
                    if rhs_muts.is_empty() {
                        let mut rmap = var_map.clone();
                        let (r_lets, r) =
                            self.lower_expr_effects(rhs, &mut rmap, mut_locals, ret_ctx)?;
                        let r_wrapped = wrap_lets(r_lets, r);
                        let term = if *op == BinOp::And {
                            VclTerm::and_short_circuit(l, r_wrapped, origin)
                        } else {
                            VclTerm::or_short_circuit(l, r_wrapped, origin)
                        };
                        Ok((lets, term))
                    } else {
                        let state_vars: Vec<LocalId> = rhs_muts.into_iter().collect();
                        let mut rmap = var_map.clone();
                        let (r_lets, r) =
                            self.lower_expr_effects(rhs, &mut rmap, mut_locals, ret_ctx)?;
                        let r_packed = wrap_lets(
                            r_lets,
                            pack_value_and_vars(r, &state_vars, &rmap, origin.clone()),
                        );
                        let short_lit = VclTerm::bool_lit(*op == BinOp::Or);
                        let short_packed =
                            pack_value_and_vars(short_lit, &state_vars, var_map, origin.clone());
                        let if_term = if *op == BinOp::And {
                            VclTerm::If {
                                cond: Box::new(l),
                                then_branch: Box::new(r_packed),
                                else_branch: Box::new(short_packed),
                                origin: origin.clone(),
                            }
                        } else {
                            VclTerm::If {
                                cond: Box::new(l),
                                then_branch: Box::new(short_packed),
                                else_branch: Box::new(r_packed),
                                origin: origin.clone(),
                            }
                        };
                        let res_term = self.bind_exported_tuple(
                            if_term,
                            VclType::Bool,
                            &state_vars,
                            var_map,
                            &mut lets,
                            expr.span,
                            origin,
                        )?;
                        Ok((lets, res_term))
                    }
                }
                BinOp::Concat => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let (r_lets, r) = self.lower_expr_effects(rhs, var_map, mut_locals, ret_ctx)?;
                    lets.extend(r_lets);
                    Ok((
                        lets,
                        VclTerm::Container {
                            op: VclContainerOp::ListConcat {
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                            },
                            origin,
                        },
                    ))
                }
                _ => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let (r_lets, r) = self.lower_expr_effects(rhs, var_map, mut_locals, ret_ctx)?;
                    lets.extend(r_lets);
                    let vop = match op {
                        BinOp::Add => VclBinOp::Add,
                        BinOp::Sub => VclBinOp::Sub,
                        BinOp::Mul => VclBinOp::Mul,
                        BinOp::Div => VclBinOp::Div,
                        BinOp::Mod => VclBinOp::Mod,
                        BinOp::Eq => VclBinOp::Eq,
                        BinOp::Ne => VclBinOp::Ne,
                        BinOp::Lt => VclBinOp::Lt,
                        BinOp::Le => VclBinOp::Le,
                        BinOp::Gt => VclBinOp::Gt,
                        BinOp::Ge => VclBinOp::Ge,
                        BinOp::And | BinOp::Or | BinOp::Concat => unreachable!(),
                    };
                    Ok((
                        lets,
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            origin,
                        },
                    ))
                }
            },
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (mut lets, vcond) =
                    self.lower_expr_effects(cond, var_map, mut_locals, ret_ctx)?;
                let Some(eb) = else_branch else {
                    if expr.ty.is_some() {
                        return Err(LowerError::UnsupportedImperativeControlFlow {
                            reason: "`if` without `else` in value position".to_string(),
                            span: expr.span,
                        });
                    }
                    let mut mutated = BTreeSet::new();
                    collect_assigned_locals_expr(then_branch, mut_locals, &mut mutated);
                    if mutated.is_empty() {
                        let mut tmap = var_map.clone();
                        let (tl, vt) =
                            self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                        let vt =
                            self.discard_to_unit_if_needed(then_branch, vt, then_branch.span)?;
                        return Ok((
                            lets,
                            VclTerm::If {
                                cond: Box::new(vcond),
                                then_branch: Box::new(wrap_lets(tl, vt)),
                                else_branch: Box::new(VclTerm::Lit {
                                    value: VclValue::Unit,
                                    origin: origin.clone(),
                                }),
                                origin,
                            },
                        ));
                    }
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let vt = self.discard_to_unit_if_needed(then_branch, vt, then_branch.span)?;
                    let vt_packed = wrap_lets(
                        tl,
                        pack_value_and_vars(vt, &state_vars, &tmap, origin.clone()),
                    );
                    let ve_packed = pack_value_and_vars(
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        },
                        &state_vars,
                        var_map,
                        origin.clone(),
                    );
                    let if_term = VclTerm::If {
                        cond: Box::new(vcond),
                        then_branch: Box::new(vt_packed),
                        else_branch: Box::new(ve_packed),
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        if_term,
                        VclType::Unit,
                        &state_vars,
                        var_map,
                        &mut lets,
                        expr.span,
                        origin,
                    )?;
                    return Ok((lets, res_term));
                };
                let mut mutated = BTreeSet::new();
                collect_assigned_locals_expr(then_branch, mut_locals, &mut mutated);
                collect_assigned_locals_expr(eb, mut_locals, &mut mutated);

                if mutated.is_empty() || expr.diverges {
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let mut emap = var_map.clone();
                    let (el, ve) = self.lower_expr_effects(eb, &mut emap, mut_locals, ret_ctx)?;
                    Ok((
                        lets,
                        VclTerm::If {
                            cond: Box::new(vcond),
                            then_branch: Box::new(wrap_lets(tl, vt)),
                            else_branch: Box::new(wrap_lets(el, ve)),
                            origin,
                        },
                    ))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let vt_packed = wrap_lets(
                        tl,
                        pack_value_and_vars(vt, &state_vars, &tmap, origin.clone()),
                    );
                    let mut emap = var_map.clone();
                    let (el, ve) = self.lower_expr_effects(eb, &mut emap, mut_locals, ret_ctx)?;
                    let ve_packed = wrap_lets(
                        el,
                        pack_value_and_vars(ve, &state_vars, &emap, origin.clone()),
                    );
                    let if_term = VclTerm::If {
                        cond: Box::new(vcond),
                        then_branch: Box::new(vt_packed),
                        else_branch: Box::new(ve_packed),
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        if_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        expr.span,
                        origin,
                    )?;
                    Ok((lets, res_term))
                }
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let (mut lets, vscrut) =
                    self.lower_expr_effects(scrutinee, var_map, mut_locals, ret_ctx)?;
                let mut mutated = BTreeSet::new();
                for arm in arms {
                    collect_assigned_locals_expr(&arm.body, mut_locals, &mut mutated);
                }

                if mutated.is_empty() || expr.diverges {
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = var_map.clone();
                        let vpat = self.lower_pattern(&arm.pattern, &mut arm_map)?;
                        let vguard = match &arm.guard {
                            Some(g) => {
                                Some(self.lower_match_guard(g, &arm_map, mut_locals, ret_ctx)?)
                            }
                            None => None,
                        };
                        let (bl, bt) =
                            self.lower_expr_effects(&arm.body, &mut arm_map, mut_locals, ret_ctx)?;
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body: wrap_lets(bl, bt),
                        });
                    }
                    Ok((
                        lets,
                        VclTerm::Match {
                            scrutinee: Box::new(vscrut),
                            arms: varms,
                            origin,
                        },
                    ))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = var_map.clone();
                        let vpat = self.lower_pattern(&arm.pattern, &mut arm_map)?;
                        let vguard = match &arm.guard {
                            Some(g) => {
                                Some(self.lower_match_guard(g, &arm_map, mut_locals, ret_ctx)?)
                            }
                            None => None,
                        };
                        let (bl, bt) =
                            self.lower_expr_effects(&arm.body, &mut arm_map, mut_locals, ret_ctx)?;
                        let body = wrap_lets(
                            bl,
                            pack_value_and_vars(bt, &state_vars, &arm_map, origin.clone()),
                        );
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body,
                        });
                    }
                    let match_term = VclTerm::Match {
                        scrutinee: Box::new(vscrut),
                        arms: varms,
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        match_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        expr.span,
                        origin,
                    )?;
                    Ok((lets, res_term))
                }
            }
            TypedExprKind::Call {
                target,
                callee_name,
                args,
                ..
            } => match target {
                CallTarget::Function(fid) => {
                    let callee_fn = self
                        .module
                        .function(*fid)
                        .expect("called FnId must exist in SirModule");
                    let mut lets = Vec::new();
                    let mut vargs = Vec::with_capacity(args.len());
                    let mut inout_targets: Vec<(LocalId, VclType)> = Vec::new();
                    for a in args {
                        if a.is_inout {
                            let TypedExprKind::Local { id, .. } = &a.expr.kind else {
                                return Err(LowerError::UnsupportedImperativeControlFlow {
                                    reason: "`inout` argument must be a local variable".to_string(),
                                    span: a.span,
                                });
                            };
                            let (vid, vty) = var_map[id].clone();
                            vargs.push(VclTerm::Var {
                                id: vid,
                                origin: span_to_origin(self.sm, a.expr.span),
                            });
                            inout_targets.push((*id, vty));
                        } else {
                            let (al, at) =
                                self.lower_expr_effects(&a.expr, var_map, mut_locals, ret_ctx)?;
                            lets.extend(al);
                            vargs.push(at);
                        }
                    }

                    let call_term = VclTerm::Call {
                        callee: DefId(fid.0),
                        args: vargs,
                        origin: origin.clone(),
                    };
                    if fn_has_inout(callee_fn) {
                        let call_res_ty = lowered_fn_ret_type(callee_fn);
                        let call_res_vid = self.alloc_var(expr.span)?;
                        lets.push(PendingLet {
                            var: call_res_vid,
                            ty: call_res_ty,
                            val: call_term,
                            origin: origin.clone(),
                        });
                        for (idx, (lid, vty)) in inout_targets.into_iter().enumerate() {
                            let out_vid = self.alloc_var(expr.span)?;
                            lets.push(PendingLet {
                                var: out_vid,
                                ty: vty.clone(),
                                val: VclTerm::TupleProj {
                                    tuple: Box::new(VclTerm::var(call_res_vid)),
                                    index: 1 + idx,
                                    origin: origin.clone(),
                                },
                                origin: origin.clone(),
                            });
                            var_map.insert(lid, (out_vid, vty));
                        }
                        Ok((
                            lets,
                            VclTerm::TupleProj {
                                tuple: Box::new(VclTerm::var(call_res_vid)),
                                index: 0,
                                origin,
                            },
                        ))
                    } else {
                        Ok((lets, call_term))
                    }
                }
                CallTarget::Contract(cid) => {
                    if let Some((subst_cid, subst_mode)) = self.contract_call_subst
                        && *cid == subst_cid
                    {
                        let mut lets = Vec::new();
                        let mut vargs = Vec::with_capacity(args.len());
                        for a in args {
                            let (al, at) =
                                self.lower_expr_effects(&a.expr, var_map, mut_locals, ret_ctx)?;
                            lets.extend(al);
                            vargs.push(at);
                        }
                        Ok((
                            lets,
                            Self::build_substituted_contract_call(subst_mode, vargs, origin),
                        ))
                    } else {
                        Err(LowerError::AbstractContractInTerm {
                            callee: callee_name.clone(),
                            span: expr.span,
                        })
                    }
                }
            },
            TypedExprKind::ContainerOp(cop) => {
                self.lower_container_op(cop, expr.span, var_map, mut_locals, ret_ctx)
            }
            TypedExprKind::Quantifier {
                kind,
                pattern,
                elem_ty,
                coll,
                body,
            } => self.lower_quantifier(
                *kind, pattern, elem_ty, coll, body, expr.span, var_map, mut_locals, ret_ctx,
            ),
            TypedExprKind::Return { .. } => Err(LowerError::UnsupportedImperativeControlFlow {
                reason:
                    "early `return` inside value expression requires Step-mode lowering context"
                        .to_string(),
                span: expr.span,
            }),
            TypedExprKind::Block { stmts, tail } => {
                if expr.diverges {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "diverging block inside value expression requires Step-mode lowering context"
                            .to_string(),
                        span: expr.span,
                    });
                }
                let mut mutated = BTreeSet::new();
                collect_assigned_locals_stmts(stmts, mut_locals, &mut mutated);
                if let Some(t) = tail {
                    collect_assigned_locals_expr(t, mut_locals, &mut mutated);
                }
                if mutated.is_empty() {
                    let term = self.lower_block(
                        stmts,
                        tail.as_deref(),
                        expr.span,
                        var_map,
                        mut_locals,
                        ret_ctx,
                        BlockMode::Value,
                    )?;
                    Ok((Vec::new(), term))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let block_term = self.lower_block(
                        stmts,
                        tail.as_deref(),
                        expr.span,
                        var_map,
                        mut_locals,
                        ret_ctx,
                        BlockMode::ValueExport(&state_vars),
                    )?;
                    let mut lets = Vec::new();
                    let res_term = self.bind_exported_tuple(
                        block_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        expr.span,
                        origin,
                    )?;
                    Ok((lets, res_term))
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_exported_tuple(
        &mut self,
        tuple_term: VclTerm,
        val_ty: VclType,
        state_vars: &[LocalId],
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        lets: &mut Vec<PendingLet>,
        span: Span,
        origin: Option<SourceOrigin>,
    ) -> Result<VclTerm, LowerError> {
        let mut tuple_tys = Vec::with_capacity(1 + state_vars.len());
        tuple_tys.push(val_ty);
        for lid in state_vars {
            tuple_tys.push(var_map[lid].1.clone());
        }
        let res_vid = self.alloc_var(span)?;
        lets.push(PendingLet {
            var: res_vid,
            ty: VclType::Tuple(tuple_tys),
            val: tuple_term,
            origin: origin.clone(),
        });
        for (idx, &lid) in state_vars.iter().enumerate() {
            let vty = var_map[&lid].1.clone();
            let out_vid = self.alloc_var(span)?;
            lets.push(PendingLet {
                var: out_vid,
                ty: vty.clone(),
                val: VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res_vid)),
                    index: 1 + idx,
                    origin: origin.clone(),
                },
                origin: origin.clone(),
            });
            var_map.insert(lid, (out_vid, vty));
        }
        Ok(VclTerm::TupleProj {
            tuple: Box::new(VclTerm::var(res_vid)),
            index: 0,
            origin,
        })
    }

    fn lower_container_op(
        &mut self,
        cop: &TypedContainerOp,
        span: Span,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        let origin = span_to_origin(self.sm, span);
        match cop {
            TypedContainerOp::ListLen(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListLen { list: Box::new(l) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListIsEmpty(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let len_term = VclTerm::Container {
                    op: VclContainerOp::ListLen { list: Box::new(l) },
                    origin: origin.clone(),
                };
                Ok((
                    lets,
                    VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(len_term),
                        rhs: Box::new(VclTerm::int_lit(0)),
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListGet { list, index } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (il, i) = self.lower_expr_effects(index, var_map, mut_locals, ret_ctx)?;
                lets.extend(il);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListGet {
                            list: Box::new(l),
                            index: Box::new(i),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListContains { list, elem } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (el, e) = self.lower_expr_effects(elem, var_map, mut_locals, ret_ctx)?;
                lets.extend(el);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListContains {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListPush { list, elem } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (el, e) = self.lower_expr_effects(elem, var_map, mut_locals, ret_ctx)?;
                lets.extend(el);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListPush {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListSumInt(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListSumInt { list: Box::new(l) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListMap { list, param, body } => {
                let (lets, vlist) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (map_def, env_args) =
                    self.lift_closure("map", std::slice::from_ref(param), body, var_map, span)?;
                Ok((
                    lets,
                    VclTerm::ListMap {
                        list: Box::new(vlist),
                        map_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListFilter { list, param, body } => {
                let (lets, vlist) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (pred_def, env_args) =
                    self.lift_closure("filter", std::slice::from_ref(param), body, var_map, span)?;
                Ok((
                    lets,
                    VclTerm::ListFilter {
                        list: Box::new(vlist),
                        pred_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                let (mut lets, vlist) =
                    self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (il, vinit) = self.lower_expr_effects(init, var_map, mut_locals, ret_ctx)?;
                lets.extend(il);
                let (step_def, env_args) = self.lift_closure(
                    "fold",
                    &[acc_param.clone(), elem_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok((
                    lets,
                    VclTerm::ListFold {
                        coll: Box::new(vlist),
                        init: Box::new(vinit),
                        step_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapLen(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapLen { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapContains { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapGet { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapGet {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                let (vl, v) = self.lower_expr_effects(val, var_map, mut_locals, ret_ctx)?;
                lets.extend(vl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(m),
                            key: Box::new(k),
                            val: Box::new(v),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapRemove { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapRemove {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapKeys(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapKeys { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapValues(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapValues { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                let (lets, vmap) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (map_def, env_args) = self.lift_closure(
                    "map_values",
                    &[key_param.clone(), val_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok((
                    lets,
                    VclTerm::MapMapValues {
                        map: Box::new(vmap),
                        map_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesLen(bytes) => {
                let (lets, vb) = self.lower_expr_effects(bytes, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesLen {
                            bytes: Box::new(vb),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesIsEmpty(bytes) => {
                let (lets, vb) = self.lower_expr_effects(bytes, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesIsEmpty {
                            bytes: Box::new(vb),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesGet { bytes, index } => {
                let (mut lets, vb) =
                    self.lower_expr_effects(bytes, var_map, mut_locals, ret_ctx)?;
                let (il, vi) = self.lower_expr_effects(index, var_map, mut_locals, ret_ctx)?;
                lets.extend(il);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesGet {
                            bytes: Box::new(vb),
                            index: Box::new(vi),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesSlice { bytes, start, end } => {
                let (mut lets, vb) =
                    self.lower_expr_effects(bytes, var_map, mut_locals, ret_ctx)?;
                let (sl, vs) = self.lower_expr_effects(start, var_map, mut_locals, ret_ctx)?;
                lets.extend(sl);
                let (el, ve) = self.lower_expr_effects(end, var_map, mut_locals, ret_ctx)?;
                lets.extend(el);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesSlice {
                            bytes: Box::new(vb),
                            start: Box::new(vs),
                            end: Box::new(ve),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesToList(bytes) => {
                let (lets, vb) = self.lower_expr_effects(bytes, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesToList {
                            bytes: Box::new(vb),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::BytesFromList(list) => {
                let (lets, vl) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::BytesFromList { list: Box::new(vl) },
                        origin,
                    },
                ))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_quantifier(
        &mut self,
        kind: QuantifierKind,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        coll: &SirExpr,
        body: &SirExpr,
        span: Span,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        let (lets, vcoll) = self.lower_expr_effects(coll, var_map, mut_locals, ret_ctx)?;
        let term =
            self.lower_quantifier_with_vcoll(kind, pattern, elem_ty, vcoll, body, span, var_map)?;
        Ok((lets, term))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_quantifier_with_vcoll(
        &mut self,
        kind: QuantifierKind,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        vcoll: VclTerm,
        body: &SirExpr,
        span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    ) -> Result<VclTerm, LowerError> {
        if expr_may_return(body) {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason: "`return` inside a quantifier body is not allowed".to_string(),
                span: body.span,
            });
        }
        let origin = span_to_origin(self.sm, span);

        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &pat_bound, &[], &mut free_locals);

        let mut env_args = Vec::with_capacity(free_locals.len());
        let mut vcl_params = Vec::with_capacity(free_locals.len() + 2);
        let mut inner_map = BTreeMap::new();

        for lid in free_locals {
            let (outer_vid, vty) = var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: origin.clone(),
            });
            let cap_vid = self.alloc_var(span)?;
            inner_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let acc_vid = self.alloc_var(span)?;
        let elem_vid = self.alloc_var(span)?;
        let vcl_elem_ty = lower_val_type(elem_ty);
        vcl_params.push((acc_vid, "acc".to_string(), VclType::Bool));
        vcl_params.push((elem_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut inner_map)?;
        let empty_muts = BTreeSet::new();
        let prev_site_id = std::mem::replace(&mut self.next_checked_site_id, 0);
        let pred_res = self.lower_expr_effects(body, &mut inner_map, &empty_muts, None);
        self.next_checked_site_id = prev_site_id;
        let (p_lets, p_term) = pred_res?;
        let vpred = wrap_lets(p_lets, p_term);
        let unpacked_pred = VclTerm::Match {
            scrutinee: Box::new(VclTerm::var(elem_vid)),
            arms: vec![VclMatchArm {
                pattern: vpat,
                guard: None,
                body: vpred,
            }],
            origin: origin.clone(),
        };

        let (init_bool, step_body) = match kind {
            QuantifierKind::Forall => (
                true,
                VclTerm::and_short_circuit(VclTerm::var(acc_vid), unpacked_pred, origin.clone()),
            ),
            QuantifierKind::Exists => (
                false,
                VclTerm::or_short_circuit(VclTerm::var(acc_vid), unpacked_pred, origin.clone()),
            ),
        };

        let step_def = self.alloc_def(span)?;
        self.lifted_defs.push(VclDef {
            id: step_def,
            name: format!("{}$quant${}", self.lifted_prefix, step_def.0),
            version: None,
            params: vcl_params,
            ret_ty: VclType::Bool,
            requires: None,
            body: step_body,
            origin: origin.clone(),
        });

        Ok(VclTerm::ListFold {
            coll: Box::new(vcoll),
            init: Box::new(VclTerm::bool_lit(init_bool)),
            step_def,
            env_args,
            origin,
        })
    }

    /// Evaluate a subexpression `expr` and pass its resulting value term and updated `var_map`
    /// to `build_cont`.
    /// - Fast path (`!expr_may_return(expr)`): emits zero `Step` wrappers (identical to `lower_expr_effects`).
    /// - Diverging path (`expr.diverges`): skips dead continuation `build_cont` completely.
    /// - Partial-return path (`expr_may_return(expr) && !expr.diverges`): lowers `expr` to
    ///   `Step<ret_ctx.vcl_ret_ty, Payload>` and dispatches `Return` vs `Continue`.
    #[allow(clippy::too_many_arguments)]
    fn eval_subexpr_and_then<F>(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        target: StepTarget<'_>,
        build_cont: F,
    ) -> Result<VclTerm, LowerError>
    where
        F: FnOnce(
            &mut Self,
            VclTerm,
            &BTreeMap<LocalId, (VarId, VclType)>,
        ) -> Result<VclTerm, LowerError>,
    {
        if !expr_may_return(expr) {
            let mut next_map = var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(expr, &mut next_map, mut_locals, Some(ret_ctx))?;
            let cont = build_cont(self, term, &next_map)?;
            return Ok(wrap_lets(lets, cont));
        }

        if expr.diverges {
            return match target {
                StepTarget::FnTail => self.lower_expr_fn_tail(expr, var_map, mut_locals, ret_ctx),
                StepTarget::Step(outer_state_ty) => self.lower_value_to_step(
                    expr,
                    outer_state_ty,
                    &[],
                    var_map,
                    mut_locals,
                    ret_ctx,
                ),
            };
        }

        let val_ty = expr
            .ty
            .as_ref()
            .map(lower_val_type)
            .unwrap_or(VclType::Unit);
        let mut assigned = BTreeSet::new();
        collect_assigned_locals_expr(expr, mut_locals, &mut assigned);
        let step_state_vars: Vec<LocalId> = assigned.into_iter().collect();

        let step_term = self.lower_value_to_step(
            expr,
            &val_ty,
            &step_state_vars,
            var_map,
            mut_locals,
            ret_ctx,
        )?;

        let origin = span_to_origin(self.sm, expr.span);
        let ret_vid = self.alloc_var(expr.span)?;
        let ret_arm_body = match target {
            StepTarget::FnTail => VclTerm::var(ret_vid),
            StepTarget::Step(outer_state_ty) => VclTerm::StepReturn {
                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                state_ty: outer_state_ty.clone(),
                value: Box::new(VclTerm::var(ret_vid)),
                origin: origin.clone(),
            },
        };

        let payload_vid = self.alloc_var(expr.span)?;
        let cont_body = if step_state_vars.is_empty() {
            build_cont(
                self,
                VclTerm::Var {
                    id: payload_vid,
                    origin: origin.clone(),
                },
                var_map,
            )?
        } else {
            let mut cont_map = var_map.clone();
            let mut unpack_lets = Vec::with_capacity(1 + step_state_vars.len());
            let val_vid = self.alloc_var(expr.span)?;
            unpack_lets.push(PendingLet {
                var: val_vid,
                ty: val_ty,
                val: VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(payload_vid)),
                    index: 0,
                    origin: origin.clone(),
                },
                origin: origin.clone(),
            });
            for (idx, &lid) in step_state_vars.iter().enumerate() {
                let (_, vty) = var_map[&lid].clone();
                let sv_vid = self.alloc_var(expr.span)?;
                unpack_lets.push(PendingLet {
                    var: sv_vid,
                    ty: vty.clone(),
                    val: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::var(payload_vid)),
                        index: 1 + idx,
                        origin: origin.clone(),
                    },
                    origin: origin.clone(),
                });
                cont_map.insert(lid, (sv_vid, vty));
            }
            let inner = build_cont(
                self,
                VclTerm::Var {
                    id: val_vid,
                    origin: origin.clone(),
                },
                &cont_map,
            )?;
            wrap_lets(unpack_lets, inner)
        };

        Ok(VclTerm::Match {
            scrutinee: Box::new(step_term),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_vid))),
                    guard: None,
                    body: ret_arm_body,
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(payload_vid))),
                    guard: None,
                    body: cont_body,
                },
            ],
            origin,
        })
    }

    /// Strictly evaluate a sequence of subexpressions left-to-right iteratively (O(1) Rust stack
    /// depth, O(n) single pass), preserving eager evaluation of earlier operands before any later
    /// operand that may early-return.
    #[allow(clippy::too_many_arguments)]
    fn eval_subexpr_list_and_then<F>(
        &mut self,
        exprs: &[&SirExpr],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        target: StepTarget<'_>,
        build_cont: F,
    ) -> Result<VclTerm, LowerError>
    where
        F: FnOnce(
            &mut Self,
            Vec<VclTerm>,
            &BTreeMap<LocalId, (VarId, VclType)>,
        ) -> Result<VclTerm, LowerError>,
    {
        let last_ret_idx = exprs.iter().rposition(|e| expr_may_return(e));
        let mut cur_map = var_map.clone();
        let mut vals = Vec::with_capacity(exprs.len());
        let mut frames: Vec<EvalListFrame> = Vec::new();
        let mut diverged: Option<VclTerm> = None;

        for (idx, expr) in exprs.iter().enumerate() {
            if !expr_may_return(expr) {
                let (mut lets, term) =
                    self.lower_expr_effects(expr, &mut cur_map, mut_locals, Some(ret_ctx))?;
                let val_term = if last_ret_idx.is_some_and(|last| idx < last)
                    && !matches!(term, VclTerm::Lit { .. } | VclTerm::Var { .. })
                {
                    let tmp_vid = self.alloc_var(expr.span)?;
                    let tmp_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let expr_origin = span_to_origin(self.sm, expr.span);
                    lets.push(PendingLet {
                        var: tmp_vid,
                        ty: tmp_ty,
                        val: term,
                        origin: expr_origin.clone(),
                    });
                    VclTerm::Var {
                        id: tmp_vid,
                        origin: expr_origin,
                    }
                } else {
                    term
                };
                if !lets.is_empty() {
                    frames.push(EvalListFrame::Lets(lets));
                }
                vals.push(val_term);
                continue;
            }

            if expr.diverges {
                let term = match target {
                    StepTarget::FnTail => {
                        self.lower_expr_fn_tail(expr, &cur_map, mut_locals, ret_ctx)?
                    }
                    StepTarget::Step(outer_state_ty) => self.lower_value_to_step(
                        expr,
                        outer_state_ty,
                        &[],
                        &cur_map,
                        mut_locals,
                        ret_ctx,
                    )?,
                };
                diverged = Some(term);
                break;
            }

            let val_ty = expr
                .ty
                .as_ref()
                .map(lower_val_type)
                .unwrap_or(VclType::Unit);
            let mut assigned = BTreeSet::new();
            collect_assigned_locals_expr(expr, mut_locals, &mut assigned);
            let step_state_vars: Vec<LocalId> = assigned.into_iter().collect();

            let step_term = self.lower_value_to_step(
                expr,
                &val_ty,
                &step_state_vars,
                &cur_map,
                mut_locals,
                ret_ctx,
            )?;

            let origin = span_to_origin(self.sm, expr.span);
            let ret_vid = self.alloc_var(expr.span)?;
            let payload_vid = self.alloc_var(expr.span)?;

            let (val_term, unpack_lets) = if step_state_vars.is_empty() {
                (
                    VclTerm::Var {
                        id: payload_vid,
                        origin: origin.clone(),
                    },
                    Vec::new(),
                )
            } else {
                let mut unpack_lets = Vec::with_capacity(1 + step_state_vars.len());
                let val_vid = self.alloc_var(expr.span)?;
                unpack_lets.push(PendingLet {
                    var: val_vid,
                    ty: val_ty,
                    val: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::var(payload_vid)),
                        index: 0,
                        origin: origin.clone(),
                    },
                    origin: origin.clone(),
                });
                for (s_idx, &lid) in step_state_vars.iter().enumerate() {
                    let (_, vty) = cur_map[&lid].clone();
                    let sv_vid = self.alloc_var(expr.span)?;
                    unpack_lets.push(PendingLet {
                        var: sv_vid,
                        ty: vty.clone(),
                        val: VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::var(payload_vid)),
                            index: 1 + s_idx,
                            origin: origin.clone(),
                        },
                        origin: origin.clone(),
                    });
                    cur_map.insert(lid, (sv_vid, vty));
                }
                (
                    VclTerm::Var {
                        id: val_vid,
                        origin: origin.clone(),
                    },
                    unpack_lets,
                )
            };

            vals.push(val_term);
            frames.push(EvalListFrame::StepMatch {
                step_term,
                ret_vid,
                payload_vid,
                unpack_lets,
                origin,
            });
        }

        let acc = match diverged {
            Some(term) => term,
            None => build_cont(self, vals, &cur_map)?,
        };
        Ok(unwind_eval_list_frames(frames, acc, ret_ctx, &target))
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_call_args_and_then<F>(
        &mut self,
        args: &[TypedCallArg],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        target: StepTarget<'_>,
        build_cont: F,
    ) -> Result<VclTerm, LowerError>
    where
        F: FnOnce(
            &mut Self,
            Vec<VclTerm>,
            Vec<(LocalId, VclType)>,
            &BTreeMap<LocalId, (VarId, VclType)>,
        ) -> Result<VclTerm, LowerError>,
    {
        let last_ret_idx = args
            .iter()
            .rposition(|a| !a.is_inout && expr_may_return(&a.expr));
        let mut cur_map = var_map.clone();
        let mut acc_vals = Vec::with_capacity(args.len());
        let mut acc_inouts = Vec::new();
        let mut frames: Vec<EvalListFrame> = Vec::new();
        let mut diverged: Option<VclTerm> = None;

        for (idx, arg) in args.iter().enumerate() {
            if arg.is_inout {
                let TypedExprKind::Local { id, .. } = &arg.expr.kind else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`inout` argument must be a local variable".to_string(),
                        span: arg.span,
                    });
                };
                let (vid, vty) = cur_map[id].clone();
                acc_vals.push(VclTerm::Var {
                    id: vid,
                    origin: span_to_origin(self.sm, arg.expr.span),
                });
                acc_inouts.push((*id, vty));
                continue;
            }

            let expr = &arg.expr;
            if !expr_may_return(expr) {
                let (mut lets, term) =
                    self.lower_expr_effects(expr, &mut cur_map, mut_locals, Some(ret_ctx))?;
                let val_term = if last_ret_idx.is_some_and(|last| idx < last)
                    && !matches!(term, VclTerm::Lit { .. } | VclTerm::Var { .. })
                {
                    let tmp_vid = self.alloc_var(expr.span)?;
                    let tmp_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let expr_origin = span_to_origin(self.sm, expr.span);
                    lets.push(PendingLet {
                        var: tmp_vid,
                        ty: tmp_ty,
                        val: term,
                        origin: expr_origin.clone(),
                    });
                    VclTerm::Var {
                        id: tmp_vid,
                        origin: expr_origin,
                    }
                } else {
                    term
                };
                if !lets.is_empty() {
                    frames.push(EvalListFrame::Lets(lets));
                }
                acc_vals.push(val_term);
                continue;
            }

            if expr.diverges {
                let term = match target {
                    StepTarget::FnTail => {
                        self.lower_expr_fn_tail(expr, &cur_map, mut_locals, ret_ctx)?
                    }
                    StepTarget::Step(outer_state_ty) => self.lower_value_to_step(
                        expr,
                        outer_state_ty,
                        &[],
                        &cur_map,
                        mut_locals,
                        ret_ctx,
                    )?,
                };
                diverged = Some(term);
                break;
            }

            let val_ty = expr
                .ty
                .as_ref()
                .map(lower_val_type)
                .unwrap_or(VclType::Unit);
            let mut assigned = BTreeSet::new();
            collect_assigned_locals_expr(expr, mut_locals, &mut assigned);
            let step_state_vars: Vec<LocalId> = assigned.into_iter().collect();

            let step_term = self.lower_value_to_step(
                expr,
                &val_ty,
                &step_state_vars,
                &cur_map,
                mut_locals,
                ret_ctx,
            )?;

            let origin = span_to_origin(self.sm, expr.span);
            let ret_vid = self.alloc_var(expr.span)?;
            let payload_vid = self.alloc_var(expr.span)?;

            let (val_term, unpack_lets) = if step_state_vars.is_empty() {
                (
                    VclTerm::Var {
                        id: payload_vid,
                        origin: origin.clone(),
                    },
                    Vec::new(),
                )
            } else {
                let mut unpack_lets = Vec::with_capacity(1 + step_state_vars.len());
                let val_vid = self.alloc_var(expr.span)?;
                unpack_lets.push(PendingLet {
                    var: val_vid,
                    ty: val_ty,
                    val: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::var(payload_vid)),
                        index: 0,
                        origin: origin.clone(),
                    },
                    origin: origin.clone(),
                });
                for (s_idx, &lid) in step_state_vars.iter().enumerate() {
                    let (_, vty) = cur_map[&lid].clone();
                    let sv_vid = self.alloc_var(expr.span)?;
                    unpack_lets.push(PendingLet {
                        var: sv_vid,
                        ty: vty.clone(),
                        val: VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::var(payload_vid)),
                            index: 1 + s_idx,
                            origin: origin.clone(),
                        },
                        origin: origin.clone(),
                    });
                    cur_map.insert(lid, (sv_vid, vty));
                }
                (
                    VclTerm::Var {
                        id: val_vid,
                        origin: origin.clone(),
                    },
                    unpack_lets,
                )
            };

            acc_vals.push(val_term);
            frames.push(EvalListFrame::StepMatch {
                step_term,
                ret_vid,
                payload_vid,
                unpack_lets,
                origin,
            });
        }

        let acc = match diverged {
            Some(term) => term,
            None => build_cont(self, acc_vals, acc_inouts, &cur_map)?,
        };
        Ok(unwind_eval_list_frames(frames, acc, ret_ctx, &target))
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_step_value(
        &mut self,
        expr: &SirExpr,
        val_ty: &VclType,
        val_term: VclTerm,
        state_vars: &[LocalId],
        payload_ty: &VclType,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        let term = if *val_ty == VclType::Unit {
            self.discard_to_unit_if_needed(expr, val_term, expr.span)?
        } else {
            val_term
        };
        let payload = pack_val_step_payload(term, state_vars, var_map, origin.clone());
        Ok(VclTerm::StepContinue {
            ret_ty: ret_ctx.vcl_ret_ty.clone(),
            state_ty: payload_ty.clone(),
            state: Box::new(payload),
            origin,
        })
    }

    /// Lower an expression that may early-return into `Step<ret_ctx.vcl_ret_ty, Payload>`,
    /// where `Payload` is `val_ty` when `state_vars.is_empty()` or `(val_ty, S_1, ..., S_k)`.
    #[allow(clippy::too_many_arguments)]
    fn lower_value_to_step(
        &mut self,
        expr: &SirExpr,
        val_ty: &VclType,
        state_vars: &[LocalId],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let payload_ty = make_val_step_payload_type(val_ty, state_vars, var_map);
        let origin = span_to_origin(self.sm, expr.span);

        if !expr_may_return(expr) {
            let mut next_map = var_map.clone();
            let (lets, val_term) =
                self.lower_expr_effects(expr, &mut next_map, mut_locals, Some(ret_ctx))?;
            let step = self.finish_step_value(
                expr,
                val_ty,
                val_term,
                state_vars,
                &payload_ty,
                &next_map,
                ret_ctx,
            )?;
            return Ok(wrap_lets(lets, step));
        }

        match &expr.kind {
            TypedExprKind::Return { value } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |_, val_term, next_map| {
                    let packed =
                        pack_return_value(val_term, next_map, Some(ret_ctx), origin.clone());
                    Ok(VclTerm::StepReturn {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: payload_ty.clone(),
                        value: Box::new(packed),
                        origin,
                    })
                },
            ),
            TypedExprKind::Block { stmts, tail } => self.lower_block_to_step(
                stmts,
                tail.as_deref(),
                expr.span,
                val_ty,
                state_vars,
                &payload_ty,
                var_map,
                mut_locals,
                ret_ctx,
            ),
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if else_branch.is_none() && *val_ty != VclType::Unit {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`if` without `else` in value position".to_string(),
                        span: expr.span,
                    });
                }
                self.eval_subexpr_and_then(
                    cond,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vcond, cond_map| {
                        let vt = this.lower_value_to_step(
                            then_branch,
                            val_ty,
                            state_vars,
                            cond_map,
                            mut_locals,
                            ret_ctx,
                        )?;
                        let ve = match else_branch {
                            Some(eb) => this.lower_value_to_step(
                                eb, val_ty, state_vars, cond_map, mut_locals, ret_ctx,
                            )?,
                            None => {
                                let payload = pack_val_step_payload(
                                    VclTerm::Lit {
                                        value: VclValue::Unit,
                                        origin: origin.clone(),
                                    },
                                    state_vars,
                                    cond_map,
                                    origin.clone(),
                                );
                                VclTerm::StepContinue {
                                    ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                    state_ty: payload_ty.clone(),
                                    state: Box::new(payload),
                                    origin: origin.clone(),
                                }
                            }
                        };
                        Ok(VclTerm::If {
                            cond: Box::new(vcond),
                            then_branch: Box::new(vt),
                            else_branch: Box::new(ve),
                            origin,
                        })
                    },
                )
            }
            TypedExprKind::Match { scrutinee, arms } => self.eval_subexpr_and_then(
                scrutinee,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, vscrut, s_map| {
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = s_map.clone();
                        let vpat = this.lower_pattern(&arm.pattern, &mut arm_map)?;
                        let vguard = match &arm.guard {
                            Some(g) => Some(this.lower_match_guard(
                                g,
                                &arm_map,
                                mut_locals,
                                Some(ret_ctx),
                            )?),
                            None => None,
                        };
                        let vbody = this.lower_value_to_step(
                            &arm.body, val_ty, state_vars, &arm_map, mut_locals, ret_ctx,
                        )?;
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body: vbody,
                        });
                    }
                    Ok(VclTerm::Match {
                        scrutinee: Box::new(vscrut),
                        arms: varms,
                        origin,
                    })
                },
            ),
            TypedExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                lhs,
                rhs,
            } => self.eval_subexpr_and_then(
                lhs,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, vl, l_map| {
                    let rhs_step = this
                        .lower_value_to_step(rhs, val_ty, state_vars, l_map, mut_locals, ret_ctx)?;
                    let short_val = if *val_ty == VclType::Unit {
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        }
                    } else {
                        VclTerm::bool_lit(*op == BinOp::Or)
                    };
                    let short_payload =
                        pack_val_step_payload(short_val, state_vars, l_map, origin.clone());
                    let short_step = VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: payload_ty.clone(),
                        state: Box::new(short_payload),
                        origin: origin.clone(),
                    };
                    if *op == BinOp::And {
                        Ok(VclTerm::If {
                            cond: Box::new(vl),
                            then_branch: Box::new(rhs_step),
                            else_branch: Box::new(short_step),
                            origin,
                        })
                    } else {
                        Ok(VclTerm::If {
                            cond: Box::new(vl),
                            then_branch: Box::new(short_step),
                            else_branch: Box::new(rhs_step),
                            origin,
                        })
                    }
                },
            ),
            TypedExprKind::Binary { op, lhs, rhs } => self.eval_subexpr_list_and_then(
                &[lhs.as_ref(), rhs.as_ref()],
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, vals, next_map| {
                    let mut it = vals.into_iter();
                    let l = it.next().unwrap();
                    let r = it.next().unwrap();
                    let term = if *op == BinOp::Concat {
                        VclTerm::Container {
                            op: VclContainerOp::ListConcat {
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                            },
                            origin: origin.clone(),
                        }
                    } else {
                        let vop = match op {
                            BinOp::Add => VclBinOp::Add,
                            BinOp::Sub => VclBinOp::Sub,
                            BinOp::Mul => VclBinOp::Mul,
                            BinOp::Div => VclBinOp::Div,
                            BinOp::Mod => VclBinOp::Mod,
                            BinOp::Eq => VclBinOp::Eq,
                            BinOp::Ne => VclBinOp::Ne,
                            BinOp::Lt => VclBinOp::Lt,
                            BinOp::Le => VclBinOp::Le,
                            BinOp::Gt => VclBinOp::Gt,
                            BinOp::Ge => VclBinOp::Ge,
                            BinOp::And | BinOp::Or | BinOp::Concat => unreachable!(),
                        };
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            origin: origin.clone(),
                        }
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::Unary { op, expr: inner } => {
                let vop = match op {
                    UnaryOp::Neg => VclUnaryOp::Neg,
                    UnaryOp::Not => VclUnaryOp::Not,
                };
                self.eval_subexpr_and_then(
                    inner,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, v, next_map| {
                        let term = VclTerm::Unary {
                            op: vop,
                            expr: Box::new(v),
                            origin: origin.clone(),
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                )
            }
            TypedExprKind::TupleLit(items) => {
                let refs: Vec<&SirExpr> = items.iter().collect();
                self.eval_subexpr_list_and_then(
                    &refs,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vitems, next_map| {
                        let term = if vitems.is_empty() {
                            VclTerm::Lit {
                                value: VclValue::Unit,
                                origin: origin.clone(),
                            }
                        } else {
                            VclTerm::TupleLit {
                                items: vitems,
                                origin: origin.clone(),
                            }
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                )
            }
            TypedExprKind::TupleProj { tuple, index } => self.eval_subexpr_and_then(
                tuple,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, t, next_map| {
                    let term = VclTerm::TupleProj {
                        tuple: Box::new(t),
                        index: *index,
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::OptionSome { elem_ty, value } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, v, next_map| {
                    let term = VclTerm::SomeLit {
                        elem_ty: lower_val_type(elem_ty),
                        value: Box::new(v),
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::ListLit { elem_ty, items } => {
                let refs: Vec<&SirExpr> = items.iter().collect();
                self.eval_subexpr_list_and_then(
                    &refs,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vitems, next_map| {
                        let term = VclTerm::ListLit {
                            elem_ty: lower_val_type(elem_ty),
                            items: vitems,
                            origin: origin.clone(),
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                )
            }
            TypedExprKind::MapLit {
                key_ty,
                val_ty: map_val_ty,
                entries,
            } => {
                let mut refs = Vec::with_capacity(entries.len() * 2);
                for (k, v) in entries {
                    refs.push(k);
                    refs.push(v);
                }
                self.eval_subexpr_list_and_then(
                    &refs,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, flat_vals, next_map| {
                        let mut ventries = Vec::with_capacity(entries.len());
                        let mut it = flat_vals.into_iter();
                        while let (Some(k), Some(v)) = (it.next(), it.next()) {
                            ventries.push((k, v));
                        }
                        let term = VclTerm::MapLit {
                            key_ty: lower_val_type(key_ty),
                            val_ty: lower_val_type(map_val_ty),
                            entries: ventries,
                            origin: origin.clone(),
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                )
            }
            TypedExprKind::StructLit { id, fields } => {
                let refs: Vec<&SirExpr> = fields.iter().collect();
                self.eval_subexpr_list_and_then(
                    &refs,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vfields, next_map| {
                        let term = VclTerm::StructLit {
                            id: StructId(id.0),
                            fields: vfields,
                            origin: origin.clone(),
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                )
            }
            TypedExprKind::FieldProj {
                base, field_idx, ..
            } => self.eval_subexpr_and_then(
                base,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, b, next_map| {
                    let term = VclTerm::FieldProj {
                        base: Box::new(b),
                        field_idx: *field_idx,
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::EnumLit {
                id,
                variant_idx,
                payload: Some(p),
            } => self.eval_subexpr_and_then(
                p,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, pv, next_map| {
                    let term = VclTerm::EnumLit {
                        id: EnumId(id.0),
                        variant_idx: *variant_idx,
                        payload: Some(Box::new(pv)),
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::Call {
                target,
                callee_name,
                args,
                ..
            } => self.eval_call_args_and_then(
                args,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, vargs, inout_targets, next_map| match target {
                    CallTarget::Function(fid) => {
                        let callee_fn = this
                            .module
                            .function(*fid)
                            .expect("called FnId must exist in SirModule");
                        let call_term = VclTerm::Call {
                            callee: DefId(fid.0),
                            args: vargs,
                            origin: origin.clone(),
                        };
                        if fn_has_inout(callee_fn) {
                            let mut call_map = next_map.clone();
                            let mut lets = Vec::new();
                            let call_res_ty = lowered_fn_ret_type(callee_fn);
                            let call_res_vid = this.alloc_var(expr.span)?;
                            lets.push(PendingLet {
                                var: call_res_vid,
                                ty: call_res_ty,
                                val: call_term,
                                origin: origin.clone(),
                            });
                            for (idx, (lid, vty)) in inout_targets.into_iter().enumerate() {
                                let out_vid = this.alloc_var(expr.span)?;
                                lets.push(PendingLet {
                                    var: out_vid,
                                    ty: vty.clone(),
                                    val: VclTerm::TupleProj {
                                        tuple: Box::new(VclTerm::var(call_res_vid)),
                                        index: 1 + idx,
                                        origin: origin.clone(),
                                    },
                                    origin: origin.clone(),
                                });
                                call_map.insert(lid, (out_vid, vty));
                            }
                            let ret_proj = VclTerm::TupleProj {
                                tuple: Box::new(VclTerm::var(call_res_vid)),
                                index: 0,
                                origin: origin.clone(),
                            };
                            let step = this.finish_step_value(
                                expr,
                                val_ty,
                                ret_proj,
                                state_vars,
                                &payload_ty,
                                &call_map,
                                ret_ctx,
                            )?;
                            Ok(wrap_lets(lets, step))
                        } else {
                            this.finish_step_value(
                                expr,
                                val_ty,
                                call_term,
                                state_vars,
                                &payload_ty,
                                next_map,
                                ret_ctx,
                            )
                        }
                    }
                    CallTarget::Contract(cid) => {
                        if let Some((subst_cid, subst_mode)) = this.contract_call_subst
                            && *cid == subst_cid
                        {
                            let call_term = Self::build_substituted_contract_call(
                                subst_mode,
                                vargs,
                                origin.clone(),
                            );
                            this.finish_step_value(
                                expr,
                                val_ty,
                                call_term,
                                state_vars,
                                &payload_ty,
                                next_map,
                                ret_ctx,
                            )
                        } else {
                            Err(LowerError::AbstractContractInTerm {
                                callee: callee_name.clone(),
                                span: expr.span,
                            })
                        }
                    }
                },
            ),
            TypedExprKind::ContainerOp(cop) => match cop {
                TypedContainerOp::ListLen(a)
                | TypedContainerOp::ListIsEmpty(a)
                | TypedContainerOp::ListSumInt(a)
                | TypedContainerOp::MapLen(a)
                | TypedContainerOp::MapKeys(a)
                | TypedContainerOp::MapValues(a)
                | TypedContainerOp::BytesLen(a)
                | TypedContainerOp::BytesIsEmpty(a)
                | TypedContainerOp::BytesToList(a)
                | TypedContainerOp::BytesFromList(a) => self.eval_subexpr_and_then(
                    a,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, va, next_map| {
                        let term = match cop {
                            TypedContainerOp::ListLen(_) => VclTerm::Container {
                                op: VclContainerOp::ListLen { list: Box::new(va) },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::ListIsEmpty(_) => VclTerm::Binary {
                                op: VclBinOp::Eq,
                                lhs: Box::new(VclTerm::Container {
                                    op: VclContainerOp::ListLen { list: Box::new(va) },
                                    origin: origin.clone(),
                                }),
                                rhs: Box::new(VclTerm::int_lit(0)),
                                origin: origin.clone(),
                            },
                            TypedContainerOp::ListSumInt(_) => VclTerm::Container {
                                op: VclContainerOp::ListSumInt { list: Box::new(va) },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::MapLen(_) => VclTerm::Container {
                                op: VclContainerOp::MapLen { map: Box::new(va) },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::MapKeys(_) => VclTerm::Container {
                                op: VclContainerOp::MapKeys { map: Box::new(va) },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::MapValues(_) => VclTerm::Container {
                                op: VclContainerOp::MapValues { map: Box::new(va) },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::BytesLen(_) => VclTerm::Container {
                                op: VclContainerOp::BytesLen {
                                    bytes: Box::new(va),
                                },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::BytesIsEmpty(_) => VclTerm::Container {
                                op: VclContainerOp::BytesIsEmpty {
                                    bytes: Box::new(va),
                                },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::BytesToList(_) => VclTerm::Container {
                                op: VclContainerOp::BytesToList {
                                    bytes: Box::new(va),
                                },
                                origin: origin.clone(),
                            },
                            TypedContainerOp::BytesFromList(_) => VclTerm::Container {
                                op: VclContainerOp::BytesFromList { list: Box::new(va) },
                                origin: origin.clone(),
                            },
                            _ => unreachable!(),
                        };
                        this.finish_step_value(
                            expr,
                            val_ty,
                            term,
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
                TypedContainerOp::ListGet { list: a, index: b }
                | TypedContainerOp::ListContains { list: a, elem: b }
                | TypedContainerOp::ListPush { list: a, elem: b }
                | TypedContainerOp::MapContains { map: a, key: b }
                | TypedContainerOp::MapGet { map: a, key: b }
                | TypedContainerOp::MapRemove { map: a, key: b }
                | TypedContainerOp::BytesGet { bytes: a, index: b } => self
                    .eval_subexpr_list_and_then(
                        &[a.as_ref(), b.as_ref()],
                        var_map,
                        mut_locals,
                        ret_ctx,
                        StepTarget::Step(&payload_ty),
                        |this, vals, next_map| {
                            let mut it = vals.into_iter();
                            let va = it.next().unwrap();
                            let vb = it.next().unwrap();
                            let op = match cop {
                                TypedContainerOp::ListGet { .. } => VclContainerOp::ListGet {
                                    list: Box::new(va),
                                    index: Box::new(vb),
                                },
                                TypedContainerOp::ListContains { .. } => {
                                    VclContainerOp::ListContains {
                                        list: Box::new(va),
                                        elem: Box::new(vb),
                                    }
                                }
                                TypedContainerOp::ListPush { .. } => VclContainerOp::ListPush {
                                    list: Box::new(va),
                                    elem: Box::new(vb),
                                },
                                TypedContainerOp::MapContains { .. } => {
                                    VclContainerOp::MapContains {
                                        map: Box::new(va),
                                        key: Box::new(vb),
                                    }
                                }
                                TypedContainerOp::MapGet { .. } => VclContainerOp::MapGet {
                                    map: Box::new(va),
                                    key: Box::new(vb),
                                },
                                TypedContainerOp::MapRemove { .. } => VclContainerOp::MapRemove {
                                    map: Box::new(va),
                                    key: Box::new(vb),
                                },
                                TypedContainerOp::BytesGet { .. } => VclContainerOp::BytesGet {
                                    bytes: Box::new(va),
                                    index: Box::new(vb),
                                },
                                _ => unreachable!(),
                            };
                            this.finish_step_value(
                                expr,
                                val_ty,
                                VclTerm::Container {
                                    op,
                                    origin: origin.clone(),
                                },
                                state_vars,
                                &payload_ty,
                                next_map,
                                ret_ctx,
                            )
                        },
                    ),
                TypedContainerOp::BytesSlice { bytes, start, end } => self
                    .eval_subexpr_list_and_then(
                        &[bytes.as_ref(), start.as_ref(), end.as_ref()],
                        var_map,
                        mut_locals,
                        ret_ctx,
                        StepTarget::Step(&payload_ty),
                        |this, vals, next_map| {
                            let mut it = vals.into_iter();
                            let vb = it.next().unwrap();
                            let vs = it.next().unwrap();
                            let ve = it.next().unwrap();
                            this.finish_step_value(
                                expr,
                                val_ty,
                                VclTerm::Container {
                                    op: VclContainerOp::BytesSlice {
                                        bytes: Box::new(vb),
                                        start: Box::new(vs),
                                        end: Box::new(ve),
                                    },
                                    origin: origin.clone(),
                                },
                                state_vars,
                                &payload_ty,
                                next_map,
                                ret_ctx,
                            )
                        },
                    ),
                TypedContainerOp::MapInsert { map, key, val } => self.eval_subexpr_list_and_then(
                    &[map.as_ref(), key.as_ref(), val.as_ref()],
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vals, next_map| {
                        let mut it = vals.into_iter();
                        let vm = it.next().unwrap();
                        let vk = it.next().unwrap();
                        let vv = it.next().unwrap();
                        this.finish_step_value(
                            expr,
                            val_ty,
                            VclTerm::Container {
                                op: VclContainerOp::MapSet {
                                    map: Box::new(vm),
                                    key: Box::new(vk),
                                    val: Box::new(vv),
                                },
                                origin: origin.clone(),
                            },
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
                TypedContainerOp::ListMap { list, param, body } => self.eval_subexpr_and_then(
                    list,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vlist, next_map| {
                        let (map_def, env_args) = this.lift_closure(
                            "map",
                            std::slice::from_ref(param),
                            body,
                            next_map,
                            expr.span,
                        )?;
                        this.finish_step_value(
                            expr,
                            val_ty,
                            VclTerm::ListMap {
                                list: Box::new(vlist),
                                map_def,
                                env_args,
                                origin: origin.clone(),
                            },
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
                TypedContainerOp::ListFilter { list, param, body } => self.eval_subexpr_and_then(
                    list,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vlist, next_map| {
                        let (pred_def, env_args) = this.lift_closure(
                            "filter",
                            std::slice::from_ref(param),
                            body,
                            next_map,
                            expr.span,
                        )?;
                        this.finish_step_value(
                            expr,
                            val_ty,
                            VclTerm::ListFilter {
                                list: Box::new(vlist),
                                pred_def,
                                env_args,
                                origin: origin.clone(),
                            },
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
                TypedContainerOp::ListFold {
                    list,
                    init,
                    acc_param,
                    elem_param,
                    body,
                } => self.eval_subexpr_list_and_then(
                    &[list.as_ref(), init.as_ref()],
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vals, next_map| {
                        let mut it = vals.into_iter();
                        let vlist = it.next().unwrap();
                        let vinit = it.next().unwrap();
                        let (step_def, env_args) = this.lift_closure(
                            "fold",
                            &[acc_param.clone(), elem_param.clone()],
                            body,
                            next_map,
                            expr.span,
                        )?;
                        this.finish_step_value(
                            expr,
                            val_ty,
                            VclTerm::ListFold {
                                coll: Box::new(vlist),
                                init: Box::new(vinit),
                                step_def,
                                env_args,
                                origin: origin.clone(),
                            },
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
                TypedContainerOp::MapMapValues {
                    map,
                    key_param,
                    val_param,
                    body,
                } => self.eval_subexpr_and_then(
                    map,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(&payload_ty),
                    |this, vmap, next_map| {
                        let (map_def, env_args) = this.lift_closure(
                            "map_values",
                            &[key_param.clone(), val_param.clone()],
                            body,
                            next_map,
                            expr.span,
                        )?;
                        this.finish_step_value(
                            expr,
                            val_ty,
                            VclTerm::MapMapValues {
                                map: Box::new(vmap),
                                map_def,
                                env_args,
                                origin: origin.clone(),
                            },
                            state_vars,
                            &payload_ty,
                            next_map,
                            ret_ctx,
                        )
                    },
                ),
            },
            TypedExprKind::Quantifier {
                kind,
                pattern,
                elem_ty,
                coll,
                body,
            } => self.eval_subexpr_and_then(
                coll,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, vcoll, next_map| {
                    let term = this.lower_quantifier_with_vcoll(
                        *kind, pattern, elem_ty, vcoll, body, expr.span, next_map,
                    )?;
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::CheckedCheck {
                inner_ty,
                pred_id,
                expr: inner,
                ..
            } => self.eval_subexpr_and_then(
                inner,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, v, next_map| {
                    let term = VclTerm::CheckedCheck {
                        inner_ty: lower_val_type(inner_ty),
                        pred: DefId(pred_id.0),
                        expr: Box::new(v),
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::CheckedFromProved {
                inner_ty,
                pred_id,
                expr: inner,
                ..
            } => self.eval_subexpr_and_then(
                inner,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, v, next_map| {
                    let site_id = this.alloc_checked_site_id(expr.span)?;
                    let term = VclTerm::CheckedFromProved {
                        site_id,
                        inner_ty: lower_val_type(inner_ty),
                        pred: DefId(pred_id.0),
                        expr: Box::new(v),
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::CheckedValue { expr: inner, .. } => self.eval_subexpr_and_then(
                inner,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, v, next_map| {
                    let term = VclTerm::CheckedValue {
                        expr: Box::new(v),
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::IntCast {
                expr: inner,
                from_ty,
                to_ty,
                checked,
            } => self.eval_subexpr_and_then(
                inner,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(&payload_ty),
                |this, v, next_map| {
                    let term = VclTerm::IntCast {
                        expr: Box::new(v),
                        from_ty: lower_val_type(from_ty),
                        to_ty: lower_val_type(to_ty),
                        checked: *checked,
                        origin: origin.clone(),
                    };
                    this.finish_step_value(
                        expr,
                        val_ty,
                        term,
                        state_vars,
                        &payload_ty,
                        next_map,
                        ret_ctx,
                    )
                },
            ),
            TypedExprKind::IntLit(_)
            | TypedExprKind::I64Lit(_)
            | TypedExprKind::U64Lit(_)
            | TypedExprKind::U32Lit(_)
            | TypedExprKind::U8Lit(_)
            | TypedExprKind::BytesLit(_)
            | TypedExprKind::BoolLit(_)
            | TypedExprKind::Local { .. }
            | TypedExprKind::OptionNone { .. }
            | TypedExprKind::EnumLit { payload: None, .. } => {
                unreachable!("leaf expression cannot satisfy expr_may_return")
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_block_to_step(
        &mut self,
        stmts: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        val_ty: &VclType,
        state_vars: &[LocalId],
        payload_ty: &VclType,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let Some((first, rest)) = stmts.split_first() else {
            let origin = span_to_origin(self.sm, block_span);
            return match tail {
                Some(t) => {
                    self.lower_value_to_step(t, val_ty, state_vars, var_map, mut_locals, ret_ctx)
                }
                None => {
                    if *val_ty != VclType::Unit {
                        return Err(LowerError::UnsupportedImperativeControlFlow {
                            reason: "void block cannot produce non-unit value".to_string(),
                            span: block_span,
                        });
                    }
                    let payload = pack_val_step_payload(
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        },
                        state_vars,
                        var_map,
                        origin.clone(),
                    );
                    Ok(VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: payload_ty.clone(),
                        state: Box::new(payload),
                        origin,
                    })
                }
            };
        };

        match first {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                span,
                ..
            } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(payload_ty),
                |this, val_term, next_map| {
                    let mut inner_map = next_map.clone();
                    let vid = this.alloc_var(*span)?;
                    let vty = lower_val_type(ty);
                    inner_map.insert(*id, (vid, vty.clone()));
                    let mut inner_muts = mut_locals.clone();
                    if *mutable {
                        inner_muts.insert(*id);
                    }
                    let cont = this.lower_block_to_step(
                        rest,
                        tail,
                        block_span,
                        val_ty,
                        state_vars,
                        payload_ty,
                        &inner_map,
                        &inner_muts,
                        ret_ctx,
                    )?;
                    Ok(VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(this.sm, *span),
                    })
                },
            ),
            TypedStmt::Assign {
                id, value, span, ..
            } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(payload_ty),
                |this, val_term, next_map| {
                    let (_, vty) = next_map[id].clone();
                    let mut inner_map = next_map.clone();
                    let vid = this.alloc_var(*span)?;
                    inner_map.insert(*id, (vid, vty.clone()));
                    let cont = this.lower_block_to_step(
                        rest, tail, block_span, val_ty, state_vars, payload_ty, &inner_map,
                        mut_locals, ret_ctx,
                    )?;
                    Ok(VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(this.sm, *span),
                    })
                },
            ),
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                span,
            } => self.eval_subexpr_and_then(
                iter,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(payload_ty),
                |this, viter, iter_map| {
                    let f_origin = span_to_origin(this.sm, *span);
                    let (fold_term, loop_state_vars) = this.lower_for_to_fold_until_with_viter(
                        pattern, elem_ty, viter, body, *span, iter_map, mut_locals, ret_ctx,
                    )?;
                    let r_vid = this.alloc_var(*span)?;
                    let out_s_vid = this.alloc_var(*span)?;
                    let mut cont_map = iter_map.clone();
                    let cont = this.with_unpacked_state(
                        out_s_vid,
                        &loop_state_vars,
                        iter_map,
                        &mut cont_map,
                        *span,
                        f_origin.clone(),
                        |this2, cmap| {
                            this2.lower_block_to_step(
                                rest, tail, block_span, val_ty, state_vars, payload_ty, cmap,
                                mut_locals, ret_ctx,
                            )
                        },
                    )?;
                    Ok(VclTerm::Match {
                        scrutinee: Box::new(fold_term),
                        arms: vec![
                            VclMatchArm {
                                pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_vid))),
                                guard: None,
                                body: VclTerm::StepReturn {
                                    ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                    state_ty: payload_ty.clone(),
                                    value: Box::new(VclTerm::var(r_vid)),
                                    origin: f_origin.clone(),
                                },
                            },
                            VclMatchArm {
                                pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                    out_s_vid,
                                ))),
                                guard: None,
                                body: cont,
                            },
                        ],
                        origin: f_origin,
                    })
                },
            ),
            TypedStmt::Expr { expr: e, span } => {
                if let TypedExprKind::If {
                    cond,
                    then_branch,
                    else_branch: None,
                } = &e.kind
                    && then_branch.diverges
                    && !expr_may_return(cond)
                {
                    let mut cond_map = var_map.clone();
                    let (c_lets, c_term) =
                        self.lower_expr_effects(cond, &mut cond_map, mut_locals, Some(ret_ctx))?;
                    let t_term = self.lower_value_to_step(
                        then_branch,
                        val_ty,
                        state_vars,
                        &cond_map,
                        mut_locals,
                        ret_ctx,
                    )?;
                    let cont_term = self.lower_block_to_step(
                        rest, tail, block_span, val_ty, state_vars, payload_ty, &cond_map,
                        mut_locals, ret_ctx,
                    )?;
                    return Ok(wrap_lets(
                        c_lets,
                        VclTerm::If {
                            cond: Box::new(c_term),
                            then_branch: Box::new(t_term),
                            else_branch: Box::new(cont_term),
                            origin: span_to_origin(self.sm, *span),
                        },
                    ));
                }
                self.eval_subexpr_and_then(
                    e,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(payload_ty),
                    |this, e_term, next_map| {
                        let cont = this.lower_block_to_step(
                            rest, tail, block_span, val_ty, state_vars, payload_ty, next_map,
                            mut_locals, ret_ctx,
                        )?;
                        if matches!(
                            e_term,
                            VclTerm::Lit {
                                value: VclValue::Unit,
                                ..
                            }
                        ) {
                            Ok(cont)
                        } else {
                            let dummy = this.alloc_var(*span)?;
                            let e_ty = e.ty.as_ref().map(lower_val_type).unwrap_or(VclType::Unit);
                            Ok(VclTerm::Let {
                                var: dummy,
                                ty: e_ty,
                                val: Box::new(e_term),
                                body: Box::new(cont),
                                origin: span_to_origin(this.sm, *span),
                            })
                        }
                    },
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_block(
        &mut self,
        stmts: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        if !matches!(mode, BlockMode::FnTail)
            && (stmts_may_return(stmts) || tail.is_some_and(expr_may_return))
        {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason: "early `return` inside value block requires Step-mode lowering context"
                    .to_string(),
                span: block_span,
            });
        }

        let Some((first, rest)) = stmts.split_first() else {
            let origin = span_to_origin(self.sm, block_span);
            return match mode {
                BlockMode::FnTail => {
                    let rc = ret_ctx.expect("FnTail requires FnReturnCtx");
                    match tail {
                        Some(t) => self.lower_expr_fn_tail(t, var_map, mut_locals, rc),
                        None => Ok(pack_return_value(
                            VclTerm::Lit {
                                value: VclValue::Unit,
                                origin: origin.clone(),
                            },
                            var_map,
                            Some(rc),
                            origin,
                        )),
                    }
                }
                BlockMode::Value => match tail {
                    Some(t) => {
                        let mut m = var_map.clone();
                        let (lets, term) =
                            self.lower_expr_effects(t, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(lets, term))
                    }
                    None => Ok(VclTerm::Lit {
                        value: VclValue::Unit,
                        origin,
                    }),
                },
                BlockMode::ValueExport(export_vars) => match tail {
                    Some(t) => {
                        let mut m = var_map.clone();
                        let (lets, term) =
                            self.lower_expr_effects(t, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(
                            lets,
                            pack_value_and_vars(term, export_vars, &m, origin),
                        ))
                    }
                    None => Ok(pack_value_and_vars(
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        },
                        export_vars,
                        var_map,
                        origin,
                    )),
                },
            };
        };

        match first {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                span,
                ..
            } => {
                if let Some(rc) = ret_ctx
                    && matches!(mode, BlockMode::FnTail)
                {
                    return self.eval_subexpr_and_then(
                        value,
                        var_map,
                        mut_locals,
                        rc,
                        StepTarget::FnTail,
                        |this, val_term, next_map| {
                            let mut inner_map = next_map.clone();
                            let vid = this.alloc_var(*span)?;
                            let vty = lower_val_type(ty);
                            inner_map.insert(*id, (vid, vty.clone()));
                            let mut inner_muts = mut_locals.clone();
                            if *mutable {
                                inner_muts.insert(*id);
                            }
                            let body_term = this.lower_block(
                                rest,
                                tail,
                                block_span,
                                &inner_map,
                                &inner_muts,
                                ret_ctx,
                                mode,
                            )?;
                            Ok(VclTerm::Let {
                                var: vid,
                                ty: vty,
                                val: Box::new(val_term),
                                body: Box::new(body_term),
                                origin: span_to_origin(this.sm, *span),
                            })
                        },
                    );
                }
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, ret_ctx)?;
                let vid = self.alloc_var(*span)?;
                let vty = lower_val_type(ty);
                inner_map.insert(*id, (vid, vty.clone()));
                let mut inner_muts = mut_locals.clone();
                if *mutable {
                    inner_muts.insert(*id);
                }
                let body_term = self.lower_block(
                    rest,
                    tail,
                    block_span,
                    &inner_map,
                    &inner_muts,
                    ret_ctx,
                    mode,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(body_term),
                        origin: span_to_origin(self.sm, *span),
                    },
                ))
            }
            TypedStmt::Assign {
                id, value, span, ..
            } => {
                if let Some(rc) = ret_ctx
                    && matches!(mode, BlockMode::FnTail)
                {
                    return self.eval_subexpr_and_then(
                        value,
                        var_map,
                        mut_locals,
                        rc,
                        StepTarget::FnTail,
                        |this, val_term, next_map| {
                            let (_, vty) = next_map[id].clone();
                            let mut inner_map = next_map.clone();
                            let vid = this.alloc_var(*span)?;
                            inner_map.insert(*id, (vid, vty.clone()));
                            let body_term = this.lower_block(
                                rest, tail, block_span, &inner_map, mut_locals, ret_ctx, mode,
                            )?;
                            Ok(VclTerm::Let {
                                var: vid,
                                ty: vty,
                                val: Box::new(val_term),
                                body: Box::new(body_term),
                                origin: span_to_origin(this.sm, *span),
                            })
                        },
                    );
                }
                let (_, vty) = var_map[id].clone();
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, ret_ctx)?;
                let vid = self.alloc_var(*span)?;
                inner_map.insert(*id, (vid, vty.clone()));
                let body_term = self.lower_block(
                    rest, tail, block_span, &inner_map, mut_locals, ret_ctx, mode,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(body_term),
                        origin: span_to_origin(self.sm, *span),
                    },
                ))
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                span,
            } => {
                let Some(rc) = ret_ctx else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`for` loop is only supported inside a function body".to_string(),
                        span: *span,
                    });
                };
                self.lower_for_stmt(
                    pattern, elem_ty, iter, body, *span, rest, tail, block_span, var_map,
                    mut_locals, rc, mode,
                )
            }
            TypedStmt::Expr { expr: e, span } => {
                if e.diverges {
                    return if let Some(rc) = ret_ctx {
                        self.lower_expr_fn_tail(e, var_map, mut_locals, rc)
                    } else {
                        Err(LowerError::UnsupportedImperativeControlFlow {
                            reason: "diverging expression statement outside function body"
                                .to_string(),
                            span: *span,
                        })
                    };
                }
                if let TypedExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } = &e.kind
                    && then_branch.diverges
                    && else_branch.is_none()
                    && !expr_may_return(cond)
                    && let Some(rc) = ret_ctx
                {
                    let mut cond_map = var_map.clone();
                    let (c_lets, c_term) =
                        self.lower_expr_effects(cond, &mut cond_map, mut_locals, Some(rc))?;
                    let t_term = self.lower_expr_fn_tail(then_branch, &cond_map, mut_locals, rc)?;
                    let cont_term = self.lower_block(
                        rest,
                        tail,
                        block_span,
                        &cond_map,
                        mut_locals,
                        Some(rc),
                        mode,
                    )?;
                    return Ok(wrap_lets(
                        c_lets,
                        VclTerm::If {
                            cond: Box::new(c_term),
                            then_branch: Box::new(t_term),
                            else_branch: Box::new(cont_term),
                            origin: span_to_origin(self.sm, *span),
                        },
                    ));
                }

                // Handle statement `if`, `match`, or `block` that mutates outer `let mut`/`inout` locals or early-returns!
                if matches!(
                    e.kind,
                    TypedExprKind::If { .. }
                        | TypedExprKind::Match { .. }
                        | TypedExprKind::Block { .. }
                ) && let Some(rc) = ret_ctx
                    && matches!(mode, BlockMode::FnTail)
                {
                    return self.lower_branching_stmt_via_step(
                        e, *span, rest, tail, block_span, var_map, mut_locals, rc, mode,
                    );
                }

                if let Some(rc) = ret_ctx
                    && matches!(mode, BlockMode::FnTail)
                {
                    return self.eval_subexpr_and_then(
                        e,
                        var_map,
                        mut_locals,
                        rc,
                        StepTarget::FnTail,
                        |this, e_term, next_map| {
                            let cont = this.lower_block(
                                rest, tail, block_span, next_map, mut_locals, ret_ctx, mode,
                            )?;
                            if matches!(
                                e_term,
                                VclTerm::Lit {
                                    value: VclValue::Unit,
                                    ..
                                }
                            ) {
                                Ok(cont)
                            } else {
                                let dummy = this.alloc_var(*span)?;
                                let e_ty =
                                    e.ty.as_ref().map(lower_val_type).unwrap_or(VclType::Unit);
                                Ok(VclTerm::Let {
                                    var: dummy,
                                    ty: e_ty,
                                    val: Box::new(e_term),
                                    body: Box::new(cont),
                                    origin: span_to_origin(this.sm, *span),
                                })
                            }
                        },
                    );
                }

                let mut local_map = var_map.clone();
                let (e_lets, e_term) =
                    self.lower_expr_effects(e, &mut local_map, mut_locals, ret_ctx)?;
                let cont = self.lower_block(
                    rest, tail, block_span, &local_map, mut_locals, ret_ctx, mode,
                )?;
                if matches!(
                    e_term,
                    VclTerm::Lit {
                        value: VclValue::Unit,
                        ..
                    }
                ) {
                    Ok(wrap_lets(e_lets, cont))
                } else {
                    let dummy = self.alloc_var(*span)?;
                    let e_ty = e.ty.as_ref().map(lower_val_type).unwrap_or(VclType::Unit);
                    Ok(wrap_lets(
                        e_lets,
                        VclTerm::Let {
                            var: dummy,
                            ty: e_ty,
                            val: Box::new(e_term),
                            body: Box::new(cont),
                            origin: span_to_origin(self.sm, *span),
                        },
                    ))
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_to_fold_until_with_viter(
        &mut self,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        viter: VclTerm,
        loop_body: &[TypedStmt],
        loop_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<(VclTerm, Vec<LocalId>), LowerError> {
        let origin = span_to_origin(self.sm, loop_span);

        // Determine outer mutable variables assigned inside `loop_body`, sorted by `LocalId`.
        let mut assigned_set = BTreeSet::new();
        collect_assigned_locals_stmts(loop_body, mut_locals, &mut assigned_set);
        let state_vars: Vec<LocalId> = assigned_set.into_iter().collect();
        let state_ty = make_state_type(&state_vars, var_map);
        let init_term = pack_state_term(&state_vars, var_map, origin.clone());

        // Determine read-only captured outer variables (excluding `pattern` bindings and `state_vars`),
        // including any `inout` parameters implicitly read by `return` statements inside `loop_body`.
        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_in_loop = BTreeSet::new();
        collect_free_in_stmts(
            loop_body,
            &pat_bound,
            &ret_ctx.inout_pack_locals,
            &mut free_in_loop,
        );
        for sv in &state_vars {
            free_in_loop.remove(sv);
        }

        let mut env_args = Vec::with_capacity(free_in_loop.len());
        let mut step_params = Vec::with_capacity(free_in_loop.len() + 2);
        let mut step_var_map = BTreeMap::new();

        for lid in free_in_loop {
            let (outer_vid, vty) = var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: origin.clone(),
            });
            let cap_vid = self.alloc_var(loop_span)?;
            step_var_map.insert(lid, (cap_vid, vty.clone()));
            step_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let state_param_vid = self.alloc_var(loop_span)?;
        let elem_param_vid = self.alloc_var(loop_span)?;
        let vcl_elem_ty = lower_val_type(elem_ty);
        step_params.push((state_param_vid, "state".to_string(), state_ty.clone()));
        step_params.push((elem_param_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut step_var_map)?;
        let inner_muts: BTreeSet<LocalId> = state_vars.iter().copied().collect();

        // Unpack `state_param_vid` into `step_var_map` for `state_vars`, then lower `loop_body` in Step mode.
        let prev_site_id = std::mem::replace(&mut self.next_checked_site_id, 0);
        let step_body_res = self.with_unpacked_state(
            state_param_vid,
            &state_vars,
            var_map,
            &mut step_var_map,
            loop_span,
            origin.clone(),
            |this, smap| {
                this.lower_stmts_in_step_mode(
                    loop_body,
                    smap,
                    &inner_muts,
                    &state_vars,
                    &state_ty,
                    ret_ctx,
                    loop_span,
                )
            },
        );
        self.next_checked_site_id = prev_site_id;
        let step_body_inner = step_body_res?;

        let step_body = VclTerm::Match {
            scrutinee: Box::new(VclTerm::var(elem_param_vid)),
            arms: vec![VclMatchArm {
                pattern: vpat,
                guard: None,
                body: step_body_inner,
            }],
            origin: origin.clone(),
        };

        let step_def_id = self.alloc_def(loop_span)?;
        self.lifted_defs.push(VclDef {
            id: step_def_id,
            name: format!("{}$for_step${}", self.lifted_prefix, step_def_id.0),
            version: None,
            params: step_params,
            ret_ty: VclType::Step {
                ret_ty: Box::new(ret_ctx.vcl_ret_ty.clone()),
                state_ty: Box::new(state_ty),
            },
            requires: None,
            body: step_body,
            origin: origin.clone(),
        });

        let fold_term = VclTerm::FoldUntil {
            coll: Box::new(viter),
            init: Box::new(init_term),
            step_def: step_def_id,
            env_args,
            origin,
        };

        Ok((fold_term, state_vars))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_stmt(
        &mut self,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        iter: &SirExpr,
        loop_body: &[TypedStmt],
        loop_span: Span,
        rest: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, loop_span);
        let build_fold_match =
            |this: &mut Self, viter: VclTerm, iter_map: &BTreeMap<LocalId, (VarId, VclType)>| {
                let (fold_term, state_vars) = this.lower_for_to_fold_until_with_viter(
                    pattern, elem_ty, viter, loop_body, loop_span, iter_map, mut_locals, ret_ctx,
                )?;
                let ret_var = this.alloc_var(loop_span)?;
                let out_state_var = this.alloc_var(loop_span)?;
                let mut cont_map = iter_map.clone();
                let cont_term = this.with_unpacked_state(
                    out_state_var,
                    &state_vars,
                    iter_map,
                    &mut cont_map,
                    loop_span,
                    origin.clone(),
                    |this2, cmap| {
                        this2.lower_block(
                            rest,
                            tail,
                            block_span,
                            cmap,
                            mut_locals,
                            Some(ret_ctx),
                            mode,
                        )
                    },
                )?;
                Ok(VclTerm::Match {
                    scrutinee: Box::new(fold_term),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_var))),
                            guard: None,
                            body: VclTerm::var(ret_var),
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                out_state_var,
                            ))),
                            guard: None,
                            body: cont_term,
                        },
                    ],
                    origin: origin.clone(),
                })
            };

        if matches!(mode, BlockMode::FnTail) {
            self.eval_subexpr_and_then(
                iter,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::FnTail,
                build_fold_match,
            )
        } else {
            let mut local_map = var_map.clone();
            let (iter_lets, viter) =
                self.lower_expr_effects(iter, &mut local_map, mut_locals, Some(ret_ctx))?;
            let term = build_fold_match(self, viter, &local_map)?;
            Ok(wrap_lets(iter_lets, term))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_branching_stmt_via_step(
        &mut self,
        stmt_expr: &SirExpr,
        stmt_span: Span,
        rest: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, stmt_span);
        let single = [TypedStmt::Expr {
            expr: stmt_expr.clone(),
            span: stmt_span,
        }];
        let mut assigned_set = BTreeSet::new();
        collect_assigned_locals_stmts(&single, mut_locals, &mut assigned_set);
        let state_vars: Vec<LocalId> = assigned_set.into_iter().collect();
        let state_ty = make_state_type(&state_vars, var_map);

        let step_term = self.lower_stmts_in_step_mode(
            &single,
            var_map,
            mut_locals,
            &state_vars,
            &state_ty,
            ret_ctx,
            stmt_span,
        )?;

        let ret_var = self.alloc_var(stmt_span)?;
        let next_state_var = self.alloc_var(stmt_span)?;
        let mut cont_map = var_map.clone();
        let cont_term = self.with_unpacked_state(
            next_state_var,
            &state_vars,
            var_map,
            &mut cont_map,
            stmt_span,
            origin.clone(),
            |this, cmap| {
                this.lower_block(
                    rest,
                    tail,
                    block_span,
                    cmap,
                    mut_locals,
                    Some(ret_ctx),
                    mode,
                )
            },
        )?;

        Ok(VclTerm::Match {
            scrutinee: Box::new(step_term),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_var))),
                    guard: None,
                    body: VclTerm::var(ret_var),
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(next_state_var))),
                    guard: None,
                    body: cont_term,
                },
            ],
            origin,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_stmts_in_step_mode(
        &mut self,
        stmts: &[TypedStmt],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        state_vars: &[LocalId],
        state_ty: &VclType,
        ret_ctx: &FnReturnCtx,
        span: Span,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, span);
        let Some((first, rest)) = stmts.split_first() else {
            let packed = pack_state_term(state_vars, var_map, origin.clone());
            return Ok(VclTerm::StepContinue {
                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                state_ty: state_ty.clone(),
                state: Box::new(packed),
                origin,
            });
        };

        match first {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                span: sspan,
                ..
            } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(state_ty),
                |this, val_term, next_map| {
                    let mut inner_map = next_map.clone();
                    let vid = this.alloc_var(*sspan)?;
                    let vty = lower_val_type(ty);
                    inner_map.insert(*id, (vid, vty.clone()));
                    let mut inner_muts = mut_locals.clone();
                    if *mutable {
                        inner_muts.insert(*id);
                    }
                    let cont = this.lower_stmts_in_step_mode(
                        rest,
                        &inner_map,
                        &inner_muts,
                        state_vars,
                        state_ty,
                        ret_ctx,
                        span,
                    )?;
                    Ok(VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(this.sm, *sspan),
                    })
                },
            ),
            TypedStmt::Assign {
                id,
                value,
                span: sspan,
                ..
            } => self.eval_subexpr_and_then(
                value,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(state_ty),
                |this, val_term, next_map| {
                    let (_, vty) = next_map[id].clone();
                    let mut inner_map = next_map.clone();
                    let vid = this.alloc_var(*sspan)?;
                    inner_map.insert(*id, (vid, vty.clone()));
                    let cont = this.lower_stmts_in_step_mode(
                        rest, &inner_map, mut_locals, state_vars, state_ty, ret_ctx, span,
                    )?;
                    Ok(VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(this.sm, *sspan),
                    })
                },
            ),
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body: inner_body,
                span: fspan,
            } => self.eval_subexpr_and_then(
                iter,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(state_ty),
                |this, viter, iter_map| {
                    let f_origin = span_to_origin(this.sm, *fspan);
                    let (fold_term, loop_state_vars) = this.lower_for_to_fold_until_with_viter(
                        pattern, elem_ty, viter, inner_body, *fspan, iter_map, mut_locals, ret_ctx,
                    )?;

                    let r_vid = this.alloc_var(*fspan)?;
                    let out_s_vid = this.alloc_var(*fspan)?;
                    let mut cont_map = iter_map.clone();
                    let cont = this.with_unpacked_state(
                        out_s_vid,
                        &loop_state_vars,
                        iter_map,
                        &mut cont_map,
                        *fspan,
                        f_origin.clone(),
                        |this2, cmap| {
                            this2.lower_stmts_in_step_mode(
                                rest, cmap, mut_locals, state_vars, state_ty, ret_ctx, span,
                            )
                        },
                    )?;
                    Ok(VclTerm::Match {
                        scrutinee: Box::new(fold_term),
                        arms: vec![
                            VclMatchArm {
                                pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_vid))),
                                guard: None,
                                body: VclTerm::StepReturn {
                                    ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                    state_ty: state_ty.clone(),
                                    value: Box::new(VclTerm::var(r_vid)),
                                    origin: f_origin.clone(),
                                },
                            },
                            VclMatchArm {
                                pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                    out_s_vid,
                                ))),
                                guard: None,
                                body: cont,
                            },
                        ],
                        origin: f_origin,
                    })
                },
            ),
            TypedStmt::Expr {
                expr: e,
                span: espan,
            } => {
                // Include any inner `let mut` locals mutated by `e` if `rest` will execute afterwards.
                let mut extra_vars = Vec::new();
                if !rest.is_empty() {
                    let mut e_assigned = BTreeSet::new();
                    collect_assigned_locals_expr(e, mut_locals, &mut e_assigned);
                    for lid in e_assigned {
                        if !state_vars.contains(&lid) {
                            extra_vars.push(lid);
                        }
                    }
                }
                let (sub_state_vars, sub_state_ty) = if extra_vars.is_empty() {
                    (state_vars.to_vec(), state_ty.clone())
                } else {
                    let mut merged = state_vars.to_vec();
                    merged.extend(extra_vars);
                    let merged_ty = make_state_type(&merged, var_map);
                    (merged, merged_ty)
                };

                let step_one = self.lower_expr_in_step_mode(
                    e,
                    var_map,
                    mut_locals,
                    &sub_state_vars,
                    &sub_state_ty,
                    ret_ctx,
                )?;
                if rest.is_empty() {
                    return Ok(step_one);
                }
                let r_vid = self.alloc_var(*espan)?;
                let s_vid = self.alloc_var(*espan)?;
                let mut cont_map = var_map.clone();
                let e_origin = span_to_origin(self.sm, *espan);
                let cont = self.with_unpacked_state(
                    s_vid,
                    &sub_state_vars,
                    var_map,
                    &mut cont_map,
                    *espan,
                    e_origin.clone(),
                    |this, cmap| {
                        this.lower_stmts_in_step_mode(
                            rest, cmap, mut_locals, state_vars, state_ty, ret_ctx, span,
                        )
                    },
                )?;
                Ok(VclTerm::Match {
                    scrutinee: Box::new(step_one),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_vid))),
                            guard: None,
                            body: VclTerm::StepReturn {
                                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                state_ty: state_ty.clone(),
                                value: Box::new(VclTerm::var(r_vid)),
                                origin: e_origin.clone(),
                            },
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(s_vid))),
                            guard: None,
                            body: cont,
                        },
                    ],
                    origin: e_origin,
                })
            }
        }
    }

    fn lower_expr_in_step_mode(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        state_vars: &[LocalId],
        state_ty: &VclType,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::Return { value } => {
                if self.fault == LowerFault::DropLoopEarlyReturn {
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    return Ok(VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin,
                    });
                }
                self.eval_subexpr_and_then(
                    value,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(state_ty),
                    |_, rv, local_map| {
                        let packed_ret =
                            pack_return_value(rv, local_map, Some(ret_ctx), origin.clone());
                        Ok(VclTerm::StepReturn {
                            ret_ty: ret_ctx.vcl_ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            value: Box::new(packed_ret),
                            origin,
                        })
                    },
                )
            }
            TypedExprKind::Block { stmts, tail } => {
                let mut all_stmts = stmts.clone();
                if let Some(t) = tail {
                    all_stmts.push(TypedStmt::Expr {
                        expr: (**t).clone(),
                        span: t.span,
                    });
                }
                self.lower_stmts_in_step_mode(
                    &all_stmts, var_map, mut_locals, state_vars, state_ty, ret_ctx, expr.span,
                )
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => self.eval_subexpr_and_then(
                cond,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(state_ty),
                |this, vc, cond_map| {
                    let vt = this.lower_expr_in_step_mode(
                        then_branch,
                        cond_map,
                        mut_locals,
                        state_vars,
                        state_ty,
                        ret_ctx,
                    )?;
                    let ve = if let Some(eb) = else_branch {
                        this.lower_expr_in_step_mode(
                            eb, cond_map, mut_locals, state_vars, state_ty, ret_ctx,
                        )?
                    } else {
                        let packed = pack_state_term(state_vars, cond_map, origin.clone());
                        VclTerm::StepContinue {
                            ret_ty: ret_ctx.vcl_ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            state: Box::new(packed),
                            origin: origin.clone(),
                        }
                    };
                    Ok(VclTerm::If {
                        cond: Box::new(vc),
                        then_branch: Box::new(vt),
                        else_branch: Box::new(ve),
                        origin,
                    })
                },
            ),
            TypedExprKind::Match { scrutinee, arms } => self.eval_subexpr_and_then(
                scrutinee,
                var_map,
                mut_locals,
                ret_ctx,
                StepTarget::Step(state_ty),
                |this, vs, s_map| {
                    let mut varms = Vec::with_capacity(arms.len());
                    for TypedMatchArm {
                        pattern,
                        guard,
                        body,
                        ..
                    } in arms
                    {
                        let mut arm_map = s_map.clone();
                        let vpat = this.lower_pattern(pattern, &mut arm_map)?;
                        let vguard = match guard {
                            Some(g) => Some(this.lower_match_guard(
                                g,
                                &arm_map,
                                mut_locals,
                                Some(ret_ctx),
                            )?),
                            None => None,
                        };
                        let vbody = this.lower_expr_in_step_mode(
                            body, &arm_map, mut_locals, state_vars, state_ty, ret_ctx,
                        )?;
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body: vbody,
                        });
                    }
                    Ok(VclTerm::Match {
                        scrutinee: Box::new(vs),
                        arms: varms,
                        origin,
                    })
                },
            ),
            _ => {
                // Strictly evaluate expression (including void expressions and partial returns,
                // threading any `inout` call mutations into `local_map`), then continue.
                self.eval_subexpr_and_then(
                    expr,
                    var_map,
                    mut_locals,
                    ret_ctx,
                    StepTarget::Step(state_ty),
                    |this, v, local_map| {
                        let packed = pack_state_term(state_vars, local_map, origin.clone());
                        let cont = VclTerm::StepContinue {
                            ret_ty: ret_ctx.vcl_ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            state: Box::new(packed),
                            origin: origin.clone(),
                        };
                        if matches!(
                            v,
                            VclTerm::Lit {
                                value: VclValue::Unit,
                                ..
                            }
                        ) {
                            Ok(cont)
                        } else {
                            let dummy = this.alloc_var(expr.span)?;
                            let vty = expr
                                .ty
                                .as_ref()
                                .map(lower_val_type)
                                .unwrap_or(VclType::Unit);
                            Ok(VclTerm::Let {
                                var: dummy,
                                ty: vty,
                                val: Box::new(v),
                                body: Box::new(cont),
                                origin,
                            })
                        }
                    },
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn with_unpacked_state<F>(
        &mut self,
        state_vid: VarId,
        state_vars: &[LocalId],
        type_source: &BTreeMap<LocalId, (VarId, VclType)>,
        target_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        span: Span,
        origin: Option<SourceOrigin>,
        build_body: F,
    ) -> Result<VclTerm, LowerError>
    where
        F: FnOnce(
            &mut Self,
            &mut BTreeMap<LocalId, (VarId, VclType)>,
        ) -> Result<VclTerm, LowerError>,
    {
        match state_vars.len() {
            0 => build_body(self, target_map),
            1 => {
                let lid = state_vars[0];
                let (_, vty) = type_source[&lid].clone();
                target_map.insert(lid, (state_vid, vty));
                build_body(self, target_map)
            }
            _ => {
                let mut bindings = Vec::with_capacity(state_vars.len());
                for (idx, &lid) in state_vars.iter().enumerate() {
                    let (_, vty) = type_source[&lid].clone();
                    let fvid = self.alloc_var(span)?;
                    target_map.insert(lid, (fvid, vty.clone()));
                    bindings.push((fvid, vty, idx));
                }
                let mut acc = build_body(self, target_map)?;
                for (fvid, vty, idx) in bindings.into_iter().rev() {
                    acc = VclTerm::Let {
                        var: fvid,
                        ty: vty,
                        val: Box::new(VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::var(state_vid)),
                            index: idx,
                            origin: origin.clone(),
                        }),
                        body: Box::new(acc),
                        origin: origin.clone(),
                    };
                }
                Ok(acc)
            }
        }
    }
}

fn unwind_eval_list_frames(
    frames: Vec<EvalListFrame>,
    mut acc: VclTerm,
    ret_ctx: &FnReturnCtx,
    target: &StepTarget<'_>,
) -> VclTerm {
    for frame in frames.into_iter().rev() {
        acc = match frame {
            EvalListFrame::Lets(lets) => wrap_lets(lets, acc),
            EvalListFrame::StepMatch {
                step_term,
                ret_vid,
                payload_vid,
                unpack_lets,
                origin,
            } => {
                let ret_arm_body = match target {
                    StepTarget::FnTail => VclTerm::var(ret_vid),
                    StepTarget::Step(outer_state_ty) => VclTerm::StepReturn {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: (*outer_state_ty).clone(),
                        value: Box::new(VclTerm::var(ret_vid)),
                        origin: origin.clone(),
                    },
                };
                VclTerm::Match {
                    scrutinee: Box::new(step_term),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_vid))),
                            guard: None,
                            body: ret_arm_body,
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                payload_vid,
                            ))),
                            guard: None,
                            body: wrap_lets(unpack_lets, acc),
                        },
                    ],
                    origin,
                }
            }
        };
    }
    acc
}

fn lifted_kind_of_def(def: &VclDef) -> Option<&str> {
    def.name
        .strip_prefix("lifted$")
        .and_then(|rest| rest.rsplit_once('$'))
        .map(|(kind, _)| kind)
}

fn collect_lifted_by_kind(defs: &[VclDef]) -> BTreeMap<String, Vec<DefId>> {
    let mut out: BTreeMap<String, Vec<DefId>> = BTreeMap::new();
    for d in defs {
        if let Some(kind) = lifted_kind_of_def(d) {
            out.entry(kind.to_string()).or_default().push(d.id);
        }
    }
    out
}

fn make_val_step_payload_type(
    val_ty: &VclType,
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
) -> VclType {
    if state_vars.is_empty() {
        val_ty.clone()
    } else {
        let mut items = Vec::with_capacity(1 + state_vars.len());
        items.push(val_ty.clone());
        for lid in state_vars {
            items.push(var_map[lid].1.clone());
        }
        VclType::Tuple(items)
    }
}

fn pack_val_step_payload(
    val_term: VclTerm,
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    if state_vars.is_empty() {
        val_term
    } else {
        pack_value_and_vars(val_term, state_vars, var_map, origin)
    }
}

/// Returns `true` iff `expr` syntactically contains a `return` belonging to the enclosing function
/// (does not cross into nested closure or quantifier bodies).
fn expr_may_return(expr: &SirExpr) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => false,
        TypedExprKind::Return { .. } => true,
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => xs.iter().any(expr_may_return),
        TypedExprKind::MapLit { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_may_return(k) || expr_may_return(v)),
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. } => expr_may_return(inner),
        TypedExprKind::EnumLit { payload, .. } => payload.as_deref().is_some_and(expr_may_return),
        TypedExprKind::Binary { lhs, rhs, .. } => expr_may_return(lhs) || expr_may_return(rhs),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_may_return(cond)
                || expr_may_return(then_branch)
                || else_branch.as_deref().is_some_and(expr_may_return)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_may_return(scrutinee)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(expr_may_return) || expr_may_return(&a.body)
                })
        }
        TypedExprKind::Call { args, .. } => args.iter().any(|a| expr_may_return(&a.expr)),
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::ListMap { list: a, .. }
            | TypedContainerOp::ListFilter { list: a, .. }
            | TypedContainerOp::MapMapValues { map: a, .. } => expr_may_return(a),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::ListFold {
                list: a, init: b, ..
            } => expr_may_return(a) || expr_may_return(b),
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => expr_may_return(map) || expr_may_return(key) || expr_may_return(val),
        },
        TypedExprKind::Quantifier { coll, .. } => expr_may_return(coll),
        TypedExprKind::Block { stmts, tail } => {
            stmts_may_return(stmts) || tail.as_deref().is_some_and(expr_may_return)
        }
    }
}

fn stmts_may_return(stmts: &[TypedStmt]) -> bool {
    stmts.iter().any(|s| match s {
        TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => expr_may_return(value),
        TypedStmt::For { iter, body, .. } => expr_may_return(iter) || stmts_may_return(body),
        TypedStmt::Expr { expr, .. } => expr_may_return(expr),
    })
}

fn collect_all_module_local_ids(module: &SirModule) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    let mut pat_set = BTreeSet::new();

    for f in &module.functions {
        for p in &f.params {
            out.insert(p.id.0);
        }
        for r in &f.requires {
            collect_all_locals_in_expr(&r.expr, &mut out);
        }
        collect_all_locals_in_expr(&f.body, &mut out);
        if let Some(via) = &f.via {
            out.insert(via.ret_binder_id.0);
            for &(a, b) in &via.old_param_locals {
                out.insert(a.0);
                out.insert(b.0);
            }
            for arm in &via.arms {
                pat_set.clear();
                collect_pattern_locals(&arm.pattern, &mut pat_set);
                out.extend(pat_set.iter().map(|id| id.0));
                if let Some(g) = &arm.guard {
                    collect_all_locals_in_expr(g, &mut out);
                }
                collect_all_locals_in_expr(&arm.body, &mut out);
            }
        }
    }
    for c in &module.contracts {
        for p in &c.params {
            out.insert(p.id.0);
        }
        for r in &c.requires {
            collect_all_locals_in_expr(&r.expr, &mut out);
        }
        for e in &c.ensures {
            out.insert(e.binder_id.0);
            collect_all_locals_in_expr(&e.expr, &mut out);
        }
    }
    for l in &module.laws {
        for p in &l.params {
            out.insert(p.id.0);
        }
        for r in &l.requires {
            collect_all_locals_in_expr(&r.expr, &mut out);
        }
        collect_all_locals_in_expr(&l.raw_body, &mut out);
    }
    for d in &module.decisions {
        for inp in &d.inputs {
            collect_all_locals_in_expr(inp, &mut out);
        }
        match &d.expect {
            DecisionExpect::Exact(expr) => collect_all_locals_in_expr(expr, &mut out),
            DecisionExpect::Where {
                binder_id,
                predicate,
                ..
            } => {
                out.insert(binder_id.0);
                collect_all_locals_in_expr(predicate, &mut out);
            }
        }
    }
    out
}

fn collect_all_locals_in_stmts(stmts: &[TypedStmt], out: &mut BTreeSet<u32>) {
    let mut pat_set = BTreeSet::new();
    for s in stmts {
        match s {
            TypedStmt::Let { id, value, .. } => {
                out.insert(id.0);
                collect_all_locals_in_expr(value, out);
            }
            TypedStmt::Assign { id, value, .. } => {
                out.insert(id.0);
                collect_all_locals_in_expr(value, out);
            }
            TypedStmt::For {
                pattern,
                iter,
                body,
                ..
            } => {
                pat_set.clear();
                collect_pattern_locals(pattern, &mut pat_set);
                out.extend(pat_set.iter().map(|id| id.0));
                collect_all_locals_in_expr(iter, out);
                collect_all_locals_in_stmts(body, out);
            }
            TypedStmt::Expr { expr, .. } => collect_all_locals_in_expr(expr, out),
        }
    }
}

fn collect_all_locals_in_expr(expr: &SirExpr, out: &mut BTreeSet<u32>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::Local { id, .. } => {
            out.insert(id.0);
        }
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_all_locals_in_expr(x, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_all_locals_in_expr(k, out);
                collect_all_locals_in_expr(v, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_all_locals_in_expr(inner, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_all_locals_in_expr(p, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_all_locals_in_expr(lhs, out);
            collect_all_locals_in_expr(rhs, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_all_locals_in_expr(cond, out);
            collect_all_locals_in_expr(then_branch, out);
            if let Some(eb) = else_branch {
                collect_all_locals_in_expr(eb, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_all_locals_in_expr(scrutinee, out);
            let mut pat_set = BTreeSet::new();
            for a in arms {
                pat_set.clear();
                collect_pattern_locals(&a.pattern, &mut pat_set);
                out.extend(pat_set.iter().map(|id| id.0));
                if let Some(g) = &a.guard {
                    collect_all_locals_in_expr(g, out);
                }
                collect_all_locals_in_expr(&a.body, out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                collect_all_locals_in_expr(&a.expr, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a) => collect_all_locals_in_expr(a, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b } => {
                collect_all_locals_in_expr(a, out);
                collect_all_locals_in_expr(b, out);
            }
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_all_locals_in_expr(map, out);
                collect_all_locals_in_expr(key, out);
                collect_all_locals_in_expr(val, out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_all_locals_in_expr(list, out);
                out.insert(param.id.0);
                collect_all_locals_in_expr(body, out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_all_locals_in_expr(list, out);
                collect_all_locals_in_expr(init, out);
                out.insert(acc_param.id.0);
                out.insert(elem_param.id.0);
                collect_all_locals_in_expr(body, out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_all_locals_in_expr(map, out);
                out.insert(key_param.id.0);
                out.insert(val_param.id.0);
                collect_all_locals_in_expr(body, out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            coll,
            body,
            ..
        } => {
            let mut pat_set = BTreeSet::new();
            collect_pattern_locals(pattern, &mut pat_set);
            out.extend(pat_set.iter().map(|id| id.0));
            collect_all_locals_in_expr(coll, out);
            collect_all_locals_in_expr(body, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_all_locals_in_stmts(stmts, out);
            if let Some(t) = tail {
                collect_all_locals_in_expr(t, out);
            }
        }
    }
}

fn collect_all_vcl_vars(defs: &[VclDef]) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for d in defs {
        for (vid, _, _) in &d.params {
            out.insert(vid.0);
        }
        if let Some(req) = &d.requires {
            collect_vcl_vars_in_term(req, &mut out);
        }
        collect_vcl_vars_in_term(&d.body, &mut out);
    }
    out
}

fn collect_vcl_vars_in_pattern(pat: &VclPattern, out: &mut BTreeSet<u32>) {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => {}
        VclPattern::Bind(v) => {
            out.insert(v.0);
        }
        VclPattern::Tuple(ps) => {
            for p in ps {
                collect_vcl_vars_in_pattern(p, out);
            }
        }
        VclPattern::OptionSome(p) | VclPattern::StepReturn(p) | VclPattern::StepContinue(p) => {
            collect_vcl_vars_in_pattern(p, out)
        }
        VclPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_vcl_vars_in_pattern(p, out);
            }
        }
    }
}

fn collect_vcl_vars_in_term(root: &VclTerm, out: &mut BTreeSet<u32>) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
            VclTerm::Var { id, .. } => {
                out.insert(id.0);
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
            | VclTerm::SomeLit { value: expr, .. }
            | VclTerm::StepReturn { value: expr, .. }
            | VclTerm::StepContinue { state: expr, .. }
            | VclTerm::CheckedCheck { expr, .. }
            | VclTerm::CheckedFromProved { expr, .. }
            | VclTerm::CheckedValue { expr, .. }
            | VclTerm::IntCast { expr, .. } => stack.push(expr),
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            VclTerm::Let { var, val, body, .. } => {
                out.insert(var.0);
                stack.push(val);
                stack.push(body);
            }
            VclTerm::TupleLit { items, .. }
            | VclTerm::ListLit { items, .. }
            | VclTerm::StructLit { fields: items, .. }
            | VclTerm::Call { args: items, .. } => {
                for t in items {
                    stack.push(t);
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            VclTerm::EnumLit { payload, .. } => {
                if let Some(p) = payload {
                    stack.push(p);
                }
            }
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                stack.push(scrutinee);
                for a in arms {
                    collect_vcl_vars_in_pattern(&a.pattern, out);
                    if let Some(g) = &a.guard {
                        stack.push(g);
                    }
                    stack.push(&a.body);
                }
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListLen { list: a }
                | VclContainerOp::ListSumInt { list: a }
                | VclContainerOp::MapLen { map: a }
                | VclContainerOp::MapKeys { map: a }
                | VclContainerOp::MapValues { map: a }
                | VclContainerOp::BytesLen { bytes: a }
                | VclContainerOp::BytesIsEmpty { bytes: a }
                | VclContainerOp::BytesToList { bytes: a }
                | VclContainerOp::BytesFromList { list: a } => stack.push(a),
                VclContainerOp::ListGet { list: a, index: b }
                | VclContainerOp::ListContains { list: a, elem: b }
                | VclContainerOp::ListPush { list: a, elem: b }
                | VclContainerOp::ListConcat { lhs: a, rhs: b }
                | VclContainerOp::MapContains { map: a, key: b }
                | VclContainerOp::MapGet { map: a, key: b }
                | VclContainerOp::MapRemove { map: a, key: b }
                | VclContainerOp::BytesGet { bytes: a, index: b } => {
                    stack.push(a);
                    stack.push(b);
                }
                VclContainerOp::MapSet { map, key, val }
                | VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                } => {
                    stack.push(map);
                    stack.push(key);
                    stack.push(val);
                }
            },
            VclTerm::ListMap { list, env_args, .. }
            | VclTerm::ListFilter { list, env_args, .. }
            | VclTerm::MapMapValues {
                map: list,
                env_args,
                ..
            } => {
                stack.push(list);
                for a in env_args {
                    stack.push(a);
                }
            }
            VclTerm::ListFold {
                coll,
                init,
                env_args,
                ..
            }
            | VclTerm::FoldUntil {
                coll,
                init,
                env_args,
                ..
            } => {
                stack.push(coll);
                stack.push(init);
                for a in env_args {
                    stack.push(a);
                }
            }
        }
    }
}

fn conjoin_terms(conds: Vec<VclTerm>, origin: Option<SourceOrigin>) -> VclTerm {
    let mut iter = conds.into_iter().rev();
    let Some(mut acc) = iter.next() else {
        return VclTerm::Lit {
            value: VclValue::Bool(true),
            origin,
        };
    };
    for c in iter {
        acc = VclTerm::and_short_circuit(c, acc, origin.clone());
    }
    acc
}

fn pack_return_value(
    ret_term: VclTerm,
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    ret_ctx: Option<&FnReturnCtx>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    let Some(rc) = ret_ctx else {
        return ret_term;
    };
    if rc.inout_pack_locals.is_empty() {
        return ret_term;
    }
    pack_value_and_vars(ret_term, &rc.inout_pack_locals, var_map, origin)
}

fn pack_value_and_vars(
    val_term: VclTerm,
    vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    let mut items = Vec::with_capacity(1 + vars.len());
    items.push(val_term);
    for lid in vars {
        let (vid, _) = var_map[lid];
        items.push(VclTerm::Var {
            id: vid,
            origin: origin.clone(),
        });
    }
    VclTerm::TupleLit { items, origin }
}

fn make_state_type(
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
) -> VclType {
    match state_vars.len() {
        0 => VclType::Unit,
        1 => var_map[&state_vars[0]].1.clone(),
        _ => VclType::Tuple(
            state_vars
                .iter()
                .map(|lid| var_map[lid].1.clone())
                .collect(),
        ),
    }
}

fn pack_state_term(
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    match state_vars.len() {
        0 => VclTerm::Lit {
            value: VclValue::Unit,
            origin,
        },
        1 => VclTerm::Var {
            id: var_map[&state_vars[0]].0,
            origin,
        },
        _ => VclTerm::TupleLit {
            items: state_vars
                .iter()
                .map(|lid| VclTerm::Var {
                    id: var_map[lid].0,
                    origin: origin.clone(),
                })
                .collect(),
            origin,
        },
    }
}

fn collect_pattern_locals(pat: &TypedPattern, out: &mut BTreeSet<LocalId>) {
    match pat {
        TypedPattern::Wildcard(_)
        | TypedPattern::BoolLit(_, _)
        | TypedPattern::IntLit(_, _)
        | TypedPattern::I64Lit(_, _)
        | TypedPattern::U64Lit(_, _)
        | TypedPattern::U32Lit(_, _)
        | TypedPattern::U8Lit(_, _)
        | TypedPattern::BytesLit(_, _)
        | TypedPattern::OptionNone(_) => {}
        TypedPattern::Bind { id, .. } => {
            out.insert(*id);
        }
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_locals(p, out);
            }
        }
        TypedPattern::OptionSome(p, _) => collect_pattern_locals(p, out),
        TypedPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_locals(p, out);
            }
        }
    }
}

fn collect_assigned_locals_stmts(
    stmts: &[TypedStmt],
    candidate_muts: &BTreeSet<LocalId>,
    out: &mut BTreeSet<LocalId>,
) {
    for s in stmts {
        match s {
            TypedStmt::Let { value, .. } => {
                collect_assigned_locals_expr(value, candidate_muts, out)
            }
            TypedStmt::Assign { id, value, .. } => {
                if candidate_muts.contains(id) {
                    out.insert(*id);
                }
                collect_assigned_locals_expr(value, candidate_muts, out);
            }
            TypedStmt::For { iter, body, .. } => {
                collect_assigned_locals_expr(iter, candidate_muts, out);
                collect_assigned_locals_stmts(body, candidate_muts, out);
            }
            TypedStmt::Expr { expr: e, .. } => collect_assigned_locals_expr(e, candidate_muts, out),
        }
    }
}

fn collect_assigned_locals_expr(
    expr: &SirExpr,
    candidate_muts: &BTreeSet<LocalId>,
    out: &mut BTreeSet<LocalId>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_assigned_locals_expr(x, candidate_muts, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_assigned_locals_expr(k, candidate_muts, out);
                collect_assigned_locals_expr(v, candidate_muts, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_assigned_locals_expr(inner, candidate_muts, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_assigned_locals_expr(p, candidate_muts, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_assigned_locals_expr(lhs, candidate_muts, out);
            collect_assigned_locals_expr(rhs, candidate_muts, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_assigned_locals_expr(cond, candidate_muts, out);
            collect_assigned_locals_expr(then_branch, candidate_muts, out);
            if let Some(eb) = else_branch {
                collect_assigned_locals_expr(eb, candidate_muts, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_assigned_locals_expr(scrutinee, candidate_muts, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_assigned_locals_expr(g, candidate_muts, out);
                }
                collect_assigned_locals_expr(&a.body, candidate_muts, out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                if a.is_inout
                    && let TypedExprKind::Local { id, .. } = &a.expr.kind
                    && candidate_muts.contains(id)
                {
                    out.insert(*id);
                }
                collect_assigned_locals_expr(&a.expr, candidate_muts, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a) => {
                collect_assigned_locals_expr(a, candidate_muts, out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b } => {
                collect_assigned_locals_expr(a, candidate_muts, out);
                collect_assigned_locals_expr(b, candidate_muts, out);
            }
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_assigned_locals_expr(map, candidate_muts, out);
                collect_assigned_locals_expr(key, candidate_muts, out);
                collect_assigned_locals_expr(val, candidate_muts, out);
            }
            TypedContainerOp::ListMap { list, .. } | TypedContainerOp::ListFilter { list, .. } => {
                collect_assigned_locals_expr(list, candidate_muts, out);
            }
            TypedContainerOp::ListFold { list, init, .. } => {
                collect_assigned_locals_expr(list, candidate_muts, out);
                collect_assigned_locals_expr(init, candidate_muts, out);
            }
            TypedContainerOp::MapMapValues { map, .. } => {
                collect_assigned_locals_expr(map, candidate_muts, out);
            }
        },
        TypedExprKind::Quantifier { coll, .. } => {
            collect_assigned_locals_expr(coll, candidate_muts, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_assigned_locals_stmts(stmts, candidate_muts, out);
            if let Some(t) = tail {
                collect_assigned_locals_expr(t, candidate_muts, out);
            }
        }
    }
}

fn collect_free_in_expr(
    expr: &SirExpr,
    bound: &BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::Local { id, .. } => {
            if !bound.contains(id) {
                free_out.insert(*id);
            }
        }
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_free_in_expr(x, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_free_in_expr(k, bound, inout_pack_locals, free_out);
                collect_free_in_expr(v, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. } => {
            collect_free_in_expr(inner, bound, inout_pack_locals, free_out);
        }
        TypedExprKind::Return { value: inner } => {
            collect_free_in_expr(inner, bound, inout_pack_locals, free_out);
            for lid in inout_pack_locals {
                if !bound.contains(lid) {
                    free_out.insert(*lid);
                }
            }
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_free_in_expr(p, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_free_in_expr(lhs, bound, inout_pack_locals, free_out);
            collect_free_in_expr(rhs, bound, inout_pack_locals, free_out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_in_expr(cond, bound, inout_pack_locals, free_out);
            collect_free_in_expr(then_branch, bound, inout_pack_locals, free_out);
            if let Some(eb) = else_branch {
                collect_free_in_expr(eb, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_free_in_expr(scrutinee, bound, inout_pack_locals, free_out);
            for a in arms {
                let mut arm_bound = bound.clone();
                collect_pattern_locals(&a.pattern, &mut arm_bound);
                if let Some(g) = &a.guard {
                    collect_free_in_expr(g, &arm_bound, inout_pack_locals, free_out);
                }
                collect_free_in_expr(&a.body, &arm_bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                collect_free_in_expr(&a.expr, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a) => {
                collect_free_in_expr(a, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b } => {
                collect_free_in_expr(a, bound, inout_pack_locals, free_out);
                collect_free_in_expr(b, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::MapInsert { map, key, val }
            | TypedContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_free_in_expr(map, bound, inout_pack_locals, free_out);
                collect_free_in_expr(key, bound, inout_pack_locals, free_out);
                collect_free_in_expr(val, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_free_in_expr(list, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_free_in_expr(list, bound, inout_pack_locals, free_out);
                collect_free_in_expr(init, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(acc_param.id);
                inner.insert(elem_param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_free_in_expr(map, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(key_param.id);
                inner.insert(val_param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            coll,
            body,
            ..
        } => {
            collect_free_in_expr(coll, bound, inout_pack_locals, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_expr(body, &inner, &[], free_out);
        }
        TypedExprKind::Block { stmts, tail } => {
            let mut local_bound = bound.clone();
            for s in stmts {
                collect_free_in_stmt(s, &mut local_bound, inout_pack_locals, free_out);
            }
            if let Some(t) = tail {
                collect_free_in_expr(t, &local_bound, inout_pack_locals, free_out);
            }
        }
    }
}

fn collect_free_in_stmts(
    stmts: &[TypedStmt],
    bound: &BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    let mut local_bound = bound.clone();
    for s in stmts {
        collect_free_in_stmt(s, &mut local_bound, inout_pack_locals, free_out);
    }
}

fn collect_free_in_stmt(
    stmt: &TypedStmt,
    bound: &mut BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    match stmt {
        TypedStmt::Let { id, value, .. } => {
            collect_free_in_expr(value, bound, inout_pack_locals, free_out);
            bound.insert(*id);
        }
        TypedStmt::Assign { id, value, .. } => {
            collect_free_in_expr(value, bound, inout_pack_locals, free_out);
            if !bound.contains(id) {
                free_out.insert(*id);
            }
        }
        TypedStmt::For {
            pattern,
            iter,
            body,
            ..
        } => {
            collect_free_in_expr(iter, bound, inout_pack_locals, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_stmts(body, &inner, inout_pack_locals, free_out);
        }
        TypedStmt::Expr { expr: e, .. } => {
            collect_free_in_expr(e, bound, inout_pack_locals, free_out);
        }
    }
}

fn count_free_var_uses_in_vcl_term(root: &VclTerm, target: VarId) -> usize {
    let mut uses = 0usize;
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
            VclTerm::Var { id, .. } => {
                if *id == target {
                    uses += 1;
                }
            }
            VclTerm::Let { var, val, body, .. } => {
                stack.push(val);
                if *var != target {
                    stack.push(body);
                }
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::SomeLit { value: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
            | VclTerm::StepContinue { state: expr, .. }
            | VclTerm::StepReturn { value: expr, .. }
            | VclTerm::CheckedCheck { expr, .. }
            | VclTerm::CheckedFromProved { expr, .. }
            | VclTerm::CheckedValue { expr, .. }
            | VclTerm::IntCast { expr, .. } => stack.push(expr),
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            VclTerm::Call { args, .. }
            | VclTerm::TupleLit { items: args, .. }
            | VclTerm::ListLit { items: args, .. }
            | VclTerm::StructLit { fields: args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            VclTerm::EnumLit { payload, .. } => {
                if let Some(p) = payload {
                    stack.push(p);
                }
            }
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                stack.push(scrutinee);
                for arm in arms {
                    if !vcl_pattern_binds(&arm.pattern, target) {
                        if let Some(g) = &arm.guard {
                            stack.push(g);
                        }
                        stack.push(&arm.body);
                    }
                }
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListLen { list: a }
                | VclContainerOp::ListSumInt { list: a }
                | VclContainerOp::MapLen { map: a }
                | VclContainerOp::MapKeys { map: a }
                | VclContainerOp::MapValues { map: a }
                | VclContainerOp::BytesLen { bytes: a }
                | VclContainerOp::BytesIsEmpty { bytes: a }
                | VclContainerOp::BytesToList { bytes: a }
                | VclContainerOp::BytesFromList { list: a } => stack.push(a),
                VclContainerOp::ListConcat { lhs: a, rhs: b }
                | VclContainerOp::ListGet { list: a, index: b }
                | VclContainerOp::ListContains { list: a, elem: b }
                | VclContainerOp::ListPush { list: a, elem: b }
                | VclContainerOp::MapContains { map: a, key: b }
                | VclContainerOp::MapGet { map: a, key: b }
                | VclContainerOp::MapRemove { map: a, key: b }
                | VclContainerOp::BytesGet { bytes: a, index: b } => {
                    stack.push(a);
                    stack.push(b);
                }
                VclContainerOp::MapSet { map, key, val }
                | VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                } => {
                    stack.push(map);
                    stack.push(key);
                    stack.push(val);
                }
            },
            VclTerm::FoldUntil {
                coll,
                init,
                env_args,
                ..
            }
            | VclTerm::ListFold {
                coll,
                init,
                env_args,
                ..
            } => {
                stack.push(coll);
                stack.push(init);
                for a in env_args {
                    stack.push(a);
                }
            }
            VclTerm::ListMap { list, env_args, .. }
            | VclTerm::ListFilter { list, env_args, .. } => {
                stack.push(list);
                for a in env_args {
                    stack.push(a);
                }
            }
            VclTerm::MapMapValues { map, env_args, .. } => {
                stack.push(map);
                for a in env_args {
                    stack.push(a);
                }
            }
        }
    }
    uses
}

fn vcl_pattern_binds(pat: &VclPattern, target: VarId) -> bool {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => false,
        VclPattern::Bind(id) => *id == target,
        VclPattern::Tuple(ps) => ps.iter().any(|p| vcl_pattern_binds(p, target)),
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            vcl_pattern_binds(p, target)
        }
        VclPattern::EnumVariant { payload, .. } => payload
            .as_deref()
            .is_some_and(|p| vcl_pattern_binds(p, target)),
    }
}

fn bind_or_subst_single_use(
    var: VarId,
    ty: VclType,
    val: VclTerm,
    body: VclTerm,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    if count_free_var_uses_in_vcl_term(&body, var) == 1
        && let Ok(substituted) = try_subst_term(&body, var, &val)
    {
        return substituted;
    }
    VclTerm::Let {
        var,
        ty,
        val: Box::new(val),
        body: Box::new(body),
        origin,
    }
}

fn bool_term_to_prop(term: VclTerm) -> VclProp {
    match term {
        VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs,
            rhs,
            ..
        } => VclProp::Eq(*lhs, *rhs),
        other => VclProp::BoolTrue(other),
    }
}

fn span_to_origin(sm: &SourceMap, span: Span) -> Option<SourceOrigin> {
    let file = sm.file(span.file_id)?;
    Some(SourceOrigin {
        file: file.name.clone(),
        start: span.start,
        end: span.end,
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use num_bigint::BigInt;
    use vouch_kernel::{KernelError, VCL_VERSION, admit_env, check_eval_eq, eval_closed};
    use vouch_sir::{compile, compile_single};

    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn load_settlement_sources(fast_override: Option<String>) -> Vec<(String, String)> {
        let root = workspace_root();
        let v1 = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
        let fast = fast_override.unwrap_or_else(|| {
            std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap()
        });
        let dec1 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-001.vch"))
            .unwrap();
        let dec2 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-002.vch"))
            .unwrap();
        let dec3 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-003.vch"))
            .unwrap();
        vec![
            ("v1.vch".to_string(), v1),
            ("fast.vch".to_string(), fast),
            ("DEC-001.vch".to_string(), dec1),
            ("DEC-002.vch".to_string(), dec2),
            ("DEC-003.vch".to_string(), dec3),
        ]
    }

    #[test]
    fn t14_settle_batch_passes_all_three_decs_in_k1_kernel() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.expect("settlement sources must compile cleanly");
        let target_fn = module.find_function("settle_batch").unwrap();
        assert!(fn_has_inout(target_fn));

        let mut lowered = lower_function_env(&module, &sm, target_fn.id).unwrap();
        assert!(lowered.via_adapter_ok_def.is_some());
        assert!(lowered.via_obs_def.is_some());
        assert!(lowered.via_dec_eval_def.is_some());

        let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);

        for dec_name in ["DEC_001", "DEC_002", "DEC_003"] {
            let dec = module
                .decisions
                .iter()
                .find(|d| d.name == dec_name)
                .unwrap();
            let goal_by_env =
                lower_decision_goal(&module, &sm, target_fn, dec, &mut lowered.env).unwrap();
            let goal_for_env =
                lower_decision_goal_for_env(&module, &sm, target_fn, dec, &mut lowered).unwrap();
            assert_eq!(goal_by_env.target_def, lowered.via_dec_eval_def.unwrap());
            assert_eq!(goal_for_env.target_def, lowered.via_dec_eval_def.unwrap());
            assert_eq!(goal_by_env.goal_id, format!("settle_batch::{dec_name}"));

            let admitted = admit_env(&lowered.env).expect("lowered settle_batch must be admitted");
            let cert = check_eval_eq(&admitted, &goal_by_env, 100_000)
                .unwrap_or_else(|e| panic!("DEC {dec_name} must pass K1 kernel: {e}"));
            assert_eq!(cert.vcl_version, VCL_VERSION);

            match &cert.canonical_value {
                VclValue::Tuple(items) => {
                    assert_eq!(items.len(), 2);
                    assert_eq!(items[0], VclValue::Bool(true));
                    if dec_name == "DEC_003" {
                        assert_eq!(
                            items[1],
                            VclValue::Enum {
                                id: outcome_enum_id,
                                variant_idx: 1,
                                payload: None,
                            }
                        );
                    } else {
                        assert!(matches!(
                            items[1],
                            VclValue::Enum {
                                id,
                                variant_idx: 0,
                                payload: Some(_),
                            } if id == outcome_enum_id
                        ));
                    }
                }
                other => panic!("expected (Bool, Outcome) canonical value, got {other}"),
            }
        }

        // Also exercise the second-loop negative-balance rollback path via `make_closed_via_goal`.
        let admitted = admit_env(&lowered.env).unwrap();
        let transfer_id = StructId(module.find_struct("Transfer").unwrap().id.0);
        let ledger_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(0))),
                (VclValue::U64(2), VclValue::Int(BigInt::from(0))),
            ]),
        };
        let txs_in = VclValue::List {
            elem_ty: VclType::Struct(transfer_id),
            items: vec![VclValue::Struct {
                id: transfer_id,
                fields: vec![
                    VclValue::U64(1),
                    VclValue::U64(2),
                    VclValue::Int(BigInt::from(1)),
                ],
            }],
        };
        let reject_val = VclValue::Enum {
            id: outcome_enum_id,
            variant_idx: 1,
            payload: None,
        };
        let neg_goal = make_closed_via_goal(
            "settle_batch::neg_final_balance".to_string(),
            lowered.via_dec_eval_def.unwrap(),
            target_fn.version.clone(),
            &[ledger_in, txs_in],
            true,
            reject_val,
        );
        let cert = check_eval_eq(&admitted, &neg_goal, 100_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);
    }

    #[test]
    fn t12_settle_batch_no_rollback_fails_dec003_across_all_three_r5_guard_variants() {
        let base_fast =
            std::fs::read_to_string(workspace_root().join("examples/settlement/fast.vch")).unwrap();

        let variants = [
            ("no_guard", "Status::Rejected => Reject,"),
            (
                "weak_guard_nonnegative",
                "Status::Rejected if nonnegative(ledger) => Reject,",
            ),
            (
                "strong_guard_eq_old",
                "Status::Rejected if ledger == old(ledger) => Reject,",
            ),
        ];

        for (label, rejected_arm) in variants {
            // Replace only the `settle_batch_no_rollback` Rejected arm.
            let marker = "pub total fn settle_batch_no_rollback";
            let split_idx = base_fast.find(marker).unwrap();
            let (prefix, suffix) = base_fast.split_at(split_idx);
            let replaced_suffix = suffix.replacen("Status::Rejected => Reject,", rejected_arm, 1);
            let fast_src = format!("{prefix}{replaced_suffix}");

            let sources = load_settlement_sources(Some(fast_src));
            let (sm, res) = compile(&sources);
            let module = res.unwrap_or_else(|d| panic!("variant '{label}' failed compile: {d:?}"));
            let target_fn = module.find_function("settle_batch_no_rollback").unwrap();
            let dec3 = module
                .decisions
                .iter()
                .find(|d| d.name == "DEC_003")
                .unwrap();

            let mut lowered = lower_function_env(&module, &sm, target_fn.id).unwrap();
            let goal3 =
                lower_decision_goal(&module, &sm, target_fn, dec3, &mut lowered.env).unwrap();
            let admitted = admit_env(&lowered.env)
                .unwrap_or_else(|e| panic!("variant '{label}' failed admit: {e}"));

            let err = check_eval_eq(&admitted, &goal3, 100_000).unwrap_err();
            let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);
            let reject_val = VclValue::Enum {
                id: outcome_enum_id,
                variant_idx: 1,
                payload: None,
            };
            match err {
                KernelError::EvalNotEqual {
                    lhs_value,
                    rhs_value,
                    ..
                } => {
                    assert_eq!(
                        *lhs_value,
                        VclValue::Tuple(vec![VclValue::Bool(false), reject_val.clone()]),
                        "variant '{label}' must produce (false, Reject)"
                    );
                    assert_eq!(
                        *rhs_value,
                        VclValue::Tuple(vec![VclValue::Bool(true), reject_val]),
                        "variant '{label}' rhs must be (true, Reject)"
                    );
                }
                other => panic!("variant '{label}': expected EvalNotEqual, got {other:?}"),
            }
        }
    }

    #[test]
    fn t15_fault_injection_makes_no_rollback_falsely_pass_in_vcl() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let target_fn = module.find_function("settle_batch_no_rollback").unwrap();
        let dec3 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_003")
            .unwrap();
        let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);
        let expected_false_pass = VclValue::Tuple(vec![
            VclValue::Bool(true),
            VclValue::Enum {
                id: outcome_enum_id,
                variant_idx: 1,
                payload: None,
            },
        ]);

        for fault in [
            LowerFault::DropViaFramePreserve,
            LowerFault::DropInOutFinalBinding,
        ] {
            let mut lowered =
                lower_function_env_with_fault(&module, &sm, target_fn.id, fault).unwrap();
            let goal3 =
                lower_decision_goal(&module, &sm, target_fn, dec3, &mut lowered.env).unwrap();
            let admitted = admit_env(&lowered.env).unwrap();
            let cert = check_eval_eq(&admitted, &goal3, 100_000)
                .unwrap_or_else(|e| panic!("fault {fault:?} should falsely pass VCL, got {e}"));
            assert_eq!(cert.canonical_value, expected_false_pass);
        }
    }

    #[test]
    fn nested_inout_helper_map_remove_list_push_and_swapped_via_params() {
        let src = r#"
pub type Bag = Map<u64, Int>
pub enum Res { Done(Bag, List<Int>), Aborted }
pub enum Code { Ok, Fail }

contract process(xs: List<Int>, bag: Bag) -> Res

pub total fn push_and_prune(inout m: Bag, inout log: List<Int>, k: u64) -> Int {
    match m.get(k) {
        Some(v) => {
            m.remove(k);
            log.push(v);
            v
        }
        None => {
            log.push(0);
            0
        }
    }
}

pub total fn run_process(inout bag: Bag, xs: List<Int>) -> Code
    implements process(xs, old(bag)) via |c| {
        Code::Ok => Done(bag, xs),
        Code::Fail => Aborted,
    }
{
    let mut log: List<Int> = [];
    for x in xs {
        if x < 0 {
            return Code::Fail;
        }
        let k: u64 = if x == 1 { 1 } else { 2 };
        let removed = push_and_prune(inout bag, inout log, k);
        if removed > 100 {
            bag.set(k, removed);
        }
    }
    if log.len() == xs.len() {
        Code::Ok
    } else {
        Code::Fail
    }
}

pub total fn direct_ops(inout m: Bag, inout log: List<Int>) -> Int {
    let a = push_and_prune(inout m, inout log, 1);
    let b = push_and_prune(inout m, inout log, 2);
    a + b
}
"#;
        let (sm, res) = compile_single("ops.vch", src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Test `direct_ops`: nested `inout` helper call + `MapRemove` + `ListPush`.
        let direct_fn = module.find_function("direct_ops").unwrap();
        let lowered_direct = lower_function_env(&module, &sm, direct_fn.id).unwrap();
        let admitted_direct = admit_env(&lowered_direct.env).unwrap();

        let m_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(10))),
                (VclValue::U64(3), VclValue::Int(BigInt::from(30))),
            ]),
        };
        let log_in = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![],
        };
        let call_term = VclTerm::Call {
            callee: lowered_direct.target_def,
            args: vec![
                VclTerm::Lit {
                    value: m_in,
                    origin: None,
                },
                VclTerm::Lit {
                    value: log_in,
                    origin: None,
                },
            ],
            origin: None,
        };
        let (val, _) = eval_closed(&admitted_direct, &call_term, 50_000).unwrap();
        assert_eq!(
            val,
            VclValue::Tuple(vec![
                VclValue::Int(BigInt::from(10)),
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Int,
                    entries: BTreeMap::from([(VclValue::U64(3), VclValue::Int(BigInt::from(30)))]),
                },
                VclValue::List {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclValue::Int(BigInt::from(10)),
                        VclValue::Int(BigInt::from(0)),
                    ],
                },
            ])
        );

        // 2. Test `run_process`: swapped `contract_param_map` (`process(xs, old(bag))` vs `run_process(inout bag, xs)`),
        //    nested `inout` call inside a `for` loop, `MapRemove`, `ListPush`, and `via` evaluation.
        let run_fn = module.find_function("run_process").unwrap();
        let lowered_run = lower_function_env(&module, &sm, run_fn.id).unwrap();
        let admitted_run = admit_env(&lowered_run.env).unwrap();
        let dec_eval_def = lowered_run.via_dec_eval_def.unwrap();

        let xs_in = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![VclValue::Int(BigInt::from(1))],
        };
        let bag_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(42))),
                (VclValue::U64(9), VclValue::Int(BigInt::from(99))),
            ]),
        };
        let res_enum_id = EnumId(module.find_enum("Res").unwrap().id.0);
        let expected_done = VclValue::Enum {
            id: res_enum_id,
            variant_idx: 0,
            payload: Some(Box::new(VclValue::Tuple(vec![
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Int,
                    entries: BTreeMap::from([(VclValue::U64(9), VclValue::Int(BigInt::from(99)))]),
                },
                xs_in.clone(),
            ]))),
        };
        // Note contract param order is `(xs, bag)`!
        let goal = make_closed_via_goal(
            "run_process::swapped_ok".to_string(),
            dec_eval_def,
            None,
            &[xs_in, bag_in.clone()],
            true,
            expected_done,
        );
        let cert = check_eval_eq(&admitted_run, &goal, 50_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);

        // Now trigger `Code::Fail` AFTER mutating `bag` (first x=1 removes key 1, second x=-1 returns Fail without rollback)
        // -> `adapter_ok` must be `false`!
        let xs_abort = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![
                VclValue::Int(BigInt::from(1)),
                VclValue::Int(BigInt::from(-1)),
            ],
        };
        let expected_aborted = VclValue::Enum {
            id: res_enum_id,
            variant_idx: 1,
            payload: None,
        };
        let abort_goal = make_closed_via_goal(
            "run_process::dirty_abort".to_string(),
            dec_eval_def,
            None,
            &[xs_abort, bag_in],
            true,
            expected_aborted.clone(),
        );
        let err = check_eval_eq(&admitted_run, &abort_goal, 50_000).unwrap_err();
        match err {
            KernelError::EvalNotEqual {
                lhs_value,
                rhs_value,
                ..
            } => {
                assert_eq!(
                    *lhs_value,
                    VclValue::Tuple(vec![VclValue::Bool(false), expected_aborted.clone()])
                );
                assert_eq!(
                    *rhs_value,
                    VclValue::Tuple(vec![VclValue::Bool(true), expected_aborted])
                );
            }
            other => panic!("expected EvalNotEqual on dirty abort, got {other:?}"),
        }
    }

    #[test]
    fn multi_inout_early_return_and_nested_mut_scoping() {
        let src = r#"
pub enum Status { Ok, Err }

pub total fn bump(inout x: Int, delta: Int) -> Bool {
    x = x + delta;
    x > 0
}

pub total fn multi_state(inout a: Int, inout b: Int, xs: List<Int>) -> Status {
    let mut extra = 0;
    for x in xs {
        let mut step_delta = 0;
        if x > 0 {
            step_delta = x;
        }
        a = a + step_delta;
        if x < 0 {
            // `b` is NOT modified in this loop, yet must be packed on early return!
            return Status::Err;
        }
        if bump(inout extra, step_delta) {
            // keep going
        }
    }
    let bonus = {
        let mut tmp = 0;
        if extra > 0 {
            tmp = 1;
        }
        tmp
    };
    b = b + bonus;
    Status::Ok
}

pub total fn tail_inout_call(inout a: Int, delta: Int) -> Bool {
    bump(inout a, delta)
}
"#;
        let (sm, res) = compile_single("multi.vch", src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Normal execution: early return packs mutated `a` and untouched `b`.
        let multi_fn = module.find_function("multi_state").unwrap();
        let lowered = lower_function_env(&module, &sm, multi_fn.id).unwrap();
        let admitted = admit_env(&lowered.env).unwrap();
        let status_enum_id = EnumId(module.find_enum("Status").unwrap().id.0);

        let call_early = VclTerm::Call {
            callee: lowered.target_def,
            args: vec![
                VclTerm::int_lit(10),
                VclTerm::int_lit(5),
                VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclTerm::int_lit(3),
                        VclTerm::int_lit(-1),
                        VclTerm::int_lit(9),
                    ],
                    origin: None,
                },
            ],
            origin: None,
        };
        let (v_early, _) = eval_closed(&admitted, &call_early, 50_000).unwrap();
        assert_eq!(
            v_early,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 1,
                    payload: None,
                },
                VclValue::Int(BigInt::from(13)),
                VclValue::Int(BigInt::from(5)),
            ])
        );

        // 2. Normal completion: updates both `a` and `b` via local `let mut` inside loop + value block `if`.
        let call_ok = VclTerm::Call {
            callee: lowered.target_def,
            args: vec![
                VclTerm::int_lit(10),
                VclTerm::int_lit(5),
                VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![VclTerm::int_lit(3), VclTerm::int_lit(4)],
                    origin: None,
                },
            ],
            origin: None,
        };
        let (v_ok, _) = eval_closed(&admitted, &call_ok, 50_000).unwrap();
        assert_eq!(
            v_ok,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 0,
                    payload: None,
                },
                VclValue::Int(BigInt::from(17)),
                VclValue::Int(BigInt::from(6)),
            ])
        );

        // 3. Under `DropInOutFinalBinding`, early return packs entry `(10, 5)` instead of `(13, 5)`.
        let lowered_fault = lower_function_env_with_fault(
            &module,
            &sm,
            multi_fn.id,
            LowerFault::DropInOutFinalBinding,
        )
        .unwrap();
        let admitted_fault = admit_env(&lowered_fault.env).unwrap();
        let (v_fault, _) = eval_closed(&admitted_fault, &call_early, 50_000).unwrap();
        assert_eq!(
            v_fault,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 1,
                    payload: None,
                },
                VclValue::Int(BigInt::from(10)),
                VclValue::Int(BigInt::from(5)),
            ])
        );

        // 4. Tail `inout` call propagates mutation into returned state tuple.
        let tail_fn = module.find_function("tail_inout_call").unwrap();
        let lowered_tail = lower_function_env(&module, &sm, tail_fn.id).unwrap();
        let admitted_tail = admit_env(&lowered_tail.env).unwrap();
        let call_tail = VclTerm::Call {
            callee: lowered_tail.target_def,
            args: vec![VclTerm::int_lit(4), VclTerm::int_lit(3)],
            origin: None,
        };
        let (v_tail, _) = eval_closed(&admitted_tail, &call_tail, 10_000).unwrap();
        assert_eq!(
            v_tail,
            VclValue::Tuple(vec![VclValue::Bool(true), VclValue::Int(BigInt::from(7))])
        );
    }

    #[test]
    fn s0_pure_settle_model_preserves_non_inout_return_shape() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let settle_model = module.find_function("settle_model").unwrap();
        assert!(!fn_has_inout(settle_model));

        let mut lowered = lower_function_env(&module, &sm, settle_model.id).unwrap();
        assert!(lowered.via_adapter_ok_def.is_none());
        assert!(lowered.via_obs_def.is_none());
        assert!(lowered.via_dec_eval_def.is_none());

        let target_def = lowered
            .env
            .defs
            .iter()
            .find(|d| d.id == lowered.target_def)
            .unwrap();
        assert_eq!(
            target_def.ret_ty,
            VclType::Enum(EnumId(module.find_enum("Outcome").unwrap().id.0))
        );

        let dec1 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_001")
            .unwrap();
        let goal1 =
            lower_decision_goal(&module, &sm, settle_model, dec1, &mut lowered.env).unwrap();
        assert_eq!(goal1.target_def, lowered.target_def);

        let admitted = admit_env(&lowered.env).unwrap();
        let cert = check_eval_eq(&admitted, &goal1, 100_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);
    }

    #[test]
    fn k1_2_stage_c_settlement_obligations_and_single_mutations() {
        use vouch_kernel::{compute_obligation_digest, props_alpha_eq};
        use vouch_sir::compile_single;

        // 1. Settlement v1.vch produces independent `conservation`, `empty_batch`, `swap_neighbors`,
        //    and `split_two` obligations (K2.0 promotes deterministic cross-input laws to full obligations).
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let settle_model = module.find_function("settle_model").unwrap();
        let out = lower_function_env_with_obligations(&module, &sm, settle_model.id).unwrap();
        let admitted = admit_env(&out.lowered.env).unwrap();

        let ob_names: Vec<&str> = out
            .obligations
            .iter()
            .map(|o| o.id.law_name.as_str())
            .collect();
        assert_eq!(
            ob_names,
            vec!["conservation", "empty_batch", "swap_neighbors", "split_two"]
        );
        assert!(out.unsupported_obligations.is_empty());

        // Validate every generated obligation in `vouch-kernel` (0-theorem proof module).
        let empty_pm = vouch_kernel::ProofModule {
            module_name: "validate_obs".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };
        vouch_kernel::check_proof_against_obligations(&admitted, &out.obligations, &empty_pm, 1000)
            .expect("generated settlement obligations must pass kernel closed/domain validation");

        // 2. Single-mutation sensitivity + alpha-renaming invariance on a self-contained contract.
        let base_src = r#"
            total fn law_only_bonus(x: Int) -> Int { x + 1 }
            total fn guard_ok(x: Int) -> bool { x >= 0 }

            contract add_c@v1(a: Int, b: Int) -> Int
                requires guard_ok(a)

            law sum_law(a: Int, b: Int) for add_c
                requires b >= 0
            {
                law_only_bonus(add_c(a, b)) == law_only_bonus(a + b)
            }

            total fn add_impl(a: Int, b: Int) -> Int implements add_c {
                a + b
            }

            total fn add_alt(a: Int, b: Int) -> Int implements add_c {
                b + a
            }
        "#;

        let lower_ob = |src: &str, target: &str| {
            let (smap, mres) = compile_single("mut.vch", src);
            let m = mres.expect("source must compile");
            let f = m.find_function(target).expect("target fn");
            let lo = lower_function_env_with_obligations(&m, &smap, f.id).expect("lower");
            let adm = admit_env(&lo.lowered.env).expect("admit");
            assert_eq!(lo.obligations.len(), 1);
            let ob = lo.obligations[0].clone();
            let dig = compute_obligation_digest(&adm, &ob);
            (adm, ob, dig)
        };

        let (_adm_base, ob_base, dig_base) = lower_ob(base_src, "add_impl");

        // Positive alpha-renaming + whitespace/line shift: identical obligation_digest & alpha-eq!
        let alpha_src = r#"
            total fn law_only_bonus(z: Int) -> Int { z + 1 }
            total fn guard_ok(z: Int) -> bool { z >= 0 }

            contract add_c@v1(p: Int, q: Int) -> Int
                requires guard_ok(p)

            // Extra comment shifting source line numbers
            law sum_law(u: Int, v: Int) for add_c
                requires v >= 0
            {
                law_only_bonus(add_c(u, v)) == law_only_bonus(u + v)
            }

            total fn add_impl(x: Int, y: Int) -> Int implements add_c {
                x + y
            }

            total fn add_alt(a: Int, b: Int) -> Int implements add_c {
                b + a
            }
        "#;
        let (_adm_alpha, ob_alpha, dig_alpha) = lower_ob(alpha_src, "add_impl");
        assert!(props_alpha_eq(&ob_base.goal, &ob_alpha.goal));
        assert_eq!(
            dig_base, dig_alpha,
            "alpha-renaming + whitespace must preserve obligation_digest"
        );

        // Mutation 1: Law guard (`b >= 0` -> `b > 0`)
        let mut_guard = base_src.replace("requires b >= 0", "requires b > 0");
        let (_, ob_g, dig_g) = lower_ob(&mut_guard, "add_impl");
        assert!(!props_alpha_eq(&ob_base.goal, &ob_g.goal));
        assert_ne!(dig_base, dig_g);

        // Mutation 2: Parameter order in Law (`(a: Int, b: Int)` -> `(b: Int, a: Int)`)
        let mut_order =
            base_src.replace("law sum_law(a: Int, b: Int)", "law sum_law(b: Int, a: Int)");
        let (_, ob_o, dig_o) = lower_ob(&mut_order, "add_impl");
        assert!(!props_alpha_eq(&ob_base.goal, &ob_o.goal));
        assert_ne!(dig_base, dig_o);

        // Mutation 3: Target candidate (`add_impl` -> `add_alt`)
        let (_, ob_c, dig_c) = lower_ob(base_src, "add_alt");
        assert_ne!(ob_base.id, ob_c.id);
        assert_ne!(dig_base, dig_c);

        // Mutation 4: Contract version (`@v1` -> `@v2`)
        let mut_ver = base_src.replace("contract add_c@v1", "contract add_c@v2");
        let (_, ob_v, dig_v) = lower_ob(&mut_ver, "add_impl");
        assert_ne!(ob_base.id, ob_v.id);
        assert_ne!(dig_base, dig_v);

        // Mutation 5: Law-only helper definition (`x + 1` -> `x + 2`)
        let mut_helper = base_src.replace("x + 1", "x + 2");
        let (adm_h, _ob_h, dig_h) = lower_ob(&mut_helper, "add_impl");
        assert_ne!(
            _adm_base.env_digest(),
            adm_h.env_digest(),
            "law-only helper must affect env_digest"
        );
        assert_ne!(
            dig_base, dig_h,
            "law-only helper change must invalidate obligation_digest"
        );
    }

    #[test]
    fn k1_2_2_stage_a_void_statements_strict_eval_and_safe_short_circuit() {
        use vouch_kernel::KernelError;
        use vouch_sir::compile_single;

        let lower_and_admit = |src: &str, target: &str| {
            let (sm, res) = compile_single("stage_a.vch", src);
            let m = res.expect("source must compile");
            let f = m.find_function(target).expect("target fn");
            let low = lower_function_env(&m, &sm, f.id).expect("lower");
            let adm = admit_env(&low.env);
            (low, adm)
        };

        // 1. T35: discarded unit `if` inside value block preserves `u64` subtraction check.
        let (_, adm_t35) = lower_and_admit(
            "total fn g(x: u64) -> Int { let unused = { if x - 1u64 == 0u64 {} 7 }; 7 }",
            "g",
        );
        assert!(
            matches!(
                adm_t35,
                Err(KernelError::UnresolvedDomainCheck { op: "u64_sub", .. })
            ),
            "T35 must fail kernel domain admission with u64_sub, got {adm_t35:?}"
        );

        // 2. Void `if` without `else` whose `then_branch` has `Int` type (`1 / 0`) or block-let `1 / 0`.
        let (_, adm_div_expr) = lower_and_admit(
            "total fn g(x: u64) -> Int { let unused = { if x == 0u64 { 1 / 0 } 7 }; 7 }",
            "g",
        );
        assert!(
            matches!(
                adm_div_expr,
                Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
            ),
            "void if with Int div-by-zero body must be rejected: {adm_div_expr:?}"
        );
        let (_, adm_div_block) = lower_and_admit(
            "total fn g(x: u64) -> Int { let unused = { if x == 0u64 { let a = 1 / 0; } 7 }; 7 }",
            "g",
        );
        assert!(
            matches!(
                adm_div_block,
                Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
            ),
            "void if with block div-by-zero must be rejected: {adm_div_block:?}"
        );

        // 3. Void statement calling a helper whose `requires` is violated (both in value block and `for` step mode).
        let (_, adm_req_block) = lower_and_admit(
            r#"
            total fn must_pos(x: Int) -> () requires x > 0 { () }
            total fn g(x: Int) -> Int {
                let unused = { must_pos(x); 7 };
                7
            }
            "#,
            "g",
        );
        assert!(
            matches!(
                adm_req_block,
                Err(KernelError::UnresolvedCalleePrecondition { .. })
            ),
            "void call violating requires in value block must be rejected: {adm_req_block:?}"
        );

        let (_, adm_req_loop) = lower_and_admit(
            r#"
            total fn must_pos(x: Int) -> () requires x > 0 { () }
            total fn g(xs: List<Int>) -> Int {
                for x in xs {
                    must_pos(x);
                }
                7
            }
            "#,
            "g",
        );
        assert!(
            matches!(
                adm_req_loop,
                Err(KernelError::UnresolvedCalleePrecondition { .. })
            ),
            "void call violating requires in for-loop step mode must be rejected: {adm_req_loop:?}"
        );

        // 4. Safe short-circuit control: `if x != 0u64 && x - 1u64 == 0u64 {}` admits and returns 7 on 0, 1, u64::MAX.
        let (low_safe, adm_safe) = lower_and_admit(
            "total fn g(x: u64) -> Int { let unused = { if x != 0u64 && x - 1u64 == 0u64 {} 7 }; 7 }",
            "g",
        );
        let adm_safe = adm_safe.expect("guarded short-circuit void if must admit");
        for x in [0u64, 1u64, u64::MAX] {
            let (val, _) = eval_closed(
                &adm_safe,
                &VclTerm::Call {
                    callee: low_safe.target_def,
                    args: vec![VclTerm::u64_lit(x)],
                    origin: None,
                },
                10_000,
            )
            .unwrap();
            assert_eq!(val, VclValue::Int(BigInt::from(7)));
        }

        // 5. Untaken branch partial op must NOT be over-evaluated when branch is guarded.
        let (low_branch, adm_branch) = lower_and_admit(
            r#"
            total fn g(x: u64) -> Int {
                let unused = {
                    if x > 0u64 {
                        let _d = x - 1u64;
                    }
                    7
                };
                7
            }
            "#,
            "g",
        );
        let adm_branch = adm_branch.expect("guarded untaken branch must admit");
        for x in [0u64, 1u64, 42u64] {
            let (val, _) = eval_closed(
                &adm_branch,
                &VclTerm::Call {
                    callee: low_branch.target_def,
                    args: vec![VclTerm::u64_lit(x)],
                    origin: None,
                },
                10_000,
            )
            .unwrap();
            assert_eq!(val, VclValue::Int(BigInt::from(7)));
        }
    }

    #[test]
    fn k1_2_2_stage_b_partial_early_return_eval_closed_and_controls() {
        use vouch_kernel::KernelError;
        use vouch_sir::compile_single;

        let eval_u64 = |src: &str, target: &str, x: u64| {
            let (sm, res) = compile_single("stage_b.vch", src);
            let m = res.expect("source must compile");
            let f = m.find_function(target).expect("target fn");
            let low = lower_function_env(&m, &sm, f.id).expect("lower");
            let adm = admit_env(&low.env).expect("admit");
            eval_closed(
                &adm,
                &VclTerm::Call {
                    callee: low.target_def,
                    args: vec![VclTerm::u64_lit(x)],
                    origin: None,
                },
                20_000,
            )
            .unwrap()
            .0
        };

        // 1. T36 direct `eval_closed` verification: g(0) = 8, g(1) = 7.
        let t36_src = r#"
            total fn g(x: u64) -> Int {
                let unused = if x == 0u64 { return 8; } else { 7 };
                7
            }
        "#;
        assert_eq!(eval_u64(t36_src, "g", 0), VclValue::Int(BigInt::from(8)));
        assert_eq!(eval_u64(t36_src, "g", 1), VclValue::Int(BigInt::from(7)));

        // 2. Trailing underflow skipped on early return (`x - 1u64` safe on continue path; `x - 2u64` rejected).
        let trailing_ok = r#"
            total fn h(x: u64) -> Int {
                let unused = if x == 0u64 { return 8; } else { 7 };
                let _after = x - 1u64;
                7
            }
        "#;
        assert_eq!(
            eval_u64(trailing_ok, "h", 0),
            VclValue::Int(BigInt::from(8))
        );
        assert_eq!(
            eval_u64(trailing_ok, "h", 1),
            VclValue::Int(BigInt::from(7))
        );
        assert_eq!(
            eval_u64(trailing_ok, "h", 9),
            VclValue::Int(BigInt::from(7))
        );

        let trailing_bad = r#"
            total fn h_bad(x: u64) -> Int {
                let unused = if x == 0u64 { return 8; } else { 7 };
                let _after = x - 2u64;
                7
            }
        "#;
        let (sm, res) = compile_single("trailing_bad.vch", trailing_bad);
        let m = res.unwrap();
        let low = lower_function_env(&m, &sm, m.find_function("h_bad").unwrap().id).unwrap();
        assert!(matches!(
            admit_env(&low.env),
            Err(KernelError::UnresolvedDomainCheck { op: "u64_sub", .. })
        ));

        // 3. Nested early return + short-circuit `&&` with early return + `for` loop initializer return.
        let nested_src = r#"
            total fn nested(x: u64) -> Int {
                return if x == 0u64 {
                    return 8;
                } else {
                    if x == 1u64 { return 9; } else { 7 }
                };
            }
            total fn short_and(x: u64) -> Int {
                let ok = (x != 0u64) && (if x == 1u64 { return 9; } else { true });
                if ok { 1 } else { 0 }
            }
            total fn loop_init_ret(xs: List<Int>) -> Int {
                let mut acc: Int = 0;
                for item in xs {
                    let v = if item < 0 { return -1; } else { item };
                    acc = acc + v;
                }
                acc
            }
        "#;
        assert_eq!(
            eval_u64(nested_src, "nested", 0),
            VclValue::Int(BigInt::from(8))
        );
        assert_eq!(
            eval_u64(nested_src, "nested", 1),
            VclValue::Int(BigInt::from(9))
        );
        assert_eq!(
            eval_u64(nested_src, "nested", 2),
            VclValue::Int(BigInt::from(7))
        );
        assert_eq!(
            eval_u64(nested_src, "short_and", 0),
            VclValue::Int(BigInt::from(0))
        );
        assert_eq!(
            eval_u64(nested_src, "short_and", 1),
            VclValue::Int(BigInt::from(9))
        );
        assert_eq!(
            eval_u64(nested_src, "short_and", 2),
            VclValue::Int(BigInt::from(1))
        );

        let (sm_l, res_l) = compile_single("loop_ret.vch", nested_src);
        let ml = res_l.unwrap();
        let low_l =
            lower_function_env(&ml, &sm_l, ml.find_function("loop_init_ret").unwrap().id).unwrap();
        let adm_l = admit_env(&low_l.env).unwrap();
        let (v_sum, _) = eval_closed(
            &adm_l,
            &VclTerm::Call {
                callee: low_l.target_def,
                args: vec![VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclTerm::int_lit(1),
                        VclTerm::int_lit(2),
                        VclTerm::int_lit(3),
                    ],
                    origin: None,
                }],
                origin: None,
            },
            20_000,
        )
        .unwrap();
        assert_eq!(v_sum, VclValue::Int(BigInt::from(6)));
        let (v_neg, _) = eval_closed(
            &adm_l,
            &VclTerm::Call {
                callee: low_l.target_def,
                args: vec![VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclTerm::int_lit(1),
                        VclTerm::int_lit(-5),
                        VclTerm::int_lit(10),
                    ],
                    origin: None,
                }],
                origin: None,
            },
            20_000,
        )
        .unwrap();
        assert_eq!(v_neg, VclValue::Int(BigInt::from(-1)));

        // 4. Stateful (`inout` + `let mut`) partial return packs exact mutated `inout` state on both paths.
        let stateful_src = r#"
            total fn stateful_ret(x: u64, inout s: Int) -> Int {
                let mut a: Int = 1;
                let u = if x == 0u64 {
                    s = s + 10;
                    return 8;
                } else {
                    s = s + 1;
                    a = 5;
                    7
                };
                a + u + s
            }
        "#;
        let (sm_s, res_s) = compile_single("stateful.vch", stateful_src);
        let ms = res_s.unwrap();
        let low_s =
            lower_function_env(&ms, &sm_s, ms.find_function("stateful_ret").unwrap().id).unwrap();
        let adm_s = admit_env(&low_s.env).unwrap();
        let (v_early, _) = eval_closed(
            &adm_s,
            &VclTerm::Call {
                callee: low_s.target_def,
                args: vec![VclTerm::u64_lit(0), VclTerm::int_lit(100)],
                origin: None,
            },
            20_000,
        )
        .unwrap();
        assert_eq!(
            v_early,
            VclValue::Tuple(vec![
                VclValue::Int(BigInt::from(8)),
                VclValue::Int(BigInt::from(110)),
            ])
        );
        let (v_cont, _) = eval_closed(
            &adm_s,
            &VclTerm::Call {
                callee: low_s.target_def,
                args: vec![VclTerm::u64_lit(1), VclTerm::int_lit(100)],
                origin: None,
            },
            20_000,
        )
        .unwrap();
        assert_eq!(
            v_cont,
            VclValue::Tuple(vec![
                VclValue::Int(BigInt::from(113)),
                VclValue::Int(BigInt::from(101)),
            ])
        );

        // 5. Strict left-to-right operand ordering: earlier partial op MUST run even if later operand returns;
        //    earlier return MUST skip later partial op.
        let order_ok = r#"
            total fn ok_ord(x: u64) -> Int {
                let t = (if x == 0u64 { return 8; } else { 7 }, x - 1u64);
                t.0
            }
        "#;
        assert_eq!(
            eval_u64(order_ok, "ok_ord", 0),
            VclValue::Int(BigInt::from(8))
        );
        assert_eq!(
            eval_u64(order_ok, "ok_ord", 1),
            VclValue::Int(BigInt::from(7))
        );

        let order_bad = r#"
            total fn bad_ord(x: u64) -> Int {
                let t = (x - 1u64, if x == 0u64 { return 8; } else { 7 });
                t.1
            }
        "#;
        let (sm_ob, res_ob) = compile_single("bad_ord.vch", order_bad);
        let mob = res_ob.unwrap();
        let low_ob =
            lower_function_env(&mob, &sm_ob, mob.find_function("bad_ord").unwrap().id).unwrap();
        assert!(matches!(
            admit_env(&low_ob.env),
            Err(KernelError::UnresolvedDomainCheck { op: "u64_sub", .. })
        ));

        // 6. Early return inside a `match` guard fails closed with `UnsupportedImperativeControlFlow`.
        let guard_ret = r#"
            total fn guard_bad(x: u64) -> Int {
                match x {
                    n if (if n == 0u64 { return 8; } else { true }) => 7,
                    _ => 0,
                }
            }
        "#;
        let (sm_g, res_g) = compile_single("guard_ret.vch", guard_ret);
        let mg = res_g.unwrap();
        let err_g = lower_function_env(&mg, &sm_g, mg.find_function("guard_bad").unwrap().id);
        assert!(matches!(
            err_g,
            Err(LowerError::UnsupportedImperativeControlFlow { .. })
        ));
    }

    #[test]
    fn k1_2_2_stage_d_id_allocator_small_cap_exhaustion_and_lifted_order() {
        use vouch_front::span::{FileId, Span};
        use vouch_sir::{SirFnId, compile_single};

        let dummy_span = Span {
            file_id: FileId(0),
            start: 0,
            end: 0,
        };

        // 1. Unit-test `IdAllocator`: skip occupied, wrap past max_id (both 0 free & 0 occupied), exhaust.
        let mut alloc = IdAllocator::new("TestId", [0u32, 2u32].into_iter().collect(), 2, 3);
        assert_eq!(alloc.alloc(dummy_span).unwrap(), 3);
        assert_eq!(alloc.alloc(dummy_span).unwrap(), 1);
        assert!(matches!(
            alloc.alloc(dummy_span),
            Err(LowerError::IdSpaceExhausted { kind: "TestId", .. })
        ));

        let mut wrap_zero_free = IdAllocator::new("WrapId", [2u32].into_iter().collect(), 3, 3);
        assert_eq!(wrap_zero_free.alloc(dummy_span).unwrap(), 3);
        assert_eq!(wrap_zero_free.alloc(dummy_span).unwrap(), 0);
        assert_eq!(wrap_zero_free.alloc(dummy_span).unwrap(), 1);
        assert!(matches!(
            wrap_zero_free.alloc(dummy_span),
            Err(LowerError::IdSpaceExhausted { kind: "WrapId", .. })
        ));

        // 2. Small-cap exhaustion across candidate/closure, Law obligation, DEC, and synthetic LocalId.
        let src = r#"
            contract c(xs: List<Int>) -> List<Int>
            law id_law(xs: List<Int>) for c {
                c(xs).len() == xs.map(|z| z + 9).len()
            }
            total fn g(xs: List<Int>) -> List<Int> implements c {
                xs.map(|x| x + 1).map(|y| y + 2)
            }
            decision D1 for c {
                input: ([1, 2]),
                expect: [1, 2].map(|w| w + 3),
            }
        "#;
        let (sm, res) = compile_single("stage_d.vch", src);
        let module = res.unwrap();
        let g = module.find_function("g").unwrap();

        // Candidate closure DefId exhaustion (max_def_id = 1 allows only 0 and 1, g takes 0, 2nd closure exhausts).
        let err_cand_def = lower_function_env_inner(
            &module,
            &sm,
            g.id,
            LowerFault::None,
            IdLimits {
                max_def_id: 1,
                max_var_id: u32::MAX,
                max_local_id: u32::MAX,
            },
        );
        assert!(matches!(
            err_cand_def,
            Err(LowerError::IdSpaceExhausted { kind: "DefId", .. })
        ));

        // Law obligation VarId/DefId exhaustion must propagate as `Err(IdSpaceExhausted)`, not `unsupported_obligations`.
        let err_law_def = lower_function_env_with_obligations_inner(
            &module,
            &sm,
            g.id,
            IdLimits {
                max_def_id: 2, // 0=g, 1=map0, 2=map1 -> law's map2 exhausts!
                max_var_id: u32::MAX,
                max_local_id: u32::MAX,
            },
        );
        assert!(matches!(
            err_law_def,
            Err(LowerError::IdSpaceExhausted { kind: "DefId", .. })
        ));

        // DEC lowering exhaustion when decision expression lifts a closure.
        let mut normal_low = lower_function_env(&module, &sm, g.id).unwrap();
        let dec = &module.decisions[0];
        let err_dec = lower_decision_goal_inner(
            &module,
            &sm,
            g,
            dec,
            &mut normal_low.env,
            None,
            IdLimits {
                max_def_id: 0, // 0 is already used by g
                max_var_id: u32::MAX,
                max_local_id: u32::MAX,
            },
        );
        assert!(matches!(
            err_dec,
            Err(LowerError::IdSpaceExhausted { kind: "DefId", .. })
        ));

        // Synthetic LocalId avoids colliding with existing module locals (including at `0x8000_0000`)
        // and errors cleanly when capped.
        let mut synth_at_base = IdAllocator::new(
            "LocalId",
            [0x8000_0000u32].into_iter().collect(),
            0x8000_0000,
            u32::MAX,
        );
        assert_eq!(synth_at_base.alloc(dummy_span).unwrap(), 0x8000_0001);

        let (sm_io, res_io) = compile_single(
            "inout.vch",
            "total fn inc(inout x: Int) -> Int { x = x + 1; x }",
        );
        let mod_io = res_io.unwrap();
        let inc_id = mod_io.find_function("inc").unwrap().id;
        let old_param_id = mod_io.functions[0].params[0].id;
        assert!(
            collect_all_module_local_ids(&mod_io).contains(&old_param_id.0),
            "collector must record existing parameter LocalIds"
        );
        let err_synth = lower_function_env_inner(
            &mod_io,
            &sm_io,
            inc_id,
            LowerFault::DropInOutFinalBinding,
            IdLimits {
                max_def_id: u32::MAX,
                max_var_id: u32::MAX,
                max_local_id: 0, // 0 is already occupied by `x`
            },
        );
        assert!(matches!(
            err_synth,
            Err(LowerError::IdSpaceExhausted {
                kind: "LocalId",
                ..
            })
        ));
        // Clean check: also test non-exhausted small cap succeeds cleanly.
        let ok_synth = lower_function_env_inner(
            &mod_io,
            &sm_io,
            inc_id,
            LowerFault::DropInOutFinalBinding,
            IdLimits {
                max_def_id: u32::MAX,
                max_var_id: u32::MAX,
                max_local_id: 1,
            },
        );
        assert!(ok_synth.is_ok());

        // 3. Target closures stay strictly before Law-only closures in `lifted_by_kind`,
        //    and remain order-stable across `u32::MAX` wraparound even when `0` is occupied!
        let with_ob = lower_function_env_with_obligations(&module, &sm, g.id).unwrap();
        let target_maps = &normal_low.lifted_by_kind["map"];
        let with_law_maps = &with_ob.lowered.lifted_by_kind["map"];
        assert_eq!(target_maps.len(), 2);
        assert_eq!(with_law_maps.len(), 3);
        assert_eq!(&with_law_maps[..2], &target_maps[..]);

        let (sm_w, res_w) = compile_single(
            "wrap_zero_used.vch",
            r#"
            total fn keep_zero(x: Int) -> Int { x }
            total fn g(xs: List<Int>) -> List<Int> { xs.map(|x| x + 1).map(|y| y + 2) }
            "#,
        );
        let mut mw = res_w.unwrap();
        mw.functions[0].id = SirFnId(0);
        mw.functions[1].id = SirFnId(u32::MAX - 1000);
        let low_w = lower_function_env(&mw, &sm_w, SirFnId(u32::MAX - 1000)).unwrap();
        assert_eq!(
            low_w.lifted_by_kind["map"],
            vec![DefId(u32::MAX), DefId(1)],
            "wraparound with DefId(0) occupied must allocate [u32::MAX, 1] in lifting order"
        );
    }

    #[test]
    fn k1_2_2_followup_t40_t41_t43_t44_guard_writes_iterative_list_and_dec_prefix() {
        use vouch_sir::compile_single;

        // 1. T40 / T41: mutating outer `let mut` or `inout` (directly or via `inout` call)
        //    inside a `match` guard fails closed across all match lowering contexts.
        for (label, src) in [
            (
                "t40_step_match_guard_assign",
                r#"total fn g(x: u64) -> Int {
                    let mut y: Int = 7;
                    let u = match x { _ if { y = 8; true } => { return y; }, _ => 0, };
                    8
                }"#,
            ),
            (
                "t41_value_match_guard_assign",
                r#"total fn g(x: u64) -> Int {
                    let mut y: Int = 7;
                    let u = match x { _ if { y = 8; false } => 0, _ => 0, };
                    y
                }"#,
            ),
            (
                "fn_tail_match_guard_assign",
                r#"total fn g(x: u64) -> Int {
                    let mut y: Int = 7;
                    match x { _ if { y = 8; true } => y, _ => 0 }
                }"#,
            ),
            (
                "loop_step_match_guard_assign",
                r#"total fn g(xs: List<u64>) -> Int {
                    let mut y: Int = 7;
                    for x in xs {
                        match x { _ if { y = 8; true } => { return y; }, _ => {} }
                    }
                    y
                }"#,
            ),
            (
                "guard_inout_call",
                r#"
                total fn bump(inout z: Int) -> bool { z = z + 1; true }
                total fn g(x: u64, inout y: Int) -> Int {
                    match x { _ if bump(inout y) => y, _ => 0 }
                }"#,
            ),
        ] {
            let (sm, res) = compile_single("guard_mut.vch", src);
            let m = res.unwrap_or_else(|e| panic!("{label}: compile failed: {e:?}"));
            let f = m.find_function("g").unwrap();
            let err = lower_function_env(&m, &sm, f.id);
            assert!(
                matches!(
                    err,
                    Err(LowerError::UnsupportedImperativeControlFlow { .. })
                ),
                "{label}: expected UnsupportedImperativeControlFlow, got {:?}",
                err.err()
            );
        }

        // Positive control: guard with strictly local `let mut` (no write to outer state) is allowed.
        let pure_local_guard = r#"
            total fn g(x: u64) -> Int {
                let mut outer: Int = 7;
                let u = match x {
                    n if { let mut tmp: Int = 0; tmp = 1; n == 0u64 && tmp == 1 } => { return 8; },
                    _ => 0,
                };
                outer + u
            }
        "#;
        let (sm_pg, res_pg) = compile_single("pure_guard.vch", pure_local_guard);
        let mpg = res_pg.unwrap();
        let low_pg = lower_function_env(&mpg, &sm_pg, mpg.find_function("g").unwrap().id).unwrap();
        let adm_pg = admit_env(&low_pg.env).unwrap();
        let (v0, _) = eval_closed(
            &adm_pg,
            &VclTerm::Call {
                callee: low_pg.target_def,
                args: vec![VclTerm::u64_lit(0)],
                origin: None,
            },
            10_000,
        )
        .unwrap();
        let (v1, _) = eval_closed(
            &adm_pg,
            &VclTerm::Call {
                callee: low_pg.target_def,
                args: vec![VclTerm::u64_lit(1)],
                origin: None,
            },
            10_000,
        )
        .unwrap();
        assert_eq!(v0, VclValue::Int(BigInt::from(8)));
        assert_eq!(v1, VclValue::Int(BigInt::from(7)));

        // 2. T43: iterative list lowering handles 1,024-item lists whether the returning item is
        //    first or last without stack overflow.
        let ones = vec!["1"; 1023].join(", ");
        for (label, list_src) in [
            (
                "first_returns",
                format!("[if x == 0u64 {{ return 7; }} else {{ 2 }}, {ones}]"),
            ),
            (
                "last_returns",
                format!("[{ones}, if x == 0u64 {{ return 7; }} else {{ 2 }}]"),
            ),
        ] {
            let src = format!("total fn g(x: u64) -> Int {{ let l = {list_src}; l.len() }}");
            let (sm_l, res_l) = compile_single("big_list.vch", &src);
            let ml = res_l.unwrap();
            let low_l = lower_function_env(&ml, &sm_l, ml.find_function("g").unwrap().id)
                .unwrap_or_else(|e| panic!("{label}: lower failed: {e}"));
            let adm_l = admit_env(&low_l.env).unwrap();
            let (r0, _) = eval_closed(
                &adm_l,
                &VclTerm::Call {
                    callee: low_l.target_def,
                    args: vec![VclTerm::u64_lit(0)],
                    origin: None,
                },
                50_000,
            )
            .unwrap();
            let (r1, _) = eval_closed(
                &adm_l,
                &VclTerm::Call {
                    callee: low_l.target_def,
                    args: vec![VclTerm::u64_lit(1)],
                    origin: None,
                },
                50_000,
            )
            .unwrap();
            assert_eq!(r0, VclValue::Int(BigInt::from(7)), "{label} x=0");
            assert_eq!(r1, VclValue::Int(BigInt::from(1024)), "{label} x=1");
        }

        // 3. T44: DEC-only closures use `dec_lifted$` so neither `lower_decision_goal` nor
        //    `lower_decision_goal_for_env` pollutes or desynchronizes `LoweredEnv.lifted_by_kind`.
        let dec_src = r#"
            contract demo(xs: List<Int>) -> List<Int>
            total fn g(xs: List<Int>) -> List<Int> implements demo {
                xs.map(|x| x + 1)
            }
            decision DEC_G for demo@v1 {
                input: ([1].map(|i| i + 2)),
                expect: [4],
                rationale: "closure inside DEC input",
            }
        "#;
        let (sm_d, res_d) = compile_single("dec_closure.vch", dec_src);
        let md = res_d.unwrap();
        let gd = md.find_function("g").unwrap();
        for full in [true, false] {
            let mut low = lower_function_env(&md, &sm_d, gd.id).unwrap();
            let orig_lifted = low.lifted_by_kind.clone();
            assert_eq!(orig_lifted["map"].len(), 1);
            let goal = if full {
                lower_decision_goal_for_env(&md, &sm_d, gd, &md.decisions[0], &mut low).unwrap()
            } else {
                lower_decision_goal(&md, &sm_d, gd, &md.decisions[0], &mut low.env).unwrap()
            };
            assert_eq!(
                low.lifted_by_kind, orig_lifted,
                "DEC lowering (full={full}) must not mutate or desync target lifted_by_kind"
            );
            assert!(
                low.env
                    .defs
                    .iter()
                    .any(|d| d.name.starts_with("dec_lifted$map$")),
                "DEC closure must use dedicated dec_lifted$ prefix"
            );
            let adm = admit_env(&low.env).unwrap();
            check_eval_eq(&adm, &goal, 10_000).unwrap();
        }
    }

    #[test]
    fn k1_2_2_t45_t46_dec_helper_lowering_and_id_reservation() {
        // 1. Padding 99 functions places `expected` at FnId(100) and `leaf` at FnId(101).
        //    DEC input uses a closure (`[1].map(|i| i + 2)`), DEC expect calls `expected(1)`,
        //    and `expected` calls both a transitive helper `leaf` and a closure inside `expected`.
        let mut src = String::from(
            "contract demo(xs: List<Int>) -> Int\n\
             total fn g(xs: List<Int>) -> Int implements demo { xs.sum() }\n",
        );
        for i in 0..99 {
            src.push_str(&format!("total fn pad{i}(v: Int) -> Int {{ v }}\n"));
        }
        src.push_str(
            r#"
            total fn expected(x: Int) -> Int { [x].map(|a| a + 1).sum() + leaf(x) }
            total fn leaf(x: Int) -> Int { x }
            decision DEC_OK for demo@v1 {
                input: ([1].map(|i| i + 2)),
                expect: expected(1),
                rationale: "expected(1) == 2 + 1 == 3 == [3].sum()",
            }
            decision DEC_BAD for demo@v1 {
                input: ([1].map(|i| i + 2)),
                expect: expected(2),
                rationale: "expected(2) == 3 + 2 == 5 != 3",
            }
        "#,
        );
        let (sm, res) = compile_single("dec_collision.vch", &src);
        let module = res.unwrap();
        let g = module.find_function("g").unwrap();
        let expected_fn = module.find_function("expected").unwrap();
        assert_eq!(expected_fn.id.0, 100);

        let mut low = lower_function_env(&module, &sm, g.id).unwrap();
        let orig_lifted = low.lifted_by_kind.clone();
        let g_ok = lower_decision_goal_for_env(&module, &sm, g, &module.decisions[0], &mut low)
            .expect("DEC helper + transitive callee must lower without DefId collision");
        let g_bad = lower_decision_goal_for_env(&module, &sm, g, &module.decisions[1], &mut low)
            .expect("second DEC goal must also lower cleanly");
        assert_eq!(low.lifted_by_kind, orig_lifted);

        // Ensure `expected` retained its exact `DefId(100)` and wasn't overwritten by a DEC closure.
        let def100 = low
            .env
            .defs
            .iter()
            .find(|d| d.id == DefId(100))
            .expect("expected DefId(100) must be present");
        assert_eq!(def100.name, "expected");

        let adm = admit_env(&low.env).expect("env with DEC helpers must admit cleanly");
        let cert = check_eval_eq(&adm, &g_ok, 10_000).expect("DEC_OK must verify");
        assert_eq!(cert.canonical_value, VclValue::Int(BigInt::from(3)));
        assert!(matches!(
            check_eval_eq(&adm, &g_bad, 10_000),
            Err(vouch_kernel::KernelError::EvalNotEqual { .. })
        ));

        // 2. A `plain fn` referenced by a DEC must still fail closed (`PlainFunctionNotAdmissible`).
        let plain_src = r#"
            contract demo(x: Int) -> Int
            total fn g(x: Int) -> Int implements demo { x }
            fn helper(x: Int) -> Int { x }
            decision DEC_PLAIN for demo@v1 {
                input: (1),
                expect: helper(1),
                rationale: "plain helper not admissible",
            }
        "#;
        let (sm_p, res_p) = compile_single("dec_plain.vch", plain_src);
        let mp = res_p.unwrap();
        let gp = mp.find_function("g").unwrap();
        let mut low_p = lower_function_env(&mp, &sm_p, gp.id).unwrap();
        assert!(matches!(
            lower_decision_goal_for_env(&mp, &sm_p, gp, &mp.decisions[0], &mut low_p),
            Err(LowerError::PlainFunctionNotAdmissible { .. })
        ));
    }

    #[test]
    fn k2_0_t55_expect_where_direct_via_and_t47_self_ref() {
        use vouch_kernel::{check_eval_pred, check_proof_against_obligations};

        // 1. Direct `@nondet` multi-solution `plan` with `expect_where`:
        //    both `plan_canonical` and `plan_alt` produce distinct values and pass `check_eval_pred`,
        //    while `plan_buggy_overdraft` fails `check_eval_pred`.
        let plan_src = r#"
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

            @nondet
            contract plan@v1(before: Ledger, target: Ledger) -> List<Transfer>
                requires nonnegative(before)
                requires nonnegative(target)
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
                ) && steps.map(|t| t.amount).sum() == 150 && steps.len() <= 3,
                rationale: "multi-solution plan with closure inside expect_where",
            }

            pub total fn plan_canonical(before: Ledger, target: Ledger) -> List<Transfer>
                implements plan
            {
                [
                    Transfer { from: 1, to: 3, amount: 80 },
                    Transfer { from: 1, to: 4, amount: 20 },
                    Transfer { from: 2, to: 4, amount: 50 },
                ]
            }

            pub total fn plan_alt(before: Ledger, target: Ledger) -> List<Transfer>
                implements plan
            {
                [
                    Transfer { from: 1, to: 4, amount: 70 },
                    Transfer { from: 1, to: 3, amount: 30 },
                    Transfer { from: 2, to: 3, amount: 50 },
                ]
            }

            pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
                implements plan
            {
                [
                    Transfer { from: 1, to: 3, amount: 80 },
                    Transfer { from: 1, to: 4, amount: 21 },
                    Transfer { from: 2, to: 4, amount: 49 },
                    Transfer { from: 2, to: 1, amount: 1 },
                ]
            }
        "#;
        let (sm, res) = compile_single("plan_where.vch", plan_src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
        let dec = &module.decisions[0];

        let mut canonical_vals = Vec::new();
        for fn_name in ["plan_canonical", "plan_alt"] {
            let f = module.find_function(fn_name).unwrap();
            let mut lowered = lower_function_env(&module, &sm, f.id).unwrap();
            let orig_lifted = lowered.lifted_by_kind.clone();
            // Legacy `lower_decision_goal` rejects `expect_where`.
            assert!(lower_decision_goal_for_env(&module, &sm, f, dec, &mut lowered).is_err());

            let goal = lower_decision_goal_any_for_env(&module, &sm, f, dec, &mut lowered)
                .expect("lower_decision_goal_any_for_env succeeds on expect_where");
            assert_eq!(
                lowered.lifted_by_kind, orig_lifted,
                "expect_where closures must use dec_lifted$ and keep lifted_by_kind untouched"
            );
            assert!(
                lowered
                    .env
                    .defs
                    .iter()
                    .any(|d| d.name.starts_with("dec_lifted$map$"))
            );
            let LoweredDecisionGoal::EvalPred(pred_goal) = goal else {
                panic!("expected EvalPred goal for expect_where");
            };
            let adm = admit_env(&lowered.env).unwrap();
            let cert = check_eval_pred(&adm, &pred_goal, 50_000)
                .unwrap_or_else(|e| panic!("{fn_name} must pass check_eval_pred: {e}"));
            assert_eq!(cert.vcl_version, VCL_VERSION);
            canonical_vals.push(cert.canonical_value);
        }
        assert_ne!(
            canonical_vals[0], canonical_vals[1],
            "distinct multi-solution candidates must preserve distinct canonical_values"
        );

        let buggy = module.find_function("plan_buggy_overdraft").unwrap();
        let mut low_bug = lower_function_env(&module, &sm, buggy.id).unwrap();
        let LoweredDecisionGoal::EvalPred(bug_goal) =
            lower_decision_goal_any_for_env(&module, &sm, buggy, dec, &mut low_bug).unwrap()
        else {
            panic!("expected EvalPred");
        };
        let adm_bug = admit_env(&low_bug.env).unwrap();
        assert!(matches!(
            check_eval_pred(&adm_bug, &bug_goal, 50_000),
            Err(KernelError::EvalNotEqual { .. })
        ));

        // 2. `via` candidate with `expect_where`: clean candidate passes, dirty rollback fails!
        let via_where_src = r#"
            pub enum Status { Committed, Rejected }
            pub enum Outcome { Commit(Int), Reject }

            @nondet
            contract adjust(x: Int) -> Outcome

            decision DEC_ADJ for adjust@v1 {
                input: (10),
                expect_where: |out| match out {
                    Outcome::Commit(v) => v >= 12 && v <= 20,
                    Outcome::Reject => true,
                },
                rationale: "accepts Commit(12..=20) or clean Reject",
            }

            pub total fn adjust_ok(inout x: Int) -> Status
                implements adjust(old(x)) via |s| {
                    Status::Committed => Outcome::Commit(x),
                    Status::Rejected => Outcome::Reject,
                }
            {
                x = x + 5;
                Status::Committed
            }

            pub total fn adjust_dirty_reject(inout x: Int) -> Status
                implements adjust(old(x)) via |s| {
                    Status::Committed => Outcome::Commit(x),
                    Status::Rejected => Outcome::Reject,
                }
            {
                x = x + 5;
                Status::Rejected
            }

            pub total fn adjust_bad_value(inout x: Int) -> Status
                implements adjust(old(x)) via |s| {
                    Status::Committed => Outcome::Commit(x),
                    Status::Rejected => Outcome::Reject,
                }
            {
                x = x + 1;
                Status::Committed
            }
        "#;
        let (sm_v, res_v) = compile_single("via_where.vch", via_where_src);
        let mod_v = res_v.unwrap();
        let dec_v = &mod_v.decisions[0];

        let ok_fn = mod_v.find_function("adjust_ok").unwrap();
        let mut low_ok = lower_function_env(&mod_v, &sm_v, ok_fn.id).unwrap();
        let LoweredDecisionGoal::EvalPred(ok_goal) =
            lower_decision_goal_any_for_env(&mod_v, &sm_v, ok_fn, dec_v, &mut low_ok).unwrap()
        else {
            panic!("expected EvalPred");
        };
        assert_eq!(ok_goal.target_def, low_ok.via_dec_eval_def.unwrap());
        let adm_ok = admit_env(&low_ok.env).unwrap();
        let cert_ok = check_eval_pred(&adm_ok, &ok_goal, 10_000).unwrap();
        assert_eq!(cert_ok.vcl_version, VCL_VERSION);

        for bad_name in ["adjust_dirty_reject", "adjust_bad_value"] {
            let bf = mod_v.find_function(bad_name).unwrap();
            let mut low_b = lower_function_env(&mod_v, &sm_v, bf.id).unwrap();
            let LoweredDecisionGoal::EvalPred(b_goal) =
                lower_decision_goal_any_for_env(&mod_v, &sm_v, bf, dec_v, &mut low_b).unwrap()
            else {
                panic!("expected EvalPred");
            };
            let adm_b = admit_env(&low_b.env).unwrap();
            assert!(
                matches!(
                    check_eval_pred(&adm_b, &b_goal, 10_000),
                    Err(KernelError::EvalNotEqual { .. })
                ),
                "{bad_name} must fail check_eval_pred"
            );
        }

        // 3. T47 transitive self-reference ban in `expect_where` predicate!
        let self_ref_src = r#"
            @nondet
            contract c(x: Int) -> Int
            pub total fn cand(x: Int) -> Int implements c { x + 1 }
            pub total fn sneaky(x: Int) -> Int { cand(x) }
            decision DEC_SNEAKY for c@v1 {
                input: (5),
                expect_where: |y| y == sneaky(5),
                rationale: "transitively calls cand via sneaky -> must be rejected by T47",
            }
        "#;
        let (sm_s, res_s) = compile_single("t47_where.vch", self_ref_src);
        let mod_s = res_s.unwrap();
        let cand_s = mod_s.find_function("cand").unwrap();
        let mut low_s = lower_function_env(&mod_s, &sm_s, cand_s.id).unwrap();
        let LoweredDecisionGoal::EvalPred(s_goal) =
            lower_decision_goal_any_for_env(&mod_s, &sm_s, cand_s, &mod_s.decisions[0], &mut low_s)
                .unwrap()
        else {
            panic!("expected EvalPred");
        };
        let adm_s = admit_env(&low_s.env).unwrap();
        assert!(matches!(
            check_eval_pred(&adm_s, &s_goal, 10_000),
            Err(KernelError::GoalBindingMismatch { .. })
        ));

        // 4. Also verify `check_proof_against_obligations` accepts generated `ContractEnsures`
        //    for `plan_canonical`!
        let plan_can = module.find_function("plan_canonical").unwrap();
        let plan_obs = lower_function_env_with_obligations(&module, &sm, plan_can.id).unwrap();
        let adm_plan = admit_env(&plan_obs.lowered.env).unwrap();
        assert_eq!(plan_obs.obligations.len(), 1);
        assert_eq!(
            plan_obs.obligations[0].id.property_kind,
            PropertyKind::ContractEnsures
        );
        assert_eq!(
            plan_obs.obligations[0].id.theorem_key(),
            "plan_canonical::ensures::ensures_0"
        );
        let empty_pm = vouch_kernel::ProofModule {
            module_name: "validate_plan_obs".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };
        check_proof_against_obligations(&adm_plan, &plan_obs.obligations, &empty_pm, 1000)
            .expect("plan ContractEnsures obligation must pass kernel validation");
    }

    #[test]
    fn k2_0_t57_t58_obligations_ensures_adapter_ok_checker_soundness_and_via_laws() {
        use vouch_kernel::check_proof_against_obligations;

        let empty_pm = vouch_kernel::ProofModule {
            module_name: "validate_k2_obs".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };

        // 1. T58: `settle_batch` (`via`) generates `AdapterOk` + all 4 `via` `ContractLaw` obligations!
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();

        let settle_model = module.find_function("settle_model").unwrap();
        let low_plain_model = lower_function_env(&module, &sm, settle_model.id).unwrap();
        let out_model = lower_function_env_with_obligations(&module, &sm, settle_model.id).unwrap();
        assert_eq!(
            low_plain_model.lifted_by_kind, out_model.lowered.lifted_by_kind,
            "settle_model lifted_by_kind must be 100% preserved"
        );
        let adm_plain_model = admit_env(&low_plain_model.env).unwrap();
        let adm_ob_model = admit_env(&out_model.lowered.env).unwrap();
        assert_eq!(
            adm_plain_model
                .get(low_plain_model.target_def)
                .unwrap()
                .digest,
            adm_ob_model
                .get(out_model.lowered.target_def)
                .unwrap()
                .digest,
            "settle_model target_digest must be 100% preserved"
        );

        let settle_batch = module.find_function("settle_batch").unwrap();
        let out_batch = lower_function_env_with_obligations(&module, &sm, settle_batch.id).unwrap();
        let adm_batch = admit_env(&out_batch.lowered.env).unwrap();
        let batch_display_ids: Vec<String> = out_batch
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            batch_display_ids,
            vec![
                "adapter_ok:settle@settle_batch",
                "law:settle/conservation@settle_batch",
                "law:settle/empty_batch@settle_batch",
                "law:settle/swap_neighbors@settle_batch",
                "law:settle/split_two@settle_batch",
            ]
        );
        assert!(out_batch.unsupported_obligations.is_empty());
        check_proof_against_obligations(&adm_batch, &out_batch.obligations, &empty_pm, 1000)
            .expect("all 5 settle_batch K2 obligations must pass kernel validation");

        // 2. T57 + T58: `@verify` candidate generates `ContractEnsures`, `AdapterOk` (when `via`),
        //    `CheckerSoundness` (for both `ensures` and pointwise `law`), and `ContractLaw`,
        //    while `SingleCallUninverted` remains in `unsupported_obligations`.
        let verify_src = r#"
            pub enum Raw { Ok(Int), Err }
            pub enum Out { Val(Int), Fail }

            pub total fn check_out(x: Int, y: Out) -> bool {
                match y {
                    Out::Val(v) => v >= x,
                    Out::Fail => false,
                }
            }

            contract bump@v1(x: Int) -> Out
                requires x >= 0
                ensures |y| match y {
                    Out::Val(v) => v >= x,
                    Out::Fail => false,
                }

            law nonneg_out(x: Int) for bump@v1 {
                match bump(x) {
                    Out::Val(v) => v >= 0,
                    Out::Fail => false,
                }
            }

            law uninverted_call(x: Int) for bump@v1 {
                match bump(x + 1) {
                    Out::Val(v) => v >= 0,
                    Out::Fail => false,
                }
            }

            pub total fn bump_fallback(inout x: Int) -> Raw
                implements bump(old(x)) via |r| {
                    Raw::Ok(v) => Out::Val(v),
                    Raw::Err => Out::Fail,
                }
            {
                x = x + 1;
                Raw::Ok(x)
            }

            @verify(witness = check_out, fallback = bump_fallback)
            pub total fn bump_guarded(inout x: Int) -> Raw
                implements bump(old(x)) via |r| {
                    Raw::Ok(v) => Out::Val(v),
                    Raw::Err => Out::Fail,
                }
            {
                x = x + 2;
                Raw::Ok(x)
            }
        "#;
        let (sm_v, res_v) = compile_single("verify_obs.vch", verify_src);
        let mod_v = res_v.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
        let guarded = mod_v.find_function("bump_guarded").unwrap();
        let out_g = lower_function_env_with_obligations(&mod_v, &sm_v, guarded.id).unwrap();
        let adm_g = admit_env(&out_g.lowered.env).unwrap();

        let ids: Vec<String> = out_g
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            ids,
            vec![
                "ensures:bump@v1/ensures_0@bump_guarded",
                "adapter_ok:bump@v1@bump_guarded",
                "checker_soundness:bump@v1/ensures_0@bump_guarded",
                "checker_soundness:bump@v1/nonneg_out@bump_guarded",
                "law:bump@v1/nonneg_out@bump_guarded",
            ]
        );
        assert_eq!(out_g.unsupported_obligations.len(), 1);
        assert_eq!(out_g.unsupported_obligations[0].law_name, "uninverted_call");

        check_proof_against_obligations(&adm_g, &out_g.obligations, &empty_pm, 1000)
            .expect("all guarded via + CheckerSoundness obligations must pass kernel validation");
    }

    #[test]
    fn k2_2_checked_site_numbering_obligations_auto_discharge_and_reachability() {
        let src = r#"
            pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
            pub total fn is_nonzero(x: Int) -> bool { x != 0 }
            pub total fn is_pair_sorted(xs: List<Int>) -> bool {
                match xs.get(0) {
                    Some(a) => match xs.get(1) {
                        Some(b) => a <= b,
                        None => true,
                    },
                    None => true,
                }
            }

            pub type NonNegInt = Checked<Int, is_nonneg>
            pub type NonZeroInt = Checked<Int, is_nonzero>
            pub type SortedPair = Checked<List<Int>, is_pair_sorted>

            pub struct BoxedNonNeg {
                pub item: NonNegInt,
            }

            // 1. Auto-discharged by PathFacts (`x != 0`) and closed constant (`0`):
            pub total fn nonzero_or_none(x: Int) -> Option<NonZeroInt> {
                if x == 0 {
                    None
                } else {
                    Some(Checked::<Int, is_nonzero>::from_proved(x))
                }
            }

            // 2. Downstream division safety discharged purely via Checked<Int, is_nonzero> param:
            pub total fn safe_div(a: Int, nz: NonZeroInt) -> Int {
                a / nz.value()
            }

            // 3. Multi-site un-auto-discharged function: site #0 and site #1:
            pub total fn pair_sorted(a: Int, b: Int) -> SortedPair {
                if a <= b {
                    SortedPair::from_proved([a, b])
                } else {
                    SortedPair::from_proved([b, a])
                }
            }

            // 4. Per-VclDef site_id isolation across lifted closures:
            //    outer has site #0, lifted map closure gets its own site #0, outer continues at site #1!
            pub total fn outer_with_closure(a: Int, b: Int, xs: List<Int>) -> (NonNegInt, List<NonNegInt>, NonNegInt) {
                let first = NonNegInt::from_proved(a * a);
                let mapped = xs.map(|x| NonNegInt::from_proved(x * x));
                let second = NonNegInt::from_proved(b * b);
                (first, mapped, second)
            }

            // 5. Contract with Checked types + CheckedConstruct + ContractEnsures:
            contract add_nn_spec(a: BoxedNonNeg, b: NonNegInt) -> NonNegInt
                ensures |r| r.value() == a.item.value() + b.value()

            pub total fn add_nn_impl(a: BoxedNonNeg, b: NonNegInt) -> NonNegInt implements add_nn_spec {
                NonNegInt::from_proved(a.item.value() + b.value())
            }
        "#;

        let (sm, res) = compile_single("checked_lower.vch", src);
        let module = res.unwrap_or_else(|diags| panic!("compile failed: {diags:?}"));

        // 1. Auto-discharged `nonzero_or_none`: 0 obligations, `admit_env` succeeds directly.
        let nz_fn = module.find_function("nonzero_or_none").unwrap();
        let out_nz = lower_function_env_with_obligations(&module, &sm, nz_fn.id).unwrap();
        assert!(
            out_nz.obligations.is_empty(),
            "auto-discharged from_proved must NOT emit CheckedConstruct obligations: {:?}",
            out_nz
                .obligations
                .iter()
                .map(|o| o.id.display_id())
                .collect::<Vec<_>>()
        );
        admit_env(&out_nz.lowered.env).expect("auto-discharged CheckedFromProved admits cleanly");

        // 2. Predicate reachability on `safe_div`: `is_nonzero` is reachable only via `NonZeroInt` param type!
        let safe_div_fn = module.find_function("safe_div").unwrap();
        let low_div = lower_function_env(&module, &sm, safe_div_fn.id).unwrap();
        assert!(
            low_div.env.defs.iter().any(|d| d.name == "is_nonzero"),
            "Checked parameter predicate `is_nonzero` must be lowered into VclEnv"
        );
        admit_env(&low_div.env).expect("safe_div admits via Checked PathFacts injection");

        // 3. `pair_sorted`: sites #0 and #1 both emit CheckedConstruct obligations matching kernel VC.
        let ps_fn = module.find_function("pair_sorted").unwrap();
        let out_ps = lower_function_env_with_obligations(&module, &sm, ps_fn.id).unwrap();
        let ps_ids: Vec<String> = out_ps
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            ps_ids,
            vec![
                "checked:pair_sorted/checked_0@pair_sorted",
                "checked:pair_sorted/checked_1@pair_sorted",
            ]
        );
        assert_eq!(
            out_ps.obligations[0].id.theorem_key(),
            "pair_sorted::checked::checked_0"
        );
        assert_eq!(
            out_ps.obligations[1].id.theorem_key(),
            "pair_sorted::checked::checked_1"
        );
        let ps_def = out_ps
            .lowered
            .env
            .defs
            .iter()
            .find(|d| d.id == DefId(ps_fn.id.0))
            .unwrap();
        assert!(props_alpha_eq(
            &out_ps.obligations[0].goal,
            &vouch_kernel::checked_site_vc_prop(ps_def, 0).unwrap()
        ));
        assert!(props_alpha_eq(
            &out_ps.obligations[1].goal,
            &vouch_kernel::checked_site_vc_prop(ps_def, 1).unwrap()
        ));
        assert!(matches!(
            admit_env(&out_ps.lowered.env),
            Err(KernelError::UnresolvedCheckedConstruct { site_id: 0, .. })
        ));

        // 4. Per-VclDef site_id isolation across lifted closure:
        let owc_fn = module.find_function("outer_with_closure").unwrap();
        let out_owc = lower_function_env_with_obligations(&module, &sm, owc_fn.id).unwrap();
        let map_lifted_id = out_owc.lowered.lifted_by_kind["map"][0];
        let owc_keys: Vec<(DefId, String)> = out_owc
            .obligations
            .iter()
            .map(|o| (o.target_def, o.id.law_name.clone()))
            .collect();
        assert!(owc_keys.contains(&(map_lifted_id, "checked_0".to_string())));
        assert!(owc_keys.contains(&(DefId(owc_fn.id.0), "checked_0".to_string())));
        assert!(owc_keys.contains(&(DefId(owc_fn.id.0), "checked_1".to_string())));
        assert_eq!(owc_keys.len(), 3);

        // 5. Struct field Checked predicate reachability + CheckedConstruct + ContractEnsures obligations:
        let add_fn = module.find_function("add_nn_impl").unwrap();
        let out_add = lower_function_env_with_obligations(&module, &sm, add_fn.id).unwrap();
        assert!(
            out_add
                .lowered
                .env
                .defs
                .iter()
                .any(|d| d.name == "is_nonneg")
        );
        let add_ids: Vec<String> = out_add
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            add_ids,
            vec![
                "checked:add_nn_impl/checked_0@add_nn_impl",
                "ensures:add_nn_spec/ensures_0@add_nn_impl",
            ]
        );
    }
}

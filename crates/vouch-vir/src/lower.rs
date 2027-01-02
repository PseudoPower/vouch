//! Lowering from typed Semantic IR (`vouch-sir`) to Verified Execution IR (`vouch-vir`).
//!
//! Responsibilities:
//! - Strips non-executable specification artifacts (`contract`s, `law`s, `decision`s,
//!   and `requires` clauses).
//! - For functions WITHOUT `@verify`, strips `via` clauses and lowers bare functions
//!   identically to S1.1 (preserving raw candidate semantics faithfully).
//! - For functions WITH `@verify(witness = ..., fallback = ...)`, lowers a private
//!   `<name>__raw` function (staging `inout Map<K, V>` as `DeltaMapMut` and other
//!   `inout T` as `CowStageMut`), synthesizes deduplicated private `<fn>__staged`
//!   variants for `inout` fallbacks and reachable `inout` helpers, lowers candidate
//!   and fallback `via` clauses into `VirViaSpec`, and emits a `VirWitnessWrapper`.
//! - Lowers data declarations (`struct`, `enum`) and maps `ValType` to explicit `VirType`
//!   (choosing `BigInt` for `Int` and `CheckedU64` for `u64`).
//! - Assigns explicit parameter passing modes (`InOutMut`, `DeltaMapMut`, `CowStageMut`,
//!   `ByVal`, `ByRef`) and call-site argument passing modes.
//! - Eliminates local variable shadowing by assigning function-unique names per `LocalId`,
//!   and sanitizes synthetic function names (e.g. `sum$body` → `sum__body`) consistently at
//!   definitions and call sites.
//! - Recognizes in-place container self-updates (`m = MapInsert(m, k, v)`,
//!   `m = MapRemove(m, k)`, `xs = ListPush(xs, e)`) and lowers them directly to
//!   `VirStmt::{MapSet, MapRemove, ListPush}`.
//! - Lowers `for` loops over `List` and `Map`, and lowers bounded `forall`/`exists`
//!   quantifiers into deterministic early-exit loops.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use vouch_front::ast::{BinOp, EnumId, QuantifierKind, StructId, UnaryOp, ValType, Visibility};
use vouch_front::sema::{
    CallTarget, FnId, LocalId, TypedContainerOp, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
};
use vouch_sir::{
    SirFunction, SirModule, SirParam, SirParamMode, SirViaClause, SirViaStateDisposition,
};

use crate::ir::{
    VirBinOp, VirCallArg, VirContainerOp, VirEnumDecl, VirExpr, VirFn, VirIsolationMode,
    VirMatchArm, VirModule, VirParam, VirPassMode, VirPattern, VirStagedParam, VirStmt,
    VirStructDecl, VirType, VirUnaryOp, VirViaArmSpec, VirViaSpec, VirWitnessWrapper,
};

/// Errors that can occur while lowering a `SirModule` to a `VirModule`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VirLowerError {
    ContractCallInExecutable {
        fn_name: String,
        contract_name: String,
    },
    UnknownFunction {
        fn_name: String,
        callee_id: FnId,
        callee_name: String,
    },
    UnknownStruct {
        struct_id: StructId,
    },
    UnknownStructField {
        struct_name: String,
        field_idx: usize,
    },
    StructFieldCountMismatch {
        struct_name: String,
        expected: usize,
        actual: usize,
    },
    UnknownEnum {
        enum_id: EnumId,
    },
    UnknownEnumVariant {
        enum_name: String,
        variant_idx: usize,
    },
    CallArityMismatch {
        caller: String,
        callee: String,
        expected: usize,
        actual: usize,
    },
    MissingExprType {
        fn_name: String,
        context: String,
    },
    UnexpectedCollectionType {
        fn_name: String,
        context: String,
        found: String,
    },
    UnsupportedMapLoopPattern {
        fn_name: String,
        context: String,
    },
    UnknownLocal {
        fn_name: String,
        local_id: LocalId,
        name: String,
    },
    UnsupportedStagedInOutCall {
        caller: String,
        callee: String,
        detail: String,
    },
    UnknownWitnessFunction {
        fn_name: String,
        witness_id: FnId,
    },
    UnknownFallbackFunction {
        fn_name: String,
        fallback_id: FnId,
    },
    InvalidViaDisposition {
        fn_name: String,
        detail: String,
    },
}

impl fmt::Display for VirLowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VirLowerError::ContractCallInExecutable {
                fn_name,
                contract_name,
            } => write!(
                f,
                "cannot lower call to abstract contract '{contract_name}' inside executable function '{fn_name}'"
            ),
            VirLowerError::UnknownFunction {
                fn_name,
                callee_id,
                callee_name,
            } => write!(
                f,
                "unknown callee function '{callee_name}' (id {:?}) referenced in '{fn_name}'",
                callee_id
            ),
            VirLowerError::UnknownStruct { struct_id } => {
                write!(f, "unknown struct declaration id {:?}", struct_id)
            }
            VirLowerError::UnknownStructField {
                struct_name,
                field_idx,
            } => write!(
                f,
                "struct '{struct_name}' has no field at index {field_idx}"
            ),
            VirLowerError::StructFieldCountMismatch {
                struct_name,
                expected,
                actual,
            } => write!(
                f,
                "struct '{struct_name}' expects {expected} fields, got {actual}"
            ),
            VirLowerError::UnknownEnum { enum_id } => {
                write!(f, "unknown enum declaration id {:?}", enum_id)
            }
            VirLowerError::UnknownEnumVariant {
                enum_name,
                variant_idx,
            } => write!(
                f,
                "enum '{enum_name}' has no variant at index {variant_idx}"
            ),
            VirLowerError::CallArityMismatch {
                caller,
                callee,
                expected,
                actual,
            } => write!(
                f,
                "call to '{callee}' in '{caller}' expects {expected} arguments, got {actual}"
            ),
            VirLowerError::MissingExprType { fn_name, context } => write!(
                f,
                "missing resolved type for {context} while lowering function '{fn_name}'"
            ),
            VirLowerError::UnexpectedCollectionType {
                fn_name,
                context,
                found,
            } => write!(
                f,
                "expected `List` or `Map` for {context} in function '{fn_name}', found `{found}`"
            ),
            VirLowerError::UnsupportedMapLoopPattern { fn_name, context } => write!(
                f,
                "unsupported map iteration pattern in {context} of function '{fn_name}'"
            ),
            VirLowerError::UnknownLocal {
                fn_name,
                local_id,
                name,
            } => write!(
                f,
                "unbound local '{name}' ({:?}) referenced in function '{fn_name}'",
                local_id
            ),
            VirLowerError::UnsupportedStagedInOutCall {
                caller,
                callee,
                detail,
            } => write!(
                f,
                "unsupported staged `inout` call to '{callee}' inside '{caller}': {detail}"
            ),
            VirLowerError::UnknownWitnessFunction {
                fn_name,
                witness_id,
            } => write!(
                f,
                "unknown `@verify` witness function id {:?} referenced by '{fn_name}'",
                witness_id
            ),
            VirLowerError::UnknownFallbackFunction {
                fn_name,
                fallback_id,
            } => write!(
                f,
                "unknown `@verify` fallback function id {:?} referenced by '{fn_name}'",
                fallback_id
            ),
            VirLowerError::InvalidViaDisposition { fn_name, detail } => write!(
                f,
                "invalid `via` metadata while lowering wrapper for '{fn_name}': {detail}"
            ),
        }
    }
}

impl std::error::Error for VirLowerError {}

/// Lower a typed `SirModule` into an executable `VirModule`.
///
/// All bodiless `contract`s, `law`s, `decision`s, and `requires` clauses are stripped cleanly.
/// Functions without `@verify` lower identically to S1.1; functions with `@verify` lower to a
/// private `<name>__raw` implementation plus a `VirWitnessWrapper` (and deduplicated private
/// `<fn>__staged` variants for `inout` fallbacks and reachable `inout` helpers).
pub fn lower_sir_to_vir(module: &SirModule) -> Result<VirModule, VirLowerError> {
    let (fn_names, mut used_fn_names) = build_fn_name_table(&module.functions);
    let fn_by_id: BTreeMap<FnId, &SirFunction> =
        module.functions.iter().map(|f| (f.id, f)).collect();

    // Collect and validate reachability of every `Checked<T, P>` predicate across types,
    // signatures, statements, expressions, and `via` adapters.
    let reachable_checked_preds = validate_and_collect_checked_preds(module, &fn_by_id)?;

    let mut structs = Vec::with_capacity(module.structs.len());
    for s in &module.structs {
        let mut fields = Vec::with_capacity(s.fields.len());
        for (fname, fty) in &s.fields {
            fields.push((fname.clone(), lower_type(fty, &fn_names, &s.name)?));
        }
        structs.push(VirStructDecl {
            is_pub: s.vis == Visibility::Public,
            name: s.name.clone(),
            fields,
        });
    }

    let mut enums = Vec::with_capacity(module.enums.len());
    for e in &module.enums {
        let mut variants = Vec::with_capacity(e.variants.len());
        for (vname, payload) in &e.variants {
            let lowered_payload = match payload {
                Some(pty) => Some(lower_type(pty, &fn_names, &e.name)?),
                None => None,
            };
            variants.push((vname.clone(), lowered_payload));
        }
        enums.push(VirEnumDecl {
            is_pub: e.vis == Visibility::Public,
            name: e.name.clone(),
            variants,
        });
    }

    let fn_param_modes = build_fn_param_mode_table(&module.functions, &fn_names)?;

    // Pre-allocate private `<name>__raw` names for every `@verify`-annotated function.
    let mut raw_fn_names: BTreeMap<FnId, String> = BTreeMap::new();
    for func in &module.functions {
        if func.verify_policy.is_some() {
            let base = format!("{}__raw", fn_names[&func.id]);
            let raw_name = alloc_unique_fn_name(&mut used_fn_names, &base);
            raw_fn_names.insert(func.id, raw_name);
        }
    }

    let mut staged_registry = StagedRegistry {
        fn_by_id: &fn_by_id,
        fn_names: &fn_names,
        raw_fn_names: &raw_fn_names,
        used_fn_names: &mut used_fn_names,
        staged_fn_names: BTreeMap::new(),
        worklist: VecDeque::new(),
        enqueued: BTreeSet::new(),
    };

    let mut functions = Vec::with_capacity(module.functions.len());
    let mut wrappers = Vec::new();

    for func in &module.functions {
        let vir_name = &fn_names[&func.id];
        if let Some(policy) = &func.verify_policy {
            let witness_fn = fn_by_id.get(&policy.witness_fn).copied().ok_or_else(|| {
                VirLowerError::UnknownWitnessFunction {
                    fn_name: vir_name.clone(),
                    witness_id: policy.witness_fn,
                }
            })?;
            let fallback_fn = fn_by_id.get(&policy.fallback_fn).copied().ok_or_else(|| {
                VirLowerError::UnknownFallbackFunction {
                    fn_name: vir_name.clone(),
                    fallback_id: policy.fallback_fn,
                }
            })?;

            let raw_name = raw_fn_names[&func.id].clone();
            let has_inout = func.params.iter().any(|p| p.mode == SirParamMode::InOut);

            let (raw_fn, public_params, staged_params) = {
                let mut lowerer = FnLowerer {
                    module,
                    fn_by_id: &fn_by_id,
                    fn_names: &fn_names,
                    fn_param_modes: &fn_param_modes,
                    current_fn_id: Some(func.id),
                    fn_name: raw_name.clone(),
                    self_raw_name: Some(raw_name.clone()),
                    staged_locals: BTreeMap::new(),
                    old_local_to_param_name: BTreeMap::new(),
                    staged_registry: Some(&mut staged_registry),
                    local_names: BTreeMap::new(),
                    used_names: BTreeSet::new(),
                    fresh_counter: 0,
                };
                lowerer.lower_function_ex(func, raw_name.clone(), false, has_inout)?
            };
            functions.push(raw_fn);

            let fallback_staged_fn_name = if has_inout {
                Some(staged_registry.ensure_fallback_staged(policy.fallback_fn))
            } else {
                None
            };

            let candidate_via = match &func.via {
                Some(via) => Some(lower_via_clause(
                    module,
                    &fn_by_id,
                    &fn_names,
                    &fn_param_modes,
                    vir_name,
                    via,
                    &func.params,
                    &public_params,
                )?),
                None => None,
            };

            let fallback_via = match &fallback_fn.via {
                Some(fb_via) => Some(lower_via_clause(
                    module,
                    &fn_by_id,
                    &fn_names,
                    &fn_param_modes,
                    vir_name,
                    fb_via,
                    &fallback_fn.params,
                    &public_params,
                )?),
                None => None,
            };

            let witness_fn_name = fn_names[&witness_fn.id].clone();
            let witness_param_modes = fn_param_modes[&witness_fn.id].clone();
            let fallback_fn_name = fn_names[&fallback_fn.id].clone();

            wrappers.push(VirWitnessWrapper {
                is_pub: func.vis == Visibility::Public,
                name: vir_name.clone(),
                params: public_params,
                ret_ty: lower_type(&func.ret_ty, &fn_names, vir_name)?,
                raw_fn_name: raw_name,
                fallback_fn_name,
                fallback_staged_fn_name,
                witness_fn_name,
                witness_param_modes,
                staged_params,
                candidate_via,
                fallback_via,
            });
        } else {
            let mut lowerer = FnLowerer {
                module,
                fn_by_id: &fn_by_id,
                fn_names: &fn_names,
                fn_param_modes: &fn_param_modes,
                current_fn_id: Some(func.id),
                fn_name: vir_name.clone(),
                self_raw_name: None,
                staged_locals: BTreeMap::new(),
                old_local_to_param_name: BTreeMap::new(),
                staged_registry: None,
                local_names: BTreeMap::new(),
                used_names: BTreeSet::new(),
                fresh_counter: 0,
            };
            functions.push(lowerer.lower_function(func, vir_name.clone())?);
        }
    }

    // Drain reachable staged fallbacks and `inout` helper functions in deterministic FIFO order.
    // Bounded by `module.functions.len()` because each `FnId` is enqueued at most once.
    while let Some(helper_fid) = staged_registry.pop_worklist() {
        let helper_fn = fn_by_id[&helper_fid];
        let staged_name = staged_registry.staged_fn_names[&helper_fid].clone();
        let (staged_vir_fn, _, _) = {
            let mut lowerer = FnLowerer {
                module,
                fn_by_id: &fn_by_id,
                fn_names: &fn_names,
                fn_param_modes: &fn_param_modes,
                current_fn_id: Some(helper_fid),
                fn_name: staged_name.clone(),
                self_raw_name: Some(staged_name.clone()),
                staged_locals: BTreeMap::new(),
                old_local_to_param_name: BTreeMap::new(),
                staged_registry: Some(&mut staged_registry),
                local_names: BTreeMap::new(),
                used_names: BTreeSet::new(),
                fresh_counter: 0,
            };
            lowerer.lower_function_ex(helper_fn, staged_name, false, true)?
        };
        functions.push(staged_vir_fn);
    }

    // Ensure every reachable `Checked<T, P>` predicate function has a direct executable entry
    // in `functions` (or `wrappers`) under its canonical VIR name.
    for pred_id in reachable_checked_preds {
        let expected_name = &fn_names[&pred_id];
        let present = functions.iter().any(|f| &f.name == expected_name)
            || wrappers.iter().any(|w| &w.name == expected_name);
        if !present {
            let pred_fn = fn_by_id[&pred_id];
            let mut lowerer = FnLowerer {
                module,
                fn_by_id: &fn_by_id,
                fn_names: &fn_names,
                fn_param_modes: &fn_param_modes,
                current_fn_id: Some(pred_id),
                fn_name: expected_name.clone(),
                self_raw_name: None,
                staged_locals: BTreeMap::new(),
                old_local_to_param_name: BTreeMap::new(),
                staged_registry: None,
                local_names: BTreeMap::new(),
                used_names: BTreeSet::new(),
                fresh_counter: 0,
            };
            functions.push(lowerer.lower_function(pred_fn, expected_name.clone())?);
        }
    }

    Ok(VirModule::with_wrappers(
        structs, enums, functions, wrappers,
    ))
}

fn validate_and_collect_checked_preds(
    module: &SirModule,
    fn_by_id: &BTreeMap<FnId, &SirFunction>,
) -> Result<BTreeSet<FnId>, VirLowerError> {
    let mut raw_refs: Vec<(String, FnId, String)> = Vec::new();

    for s in &module.structs {
        for (_, fty) in &s.fields {
            collect_checked_preds_in_type(fty, &s.name, &mut raw_refs);
        }
    }
    for e in &module.enums {
        for (_, payload) in &e.variants {
            if let Some(pty) = payload {
                collect_checked_preds_in_type(pty, &e.name, &mut raw_refs);
            }
        }
    }
    for f in &module.functions {
        for p in &f.params {
            collect_checked_preds_in_type(&p.ty, &f.name, &mut raw_refs);
        }
        collect_checked_preds_in_type(&f.ret_ty, &f.name, &mut raw_refs);
        collect_checked_preds_in_expr(&f.body, &f.name, &mut raw_refs);
        if let Some(via) = &f.via {
            for arm in &via.arms {
                collect_checked_preds_in_pattern(&arm.pattern, &f.name, &mut raw_refs);
                if let Some(g) = &arm.guard {
                    collect_checked_preds_in_expr(g, &f.name, &mut raw_refs);
                }
                collect_checked_preds_in_expr(&arm.body, &f.name, &mut raw_refs);
            }
        }
    }

    let mut reachable = BTreeSet::new();
    let mut worklist = VecDeque::new();
    for (owner, pred_id, pred_name) in raw_refs {
        if !fn_by_id.contains_key(&pred_id) {
            return Err(VirLowerError::UnknownFunction {
                fn_name: owner,
                callee_id: pred_id,
                callee_name: pred_name,
            });
        }
        if reachable.insert(pred_id) {
            worklist.push_back(pred_id);
        }
    }

    // Transitively close over any helper functions or nested `Checked` predicates called by `P`.
    while let Some(fid) = worklist.pop_front() {
        if let Some(func) = fn_by_id.get(&fid) {
            let mut nested_callees = Vec::new();
            collect_callees_and_preds_in_expr(&func.body, &mut nested_callees);
            for (callee_id, callee_name) in nested_callees {
                if !fn_by_id.contains_key(&callee_id) {
                    return Err(VirLowerError::UnknownFunction {
                        fn_name: func.name.clone(),
                        callee_id,
                        callee_name,
                    });
                }
                if reachable.insert(callee_id) {
                    worklist.push_back(callee_id);
                }
            }
        }
    }

    Ok(reachable)
}

fn collect_checked_preds_in_type(ty: &ValType, owner: &str, out: &mut Vec<(String, FnId, String)>) {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::U64
        | ValType::I64
        | ValType::U32
        | ValType::U8
        | ValType::Bytes
        | ValType::Struct(_, _)
        | ValType::Enum(_, _) => {}
        ValType::Tuple(ts) => {
            for t in ts {
                collect_checked_preds_in_type(t, owner, out);
            }
        }
        ValType::Option(inner) | ValType::List(inner) => {
            collect_checked_preds_in_type(inner, owner, out);
        }
        ValType::Map(k, v) => {
            collect_checked_preds_in_type(k, owner, out);
            collect_checked_preds_in_type(v, owner, out);
        }
        ValType::Checked {
            inner,
            pred_id,
            pred_name,
        } => {
            out.push((owner.to_string(), *pred_id, pred_name.clone()));
            collect_checked_preds_in_type(inner, owner, out);
        }
    }
}

fn collect_checked_preds_in_pattern(
    pat: &TypedPattern,
    owner: &str,
    out: &mut Vec<(String, FnId, String)>,
) {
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
        TypedPattern::Bind { ty, .. } => collect_checked_preds_in_type(ty, owner, out),
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                collect_checked_preds_in_pattern(p, owner, out);
            }
        }
        TypedPattern::OptionSome(inner, _) => collect_checked_preds_in_pattern(inner, owner, out),
        TypedPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_checked_preds_in_pattern(p, owner, out);
            }
        }
    }
}

fn collect_checked_preds_in_stmt(
    stmt: &TypedStmt,
    owner: &str,
    out: &mut Vec<(String, FnId, String)>,
) {
    match stmt {
        TypedStmt::Let { ty, value, .. } => {
            collect_checked_preds_in_type(ty, owner, out);
            collect_checked_preds_in_expr(value, owner, out);
        }
        TypedStmt::Assign { value, .. } | TypedStmt::Expr { expr: value, .. } => {
            collect_checked_preds_in_expr(value, owner, out);
        }
        TypedStmt::For {
            pattern,
            elem_ty,
            iter,
            body,
            ..
        } => {
            collect_checked_preds_in_pattern(pattern, owner, out);
            collect_checked_preds_in_type(elem_ty, owner, out);
            collect_checked_preds_in_expr(iter, owner, out);
            for s in body {
                collect_checked_preds_in_stmt(s, owner, out);
            }
        }
    }
}

fn collect_checked_preds_in_expr(
    expr: &TypedExpr,
    owner: &str,
    out: &mut Vec<(String, FnId, String)>,
) {
    if let Some(ty) = &expr.ty {
        collect_checked_preds_in_type(ty, owner, out);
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
            collect_checked_preds_in_type(from_ty, owner, out);
            collect_checked_preds_in_type(to_ty, owner, out);
            collect_checked_preds_in_expr(inner, owner, out);
        }
        TypedExprKind::OptionNone { elem_ty } => collect_checked_preds_in_type(elem_ty, owner, out),
        TypedExprKind::OptionSome { elem_ty, value } => {
            collect_checked_preds_in_type(elem_ty, owner, out);
            collect_checked_preds_in_expr(value, owner, out);
        }
        TypedExprKind::TupleLit(items) | TypedExprKind::StructLit { fields: items, .. } => {
            for it in items {
                collect_checked_preds_in_expr(it, owner, out);
            }
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            collect_checked_preds_in_type(elem_ty, owner, out);
            for it in items {
                collect_checked_preds_in_expr(it, owner, out);
            }
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_checked_preds_in_type(key_ty, owner, out);
            collect_checked_preds_in_type(val_ty, owner, out);
            for (k, v) in entries {
                collect_checked_preds_in_expr(k, owner, out);
                collect_checked_preds_in_expr(v, owner, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_checked_preds_in_expr(inner, owner, out)
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_checked_preds_in_expr(p, owner, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_checked_preds_in_expr(lhs, owner, out);
            collect_checked_preds_in_expr(rhs, owner, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_checked_preds_in_expr(cond, owner, out);
            collect_checked_preds_in_expr(then_branch, owner, out);
            if let Some(eb) = else_branch {
                collect_checked_preds_in_expr(eb, owner, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_checked_preds_in_expr(scrutinee, owner, out);
            for arm in arms {
                collect_checked_preds_in_pattern(&arm.pattern, owner, out);
                if let Some(g) = &arm.guard {
                    collect_checked_preds_in_expr(g, owner, out);
                }
                collect_checked_preds_in_expr(&arm.body, owner, out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                collect_checked_preds_in_expr(&a.expr, owner, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => collect_checked_preds_in_expr(a, owner, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_checked_preds_in_expr(a, owner, out);
                collect_checked_preds_in_expr(b, owner, out);
            }
            TypedContainerOp::BytesSlice {
                bytes: a,
                start: b,
                end: c,
            }
            | TypedContainerOp::MapInsert {
                map: a,
                key: b,
                val: c,
            } => {
                collect_checked_preds_in_expr(a, owner, out);
                collect_checked_preds_in_expr(b, owner, out);
                collect_checked_preds_in_expr(c, owner, out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_checked_preds_in_expr(list, owner, out);
                collect_checked_preds_in_type(&param.ty, owner, out);
                collect_checked_preds_in_expr(body, owner, out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_checked_preds_in_expr(list, owner, out);
                collect_checked_preds_in_expr(init, owner, out);
                collect_checked_preds_in_type(&acc_param.ty, owner, out);
                collect_checked_preds_in_type(&elem_param.ty, owner, out);
                collect_checked_preds_in_expr(body, owner, out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_checked_preds_in_expr(map, owner, out);
                collect_checked_preds_in_type(&key_param.ty, owner, out);
                collect_checked_preds_in_type(&val_param.ty, owner, out);
                collect_checked_preds_in_expr(body, owner, out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            elem_ty,
            coll,
            body,
            ..
        } => {
            collect_checked_preds_in_pattern(pattern, owner, out);
            collect_checked_preds_in_type(elem_ty, owner, out);
            collect_checked_preds_in_expr(coll, owner, out);
            collect_checked_preds_in_expr(body, owner, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                collect_checked_preds_in_stmt(s, owner, out);
            }
            if let Some(t) = tail {
                collect_checked_preds_in_expr(t, owner, out);
            }
        }
        TypedExprKind::CheckedCheck {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        }
        | TypedExprKind::CheckedFromProved {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        }
        | TypedExprKind::CheckedValue {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => {
            out.push((owner.to_string(), *pred_id, pred_name.clone()));
            collect_checked_preds_in_type(inner_ty, owner, out);
            collect_checked_preds_in_expr(inner, owner, out);
        }
    }
}

fn collect_callees_and_preds_in_expr(expr: &TypedExpr, out: &mut Vec<(FnId, String)>) {
    let mut preds = Vec::new();
    collect_checked_preds_in_expr(expr, "", &mut preds);
    for (_, pid, pname) in preds {
        out.push((pid, pname));
    }
    collect_direct_fn_callees_in_expr(expr, out);
}

fn collect_direct_fn_callees_in_expr(expr: &TypedExpr, out: &mut Vec<(FnId, String)>) {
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
        TypedExprKind::TupleLit(items)
        | TypedExprKind::ListLit { items, .. }
        | TypedExprKind::StructLit { fields: items, .. } => {
            for it in items {
                collect_direct_fn_callees_in_expr(it, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_direct_fn_callees_in_expr(k, out);
                collect_direct_fn_callees_in_expr(v, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. }
        | TypedExprKind::Return { value: inner }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. } => {
            collect_direct_fn_callees_in_expr(inner, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_direct_fn_callees_in_expr(p, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_direct_fn_callees_in_expr(lhs, out);
            collect_direct_fn_callees_in_expr(rhs, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_direct_fn_callees_in_expr(cond, out);
            collect_direct_fn_callees_in_expr(then_branch, out);
            if let Some(eb) = else_branch {
                collect_direct_fn_callees_in_expr(eb, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_direct_fn_callees_in_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_direct_fn_callees_in_expr(g, out);
                }
                collect_direct_fn_callees_in_expr(&arm.body, out);
            }
        }
        TypedExprKind::Call {
            target,
            callee_name,
            args,
            ..
        } => {
            if let CallTarget::Function(fid) = target {
                out.push((*fid, callee_name.clone()));
            }
            for a in args {
                collect_direct_fn_callees_in_expr(&a.expr, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => collect_direct_fn_callees_in_expr(a, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_direct_fn_callees_in_expr(a, out);
                collect_direct_fn_callees_in_expr(b, out);
            }
            TypedContainerOp::BytesSlice {
                bytes: a,
                start: b,
                end: c,
            }
            | TypedContainerOp::MapInsert {
                map: a,
                key: b,
                val: c,
            } => {
                collect_direct_fn_callees_in_expr(a, out);
                collect_direct_fn_callees_in_expr(b, out);
                collect_direct_fn_callees_in_expr(c, out);
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                collect_direct_fn_callees_in_expr(list, out);
                collect_direct_fn_callees_in_expr(body, out);
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_direct_fn_callees_in_expr(list, out);
                collect_direct_fn_callees_in_expr(init, out);
                collect_direct_fn_callees_in_expr(body, out);
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                collect_direct_fn_callees_in_expr(map, out);
                collect_direct_fn_callees_in_expr(body, out);
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            collect_direct_fn_callees_in_expr(coll, out);
            collect_direct_fn_callees_in_expr(body, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                match s {
                    TypedStmt::Let { value, .. }
                    | TypedStmt::Assign { value, .. }
                    | TypedStmt::Expr { expr: value, .. } => {
                        collect_direct_fn_callees_in_expr(value, out);
                    }
                    TypedStmt::For { iter, body, .. } => {
                        collect_direct_fn_callees_in_expr(iter, out);
                        for bs in body {
                            let block_expr = TypedExpr {
                                kind: TypedExprKind::Block {
                                    stmts: vec![bs.clone()],
                                    tail: None,
                                },
                                ty: None,
                                diverges: false,
                                span: iter.span,
                            };
                            collect_direct_fn_callees_in_expr(&block_expr, out);
                        }
                    }
                }
            }
            if let Some(t) = tail {
                collect_direct_fn_callees_in_expr(t, out);
            }
        }
    }
}

/// Map a SIR `ValType` to its explicit executable `VirType`.
fn lower_type(
    ty: &ValType,
    fn_names: &BTreeMap<FnId, String>,
    owner_name: &str,
) -> Result<VirType, VirLowerError> {
    match ty {
        ValType::Bool => Ok(VirType::Bool),
        ValType::Int => Ok(VirType::big_int()),
        ValType::I64 => Ok(VirType::i64()),
        ValType::U64 => Ok(VirType::u64()),
        ValType::U32 => Ok(VirType::u32()),
        ValType::U8 => Ok(VirType::u8()),
        ValType::Bytes => Ok(VirType::Bytes),
        ValType::Tuple(ts) => {
            if ts.is_empty() {
                Ok(VirType::Unit)
            } else {
                let mut elems = Vec::with_capacity(ts.len());
                for t in ts {
                    elems.push(lower_type(t, fn_names, owner_name)?);
                }
                Ok(VirType::Tuple(elems))
            }
        }
        ValType::Option(inner) => Ok(VirType::Option(Box::new(lower_type(
            inner, fn_names, owner_name,
        )?))),
        ValType::List(inner) => Ok(VirType::List(Box::new(lower_type(
            inner, fn_names, owner_name,
        )?))),
        ValType::Map(k, v) => Ok(VirType::Map(
            Box::new(lower_type(k, fn_names, owner_name)?),
            Box::new(lower_type(v, fn_names, owner_name)?),
        )),
        ValType::Struct(_, name) => Ok(VirType::Struct(name.clone())),
        ValType::Enum(_, name) => Ok(VirType::Enum(name.clone())),
        ValType::Checked {
            inner,
            pred_id,
            pred_name,
        } => {
            let pred_fn =
                fn_names
                    .get(pred_id)
                    .cloned()
                    .ok_or_else(|| VirLowerError::UnknownFunction {
                        fn_name: owner_name.to_string(),
                        callee_id: *pred_id,
                        callee_name: pred_name.clone(),
                    })?;
            Ok(VirType::Checked {
                inner: Box::new(lower_type(inner, fn_names, owner_name)?),
                pred_fn,
            })
        }
    }
}

fn param_pass_mode(mode: SirParamMode, vir_ty: &VirType) -> VirPassMode {
    match mode {
        SirParamMode::InOut => VirPassMode::InOutMut,
        SirParamMode::In => vir_ty.default_read_pass_mode(),
    }
}

fn staged_isolation_mode(vir_ty: &VirType) -> VirIsolationMode {
    match vir_ty {
        VirType::Map(_, _) => VirIsolationMode::DeltaMap,
        _ => VirIsolationMode::CowStage,
    }
}

fn staged_param_pass_mode(mode: SirParamMode, vir_ty: &VirType) -> VirPassMode {
    match mode {
        SirParamMode::InOut => match staged_isolation_mode(vir_ty) {
            VirIsolationMode::DeltaMap => VirPassMode::DeltaMapMut,
            VirIsolationMode::CowStage => VirPassMode::CowStageMut,
        },
        SirParamMode::In => vir_ty.default_read_pass_mode(),
    }
}

fn alloc_unique_fn_name(used: &mut BTreeSet<String>, base: &str) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    let mut suffix = 1usize;
    loop {
        let candidate = format!("{base}_{suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
        suffix += 1;
    }
}

/// Sanitize function names so synthetic SIR names like `sum$body` become valid Rust
/// identifiers (`sum__body`) without colliding with any user-defined function name.
fn build_fn_name_table(functions: &[SirFunction]) -> (BTreeMap<FnId, String>, BTreeSet<String>) {
    let mut used = BTreeSet::new();
    let mut table = BTreeMap::new();

    // Reserve unmodified names first so ordinary user functions keep their exact names.
    for f in functions {
        if !f.name.contains('$') {
            used.insert(f.name.clone());
            table.insert(f.id, f.name.clone());
        }
    }

    // Sanitize synthetic names containing `$` (e.g. `spec` bodies like `sum$body`).
    for f in functions {
        if table.contains_key(&f.id) {
            continue;
        }
        let base = f.name.replace('$', "__");
        let name = alloc_unique_fn_name(&mut used, &base);
        table.insert(f.id, name);
    }

    (table, used)
}

fn build_fn_param_mode_table(
    functions: &[SirFunction],
    fn_names: &BTreeMap<FnId, String>,
) -> Result<BTreeMap<FnId, Vec<VirPassMode>>, VirLowerError> {
    let mut table = BTreeMap::new();
    for f in functions {
        let mut modes = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let vir_ty = lower_type(&p.ty, fn_names, &f.name)?;
            modes.push(param_pass_mode(p.mode, &vir_ty));
        }
        table.insert(f.id, modes);
    }
    Ok(table)
}

struct StagedRegistry<'a> {
    fn_by_id: &'a BTreeMap<FnId, &'a SirFunction>,
    fn_names: &'a BTreeMap<FnId, String>,
    raw_fn_names: &'a BTreeMap<FnId, String>,
    used_fn_names: &'a mut BTreeSet<String>,
    staged_fn_names: BTreeMap<FnId, String>,
    worklist: VecDeque<FnId>,
    enqueued: BTreeSet<FnId>,
}

impl<'a> StagedRegistry<'a> {
    /// Ensure a staged entry point exists for a wrapper's `fallback` function.
    /// If the fallback is itself `@verify`-annotated, reuse its `<fb>__raw` staged body;
    /// otherwise allocate and enqueue a deduplicated private `<fb>__staged` copy.
    fn ensure_fallback_staged(&mut self, fid: FnId) -> String {
        if let Some(existing) = self.staged_fn_names.get(&fid) {
            return existing.clone();
        }
        if let Some(raw_name) = self.raw_fn_names.get(&fid) {
            self.staged_fn_names.insert(fid, raw_name.clone());
            return raw_name.clone();
        }
        self.alloc_and_enqueue(fid)
    }

    /// Ensure a private `<helper>__staged` variant exists for a helper called with staged
    /// `inout` arguments from a staged function body.
    fn ensure_helper_staged(&mut self, fid: FnId) -> String {
        if let Some(existing) = self.staged_fn_names.get(&fid) {
            return existing.clone();
        }
        self.alloc_and_enqueue(fid)
    }

    fn alloc_and_enqueue(&mut self, fid: FnId) -> String {
        let base = format!("{}__staged", self.fn_names[&fid]);
        let staged_name = alloc_unique_fn_name(self.used_fn_names, &base);
        self.staged_fn_names.insert(fid, staged_name.clone());
        if self.fn_by_id.contains_key(&fid) && self.enqueued.insert(fid) {
            self.worklist.push_back(fid);
        }
        staged_name
    }

    fn pop_worklist(&mut self) -> Option<FnId> {
        self.worklist.pop_front()
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_via_clause(
    module: &SirModule,
    fn_by_id: &BTreeMap<FnId, &SirFunction>,
    fn_names: &BTreeMap<FnId, String>,
    fn_param_modes: &BTreeMap<FnId, Vec<VirPassMode>>,
    wrapper_name: &str,
    via: &SirViaClause,
    source_params: &[SirParam],
    wrapper_params: &[VirParam],
) -> Result<VirViaSpec, VirLowerError> {
    if source_params.len() != wrapper_params.len() {
        return Err(VirLowerError::InvalidViaDisposition {
            fn_name: wrapper_name.to_string(),
            detail: format!(
                "parameter count mismatch between `via` source ({}) and wrapper ({})",
                source_params.len(),
                wrapper_params.len()
            ),
        });
    }

    let mut local_names = BTreeMap::new();
    let mut used_names = BTreeSet::new();
    for (sp, wp) in source_params.iter().zip(wrapper_params.iter()) {
        local_names.insert(sp.id, wp.name.clone());
        used_names.insert(wp.name.clone());
    }

    let mut old_local_to_param_name = BTreeMap::new();
    for &(param_id, old_id) in &via.old_param_locals {
        let param_name = local_names.get(&param_id).cloned().ok_or_else(|| {
            VirLowerError::InvalidViaDisposition {
                fn_name: wrapper_name.to_string(),
                detail: format!(
                    "unknown `inout` parameter {:?} in `old_param_locals`",
                    param_id
                ),
            }
        })?;
        old_local_to_param_name.insert(old_id, param_name);
    }

    let mut lowerer = FnLowerer {
        module,
        fn_by_id,
        fn_names,
        fn_param_modes,
        current_fn_id: None,
        fn_name: wrapper_name.to_string(),
        self_raw_name: None,
        staged_locals: BTreeMap::new(),
        old_local_to_param_name,
        staged_registry: None,
        local_names,
        used_names,
        fresh_counter: 0,
    };

    let ret_binder = if via.ret_binder_name == "_" {
        "_".to_string()
    } else {
        lowerer.bind_local(via.ret_binder_id, &via.ret_binder_name, false)
    };

    let mut arms = Vec::with_capacity(via.arms.len());
    for arm in &via.arms {
        let pattern = lowerer.lower_pattern(&arm.pattern)?;
        let guard = match &arm.guard {
            Some(g) => Some(lowerer.lower_expr(g)?),
            None => None,
        };
        let obs_expr = lowerer.lower_expr(&arm.body)?;

        let mut frame_preserved_params = Vec::new();
        let mut exposed_inout_params = Vec::new();
        for &(inout_id, disposition) in &arm.inout_dispositions {
            let pname = lowerer.local_names.get(&inout_id).cloned().ok_or_else(|| {
                VirLowerError::InvalidViaDisposition {
                    fn_name: wrapper_name.to_string(),
                    detail: format!(
                        "unknown `inout` parameter {:?} in `via` arm dispositions",
                        inout_id
                    ),
                }
            })?;
            match disposition {
                SirViaStateDisposition::Omitted => frame_preserved_params.push(pname),
                SirViaStateDisposition::Carried => exposed_inout_params.push(pname),
            }
        }

        arms.push(VirViaArmSpec {
            pattern,
            guard,
            frame_preserved_params,
            exposed_inout_params,
            obs_expr,
        });
    }

    Ok(VirViaSpec {
        ret_binder,
        contract_param_order: via.contract_param_map.clone(),
        arms,
    })
}

struct FnLowerer<'a, 'r> {
    module: &'a SirModule,
    fn_by_id: &'a BTreeMap<FnId, &'a SirFunction>,
    fn_names: &'a BTreeMap<FnId, String>,
    fn_param_modes: &'a BTreeMap<FnId, Vec<VirPassMode>>,
    current_fn_id: Option<FnId>,
    fn_name: String,
    self_raw_name: Option<String>,
    staged_locals: BTreeMap<LocalId, VirPassMode>,
    old_local_to_param_name: BTreeMap<LocalId, String>,
    staged_registry: Option<&'r mut StagedRegistry<'a>>,
    local_names: BTreeMap<LocalId, String>,
    used_names: BTreeSet<String>,
    fresh_counter: usize,
}

impl<'a, 'r> FnLowerer<'a, 'r> {
    fn lower_function(
        &mut self,
        func: &SirFunction,
        vir_name: String,
    ) -> Result<VirFn, VirLowerError> {
        let (vir_fn, _, _) =
            self.lower_function_ex(func, vir_name, func.vis == Visibility::Public, false)?;
        Ok(vir_fn)
    }

    fn lower_function_ex(
        &mut self,
        func: &SirFunction,
        vir_name: String,
        is_pub: bool,
        stage_inouts: bool,
    ) -> Result<(VirFn, Vec<VirParam>, Vec<VirStagedParam>), VirLowerError> {
        let mut fn_params = Vec::with_capacity(func.params.len());
        let mut public_params = Vec::with_capacity(func.params.len());
        let mut staged_params = Vec::new();

        for p in &func.params {
            let vir_ty = self.lower_val_type(&p.ty)?;
            let public_mode = param_pass_mode(p.mode, &vir_ty);
            let effective_mode = if stage_inouts {
                staged_param_pass_mode(p.mode, &vir_ty)
            } else {
                public_mode
            };
            let mutable = p.mode == SirParamMode::InOut;
            let name = self.bind_local(p.id, &p.name, mutable);

            if stage_inouts && p.mode == SirParamMode::InOut {
                self.staged_locals.insert(p.id, effective_mode);
                staged_params.push(VirStagedParam {
                    param_name: name.clone(),
                    ty: vir_ty.clone(),
                    isolation: staged_isolation_mode(&vir_ty),
                });
            }

            public_params.push(VirParam {
                name: name.clone(),
                ty: vir_ty.clone(),
                mode: public_mode,
            });
            fn_params.push(VirParam {
                name,
                ty: vir_ty,
                mode: effective_mode,
            });
        }

        let ret_ty = self.lower_val_type(&func.ret_ty)?;
        let body = self.lower_expr(&func.body)?;

        Ok((
            VirFn {
                is_pub,
                name: vir_name,
                params: fn_params,
                ret_ty,
                body,
            },
            public_params,
            staged_params,
        ))
    }

    fn bind_local(&mut self, id: LocalId, raw_name: &str, mutable: bool) -> String {
        if let Some(existing) = self.local_names.get(&id) {
            return existing.clone();
        }
        if raw_name == "_" && !mutable {
            self.local_names.insert(id, "_".to_string());
            return "_".to_string();
        }
        let base = if raw_name == "_" {
            "_unused".to_string()
        } else {
            let sanitized = raw_name.replace('$', "__");
            if sanitized.is_empty() {
                "_v".to_string()
            } else {
                sanitized
            }
        };
        let unique = self.alloc_unique_name(&base);
        self.local_names.insert(id, unique.clone());
        unique
    }

    fn alloc_unique_name(&mut self, base: &str) -> String {
        if self.used_names.insert(base.to_string()) {
            return base.to_string();
        }
        let mut suffix = 1usize;
        loop {
            let candidate = format!("{base}_{suffix}");
            if self.used_names.insert(candidate.clone()) {
                return candidate;
            }
            suffix += 1;
        }
    }

    fn alloc_fresh_synthetic(&mut self, prefix: &str) -> String {
        loop {
            let idx = self.fresh_counter;
            self.fresh_counter += 1;
            let candidate = format!("{prefix}_{idx}");
            if self.used_names.insert(candidate.clone()) {
                return candidate;
            }
        }
    }

    fn resolve_local(&self, id: LocalId, name: &str) -> Result<String, VirLowerError> {
        self.local_names
            .get(&id)
            .cloned()
            .ok_or_else(|| VirLowerError::UnknownLocal {
                fn_name: self.fn_name.to_string(),
                local_id: id,
                name: name.to_string(),
            })
    }

    fn lower_val_type(&self, ty: &ValType) -> Result<VirType, VirLowerError> {
        lower_type(ty, self.fn_names, &self.fn_name)
    }

    fn resolve_pred_fn(&self, pred_id: FnId, pred_name: &str) -> Result<String, VirLowerError> {
        self.fn_names
            .get(&pred_id)
            .cloned()
            .ok_or_else(|| VirLowerError::UnknownFunction {
                fn_name: self.fn_name.clone(),
                callee_id: pred_id,
                callee_name: pred_name.to_string(),
            })
    }

    fn lower_stmts(&mut self, stmts: &[TypedStmt]) -> Result<Vec<VirStmt>, VirLowerError> {
        let mut out = Vec::with_capacity(stmts.len());
        for s in stmts {
            out.push(self.lower_stmt(s)?);
        }
        Ok(out)
    }

    fn lower_stmt(&mut self, stmt: &TypedStmt) -> Result<VirStmt, VirLowerError> {
        match stmt {
            TypedStmt::Let {
                id,
                name,
                mutable,
                ty,
                value,
                ..
            } => {
                // Lower initializer before binding `id` so `let x = x + 1;` reads the outer `x`.
                let vir_value = self.lower_expr(value)?;
                let unique = self.bind_local(*id, name, *mutable);
                Ok(VirStmt::Let {
                    name: unique,
                    mutable: *mutable,
                    ty: self.lower_val_type(ty)?,
                    value: vir_value,
                })
            }
            TypedStmt::Assign {
                id: target,
                name,
                value,
                ..
            } => {
                let target_name = self.resolve_local(*target, name)?;

                // Recognize in-place container self-updates (`s1-k1-implementation-plan.md` §3.4):
                // - `target = MapInsert(target, key, val)`  -> `VirStmt::MapSet`
                // - `target = MapRemove(target, key)`       -> `VirStmt::MapRemove`
                // - `target = ListPush(target, elem)`       -> `VirStmt::ListPush`
                if let TypedExprKind::ContainerOp(cop) = &value.kind {
                    match cop {
                        TypedContainerOp::MapInsert { map, key, val } if matches!(&map.kind, TypedExprKind::Local { id, .. } if id == target) =>
                        {
                            return Ok(VirStmt::MapSet {
                                target: target_name,
                                key: self.lower_expr(key)?,
                                val: self.lower_expr(val)?,
                            });
                        }
                        TypedContainerOp::MapRemove { map, key } if matches!(&map.kind, TypedExprKind::Local { id, .. } if id == target) =>
                        {
                            return Ok(VirStmt::MapRemove {
                                target: target_name,
                                key: self.lower_expr(key)?,
                            });
                        }
                        TypedContainerOp::ListPush { list, elem } if matches!(&list.kind, TypedExprKind::Local { id, .. } if id == target) =>
                        {
                            return Ok(VirStmt::ListPush {
                                target: target_name,
                                elem: self.lower_expr(elem)?,
                            });
                        }
                        _ => {}
                    }
                }

                Ok(VirStmt::Assign {
                    target: target_name,
                    value: self.lower_expr(value)?,
                })
            }
            TypedStmt::For {
                pattern,
                iter,
                body,
                ..
            } => {
                let vir_iter = self.lower_expr(iter)?;
                let Some(iter_ty) = iter.ty.as_ref() else {
                    return Err(VirLowerError::MissingExprType {
                        fn_name: self.fn_name.to_string(),
                        context: "`for` loop iterable".to_string(),
                    });
                };
                match iter_ty {
                    ValType::List(_) => {
                        let elem_pat = self.lower_pattern(pattern)?;
                        let vir_body = self.lower_stmts(body)?;
                        Ok(VirStmt::ForList {
                            elem_pat,
                            list: vir_iter,
                            body: vir_body,
                        })
                    }
                    ValType::Bytes => {
                        let elem_pat = self.lower_pattern(pattern)?;
                        let vir_body = self.lower_stmts(body)?;
                        Ok(VirStmt::ForBytes {
                            elem_pat,
                            bytes: vir_iter,
                            body: vir_body,
                        })
                    }
                    ValType::Map(_, _) => match pattern {
                        TypedPattern::Tuple(ps, _) if ps.len() == 2 => {
                            let key_pat = self.lower_pattern(&ps[0])?;
                            let val_pat = self.lower_pattern(&ps[1])?;
                            let vir_body = self.lower_stmts(body)?;
                            Ok(VirStmt::ForMap {
                                key_pat,
                                val_pat,
                                map: vir_iter,
                                body: vir_body,
                            })
                        }
                        TypedPattern::Wildcard(_) => {
                            let vir_body = self.lower_stmts(body)?;
                            Ok(VirStmt::ForMap {
                                key_pat: VirPattern::Wildcard,
                                val_pat: VirPattern::Wildcard,
                                map: vir_iter,
                                body: vir_body,
                            })
                        }
                        TypedPattern::Bind { id, name, ty, .. } => {
                            let k_name = self.alloc_unique_name("__k");
                            let v_name = self.alloc_unique_name("__v");
                            let bound_name = self.bind_local(*id, name, false);
                            let mut vir_body = Vec::with_capacity(body.len() + 1);
                            vir_body.push(VirStmt::Let {
                                name: bound_name,
                                mutable: false,
                                ty: self.lower_val_type(ty)?,
                                value: VirExpr::TupleLit(vec![
                                    VirExpr::Var(k_name.clone()),
                                    VirExpr::Var(v_name.clone()),
                                ]),
                            });
                            for s in body {
                                vir_body.push(self.lower_stmt(s)?);
                            }
                            Ok(VirStmt::ForMap {
                                key_pat: VirPattern::Bind(k_name),
                                val_pat: VirPattern::Bind(v_name),
                                map: vir_iter,
                                body: vir_body,
                            })
                        }
                        _ => Err(VirLowerError::UnsupportedMapLoopPattern {
                            fn_name: self.fn_name.to_string(),
                            context: "`for` loop over `Map`".to_string(),
                        }),
                    },
                    other => Err(VirLowerError::UnexpectedCollectionType {
                        fn_name: self.fn_name.to_string(),
                        context: "`for` loop iterable".to_string(),
                        found: other.to_string(),
                    }),
                }
            }
            TypedStmt::Expr { expr, .. } => Ok(VirStmt::Expr(self.lower_expr(expr)?)),
        }
    }

    fn lower_pattern(&mut self, pat: &TypedPattern) -> Result<VirPattern, VirLowerError> {
        match pat {
            TypedPattern::Wildcard(_) => Ok(VirPattern::Wildcard),
            TypedPattern::Bind { id, name, .. } => {
                let unique = self.bind_local(*id, name, false);
                Ok(VirPattern::Bind(unique))
            }
            TypedPattern::BoolLit(b, _) => Ok(VirPattern::BoolLit(*b)),
            TypedPattern::IntLit(n, _) => Ok(VirPattern::from_bigint(n)),
            TypedPattern::I64Lit(i, _) => Ok(VirPattern::I64Lit(*i)),
            TypedPattern::U64Lit(u, _) => Ok(VirPattern::U64Lit(*u)),
            TypedPattern::U32Lit(u, _) => Ok(VirPattern::U32Lit(*u)),
            TypedPattern::U8Lit(u, _) => Ok(VirPattern::U8Lit(*u)),
            TypedPattern::BytesLit(bs, _) => Ok(VirPattern::BytesLit(bs.clone())),
            TypedPattern::Tuple(ps, _) => {
                let mut lowered = Vec::with_capacity(ps.len());
                for p in ps {
                    lowered.push(self.lower_pattern(p)?);
                }
                Ok(VirPattern::Tuple(lowered))
            }
            TypedPattern::OptionSome(inner, _) => {
                Ok(VirPattern::OptionSome(Box::new(self.lower_pattern(inner)?)))
            }
            TypedPattern::OptionNone(_) => Ok(VirPattern::OptionNone),
            TypedPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload,
                ..
            } => {
                let enum_decl = self
                    .module
                    .enum_decl(*enum_id)
                    .ok_or(VirLowerError::UnknownEnum { enum_id: *enum_id })?;
                let (variant_name, _) = enum_decl.variants.get(*variant_idx).ok_or_else(|| {
                    VirLowerError::UnknownEnumVariant {
                        enum_name: enum_decl.name.clone(),
                        variant_idx: *variant_idx,
                    }
                })?;
                let lowered_payload = match payload {
                    Some(p) => Some(Box::new(self.lower_pattern(p)?)),
                    None => None,
                };
                Ok(VirPattern::EnumVariant {
                    enum_name: enum_decl.name.clone(),
                    variant_name: variant_name.clone(),
                    payload: lowered_payload,
                })
            }
        }
    }

    fn lower_expr(&mut self, expr: &TypedExpr) -> Result<VirExpr, VirLowerError> {
        match &expr.kind {
            TypedExprKind::IntLit(n) => Ok(VirExpr::from_bigint(n)),
            TypedExprKind::I64Lit(i) => Ok(VirExpr::I64Lit(*i)),
            TypedExprKind::U64Lit(u) => Ok(VirExpr::U64Lit(*u)),
            TypedExprKind::U32Lit(u) => Ok(VirExpr::U32Lit(*u)),
            TypedExprKind::U8Lit(u) => Ok(VirExpr::U8Lit(*u)),
            TypedExprKind::BytesLit(bs) => Ok(VirExpr::BytesLit(bs.clone())),
            TypedExprKind::BoolLit(b) => Ok(VirExpr::BoolLit(*b)),
            TypedExprKind::IntCast {
                expr: inner,
                from_ty,
                to_ty,
                checked,
            } => Ok(VirExpr::IntCast {
                from_ty: self.lower_val_type(from_ty)?,
                to_ty: self.lower_val_type(to_ty)?,
                checked: *checked,
                expr: Box::new(self.lower_expr(inner)?),
            }),
            TypedExprKind::Local { id, name } => {
                if let Some(orig_param_name) = self.old_local_to_param_name.get(id) {
                    return Ok(VirExpr::OldBase(orig_param_name.clone()));
                }
                Ok(VirExpr::Var(self.resolve_local(*id, name)?))
            }
            TypedExprKind::TupleLit(items) => {
                if items.is_empty() {
                    Ok(VirExpr::Unit)
                } else {
                    let mut lowered = Vec::with_capacity(items.len());
                    for item in items {
                        lowered.push(self.lower_expr(item)?);
                    }
                    Ok(VirExpr::TupleLit(lowered))
                }
            }
            TypedExprKind::TupleProj { tuple, index } => Ok(VirExpr::TupleProj {
                tuple: Box::new(self.lower_expr(tuple)?),
                index: *index,
            }),
            TypedExprKind::OptionSome { value, .. } => {
                Ok(VirExpr::OptionSome(Box::new(self.lower_expr(value)?)))
            }
            TypedExprKind::OptionNone { elem_ty } => Ok(VirExpr::OptionNone {
                elem_ty: self.lower_val_type(elem_ty)?,
            }),
            TypedExprKind::ListLit { elem_ty, items } => {
                let mut lowered = Vec::with_capacity(items.len());
                for item in items {
                    lowered.push(self.lower_expr(item)?);
                }
                Ok(VirExpr::ListLit {
                    elem_ty: self.lower_val_type(elem_ty)?,
                    items: lowered,
                })
            }
            TypedExprKind::MapLit {
                key_ty,
                val_ty,
                entries,
            } => {
                let mut lowered = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    lowered.push((self.lower_expr(k)?, self.lower_expr(v)?));
                }
                Ok(VirExpr::MapLit {
                    key_ty: self.lower_val_type(key_ty)?,
                    val_ty: self.lower_val_type(val_ty)?,
                    entries: lowered,
                })
            }
            TypedExprKind::StructLit { id, fields } => {
                let decl = self
                    .module
                    .struct_decl(*id)
                    .ok_or(VirLowerError::UnknownStruct { struct_id: *id })?;
                if fields.len() != decl.fields.len() {
                    return Err(VirLowerError::StructFieldCountMismatch {
                        struct_name: decl.name.clone(),
                        expected: decl.fields.len(),
                        actual: fields.len(),
                    });
                }
                let mut lowered_fields = Vec::with_capacity(fields.len());
                for ((fname, _), fexpr) in decl.fields.iter().zip(fields.iter()) {
                    lowered_fields.push((fname.clone(), self.lower_expr(fexpr)?));
                }
                Ok(VirExpr::StructLit {
                    struct_name: decl.name.clone(),
                    fields: lowered_fields,
                })
            }
            TypedExprKind::FieldProj {
                base,
                struct_id,
                field_idx,
                ..
            } => {
                let decl =
                    self.module
                        .struct_decl(*struct_id)
                        .ok_or(VirLowerError::UnknownStruct {
                            struct_id: *struct_id,
                        })?;
                let (field_name, _) = decl.fields.get(*field_idx).ok_or_else(|| {
                    VirLowerError::UnknownStructField {
                        struct_name: decl.name.clone(),
                        field_idx: *field_idx,
                    }
                })?;
                Ok(VirExpr::FieldAccess {
                    base: Box::new(self.lower_expr(base)?),
                    field: field_name.clone(),
                })
            }
            TypedExprKind::EnumLit {
                id,
                variant_idx,
                payload,
            } => {
                let decl = self
                    .module
                    .enum_decl(*id)
                    .ok_or(VirLowerError::UnknownEnum { enum_id: *id })?;
                let (variant_name, _) = decl.variants.get(*variant_idx).ok_or_else(|| {
                    VirLowerError::UnknownEnumVariant {
                        enum_name: decl.name.clone(),
                        variant_idx: *variant_idx,
                    }
                })?;
                let lowered_payload = match payload {
                    Some(p) => Some(Box::new(self.lower_expr(p)?)),
                    None => None,
                };
                Ok(VirExpr::EnumVariant {
                    enum_name: decl.name.clone(),
                    variant_name: variant_name.clone(),
                    payload: lowered_payload,
                })
            }
            TypedExprKind::Unary { op, expr: inner } => {
                let vir_op = match op {
                    UnaryOp::Neg => VirUnaryOp::Neg,
                    UnaryOp::Not => VirUnaryOp::Not,
                };
                let operand_ty = match inner.ty.as_ref() {
                    Some(t) => self.lower_val_type(t)?,
                    None => match op {
                        UnaryOp::Not => VirType::Bool,
                        UnaryOp::Neg => match expr.ty.as_ref() {
                            Some(t) => self.lower_val_type(t)?,
                            None => {
                                return Err(VirLowerError::MissingExprType {
                                    fn_name: self.fn_name.to_string(),
                                    context: "unary negation operand".to_string(),
                                });
                            }
                        },
                    },
                };
                Ok(VirExpr::Unary {
                    op: vir_op,
                    operand_ty,
                    expr: Box::new(self.lower_expr(inner)?),
                })
            }
            TypedExprKind::Binary { op, lhs, rhs } => {
                if *op == BinOp::Concat {
                    return Ok(VirExpr::ContainerOp(VirContainerOp::ListConcat {
                        lhs: Box::new(self.lower_expr(lhs)?),
                        rhs: Box::new(self.lower_expr(rhs)?),
                    }));
                }

                let vir_op = match op {
                    BinOp::Add => VirBinOp::Add,
                    BinOp::Sub => VirBinOp::Sub,
                    BinOp::Mul => VirBinOp::Mul,
                    BinOp::Div => VirBinOp::Div,
                    BinOp::Mod => VirBinOp::Mod,
                    BinOp::Eq => VirBinOp::Eq,
                    BinOp::Ne => VirBinOp::Ne,
                    BinOp::Lt => VirBinOp::Lt,
                    BinOp::Le => VirBinOp::Le,
                    BinOp::Gt => VirBinOp::Gt,
                    BinOp::Ge => VirBinOp::Ge,
                    BinOp::And => VirBinOp::And,
                    BinOp::Or => VirBinOp::Or,
                    BinOp::Concat => unreachable!(),
                };

                let operand_ty = match op {
                    BinOp::And | BinOp::Or => VirType::Bool,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                        let ty = lhs
                            .ty
                            .as_ref()
                            .or(rhs.ty.as_ref())
                            .or(expr.ty.as_ref())
                            .ok_or_else(|| VirLowerError::MissingExprType {
                                fn_name: self.fn_name.to_string(),
                                context: format!("binary arithmetic operator `{op:?}`"),
                            })?;
                        self.lower_val_type(ty)?
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        let ty = lhs.ty.as_ref().or(rhs.ty.as_ref()).ok_or_else(|| {
                            VirLowerError::MissingExprType {
                                fn_name: self.fn_name.to_string(),
                                context: format!("binary comparison operator `{op:?}`"),
                            }
                        })?;
                        self.lower_val_type(ty)?
                    }
                    BinOp::Concat => unreachable!(),
                };

                Ok(VirExpr::Binary {
                    op: vir_op,
                    operand_ty,
                    lhs: Box::new(self.lower_expr(lhs)?),
                    rhs: Box::new(self.lower_expr(rhs)?),
                })
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => Ok(VirExpr::If {
                cond: Box::new(self.lower_expr(cond)?),
                then_branch: Box::new(self.lower_expr(then_branch)?),
                else_branch: match else_branch {
                    Some(eb) => Some(Box::new(self.lower_expr(eb)?)),
                    None => None,
                },
            }),
            TypedExprKind::Match { scrutinee, arms } => {
                let vir_scrut = self.lower_expr(scrutinee)?;
                let mut vir_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let pattern = self.lower_pattern(&arm.pattern)?;
                    let guard = match &arm.guard {
                        Some(g) => Some(self.lower_expr(g)?),
                        None => None,
                    };
                    let body = self.lower_expr(&arm.body)?;
                    vir_arms.push(VirMatchArm {
                        pattern,
                        guard,
                        body,
                    });
                }
                Ok(VirExpr::Match {
                    scrutinee: Box::new(vir_scrut),
                    arms: vir_arms,
                })
            }
            TypedExprKind::Call {
                target,
                callee_name,
                args,
                ..
            } => match target {
                CallTarget::Contract(_) => Err(VirLowerError::ContractCallInExecutable {
                    fn_name: self.fn_name.to_string(),
                    contract_name: callee_name.clone(),
                }),
                CallTarget::Function(fid) => {
                    let base_callee = self
                        .fn_names
                        .get(fid)
                        .ok_or_else(|| VirLowerError::UnknownFunction {
                            fn_name: self.fn_name.to_string(),
                            callee_id: *fid,
                            callee_name: callee_name.clone(),
                        })?
                        .clone();
                    let param_modes = self.fn_param_modes.get(fid).ok_or_else(|| {
                        VirLowerError::UnknownFunction {
                            fn_name: self.fn_name.to_string(),
                            callee_id: *fid,
                            callee_name: callee_name.clone(),
                        }
                    })?;
                    if args.len() != param_modes.len() {
                        return Err(VirLowerError::CallArityMismatch {
                            caller: self.fn_name.to_string(),
                            callee: base_callee,
                            expected: param_modes.len(),
                            actual: args.len(),
                        });
                    }

                    let mut inout_count = 0usize;
                    let mut staged_inout_count = 0usize;
                    for (arg, &mode) in args.iter().zip(param_modes.iter()) {
                        if arg.is_inout || mode == VirPassMode::InOutMut {
                            inout_count += 1;
                            if matches!(
                                &arg.expr.kind,
                                TypedExprKind::Local { id, .. }
                                    if self.staged_locals.contains_key(id)
                            ) {
                                staged_inout_count += 1;
                            }
                        }
                    }

                    if staged_inout_count > 0 {
                        if staged_inout_count != inout_count {
                            return Err(VirLowerError::UnsupportedStagedInOutCall {
                                caller: self.fn_name.to_string(),
                                callee: base_callee,
                                detail: "cannot mix staged and non-staged `inout` arguments in a single call".to_string(),
                            });
                        }

                        let callee_fn = self.fn_by_id.get(fid).copied().ok_or_else(|| {
                            VirLowerError::UnknownFunction {
                                fn_name: self.fn_name.to_string(),
                                callee_id: *fid,
                                callee_name: callee_name.clone(),
                            }
                        })?;

                        let vir_callee = if self.current_fn_id == Some(*fid) {
                            self.fn_name.to_string()
                        } else if callee_fn.verify_policy.is_some() {
                            return Err(VirLowerError::UnsupportedStagedInOutCall {
                                caller: self.fn_name.to_string(),
                                callee: base_callee,
                                detail: "cannot invoke another `@verify` function with a staged `inout` argument without bypassing its wrapper".to_string(),
                            });
                        } else if let Some(reg) = self.staged_registry.as_deref_mut() {
                            reg.ensure_helper_staged(*fid)
                        } else {
                            return Err(VirLowerError::UnsupportedStagedInOutCall {
                                caller: self.fn_name.to_string(),
                                callee: base_callee,
                                detail: "staged helper synthesis is unavailable in this context"
                                    .to_string(),
                            });
                        };

                        let mut vir_args = Vec::with_capacity(args.len());
                        for (arg, callee_param) in args.iter().zip(callee_fn.params.iter()) {
                            let vir_ty = self.lower_val_type(&callee_param.ty)?;
                            let pass_mode = staged_param_pass_mode(callee_param.mode, &vir_ty);
                            vir_args.push(VirCallArg {
                                is_inout: arg.is_inout,
                                pass_mode,
                                expr: self.lower_expr(&arg.expr)?,
                            });
                        }
                        Ok(VirExpr::Call {
                            callee: vir_callee,
                            args: vir_args,
                        })
                    } else {
                        let vir_callee = if inout_count == 0
                            && self.current_fn_id == Some(*fid)
                            && let Some(raw_name) = self.self_raw_name.as_deref()
                        {
                            raw_name.to_string()
                        } else {
                            base_callee
                        };
                        let mut vir_args = Vec::with_capacity(args.len());
                        for (arg, &pass_mode) in args.iter().zip(param_modes.iter()) {
                            vir_args.push(VirCallArg {
                                is_inout: arg.is_inout,
                                pass_mode,
                                expr: self.lower_expr(&arg.expr)?,
                            });
                        }
                        Ok(VirExpr::Call {
                            callee: vir_callee,
                            args: vir_args,
                        })
                    }
                }
            },
            TypedExprKind::ContainerOp(cop) => {
                Ok(VirExpr::ContainerOp(self.lower_container_op(cop)?))
            }
            TypedExprKind::Quantifier {
                kind,
                pattern,
                coll,
                body,
                ..
            } => self.lower_quantifier(*kind, pattern, coll, body),
            TypedExprKind::Return { value } => {
                Ok(VirExpr::Return(Box::new(self.lower_expr(value)?)))
            }
            TypedExprKind::Block { stmts, tail } => {
                let vir_stmts = self.lower_stmts(stmts)?;
                let vir_tail = match tail {
                    Some(t) => Some(Box::new(self.lower_expr(t)?)),
                    None => None,
                };
                if vir_stmts.is_empty()
                    && let Some(boxed) = vir_tail
                {
                    if matches!(*boxed, VirExpr::Block { .. }) {
                        return Ok(*boxed);
                    }
                    return Ok(VirExpr::Block {
                        stmts: vir_stmts,
                        tail: Some(boxed),
                    });
                }
                Ok(VirExpr::Block {
                    stmts: vir_stmts,
                    tail: vir_tail,
                })
            }
            TypedExprKind::CheckedCheck {
                inner_ty,
                pred_id,
                pred_name,
                expr: inner,
            } => Ok(VirExpr::CheckedCheck {
                inner_ty: self.lower_val_type(inner_ty)?,
                pred_fn: self.resolve_pred_fn(*pred_id, pred_name)?,
                expr: Box::new(self.lower_expr(inner)?),
            }),
            TypedExprKind::CheckedFromProved {
                inner_ty,
                pred_id,
                pred_name,
                expr: inner,
            } => Ok(VirExpr::CheckedFromProved {
                inner_ty: self.lower_val_type(inner_ty)?,
                pred_fn: self.resolve_pred_fn(*pred_id, pred_name)?,
                expr: Box::new(self.lower_expr(inner)?),
            }),
            TypedExprKind::CheckedValue {
                inner_ty,
                pred_id,
                pred_name,
                expr: inner,
            } => Ok(VirExpr::CheckedValue {
                inner_ty: self.lower_val_type(inner_ty)?,
                pred_fn: self.resolve_pred_fn(*pred_id, pred_name)?,
                expr: Box::new(self.lower_expr(inner)?),
            }),
        }
    }

    fn lower_container_op(
        &mut self,
        cop: &TypedContainerOp,
    ) -> Result<VirContainerOp, VirLowerError> {
        match cop {
            TypedContainerOp::BytesLen(bytes) => {
                Ok(VirContainerOp::BytesLen(Box::new(self.lower_expr(bytes)?)))
            }
            TypedContainerOp::BytesIsEmpty(bytes) => Ok(VirContainerOp::BytesIsEmpty(Box::new(
                self.lower_expr(bytes)?,
            ))),
            TypedContainerOp::BytesGet { bytes, index } => Ok(VirContainerOp::BytesGet {
                bytes: Box::new(self.lower_expr(bytes)?),
                index: Box::new(self.lower_expr(index)?),
            }),
            TypedContainerOp::BytesSlice { bytes, start, end } => Ok(VirContainerOp::BytesSlice {
                bytes: Box::new(self.lower_expr(bytes)?),
                start: Box::new(self.lower_expr(start)?),
                end: Box::new(self.lower_expr(end)?),
            }),
            TypedContainerOp::BytesToList(bytes) => Ok(VirContainerOp::BytesToList(Box::new(
                self.lower_expr(bytes)?,
            ))),
            TypedContainerOp::BytesFromList(list) => Ok(VirContainerOp::BytesFromList(Box::new(
                self.lower_expr(list)?,
            ))),
            TypedContainerOp::ListLen(list) => {
                Ok(VirContainerOp::ListLen(Box::new(self.lower_expr(list)?)))
            }
            TypedContainerOp::ListIsEmpty(list) => Ok(VirContainerOp::ListIsEmpty(Box::new(
                self.lower_expr(list)?,
            ))),
            TypedContainerOp::ListGet { list, index } => Ok(VirContainerOp::ListGet {
                list: Box::new(self.lower_expr(list)?),
                index: Box::new(self.lower_expr(index)?),
            }),
            TypedContainerOp::ListContains { list, elem } => Ok(VirContainerOp::ListContains {
                list: Box::new(self.lower_expr(list)?),
                elem: Box::new(self.lower_expr(elem)?),
            }),
            TypedContainerOp::ListPush { list, elem } => Ok(VirContainerOp::ListPush {
                list: Box::new(self.lower_expr(list)?),
                elem: Box::new(self.lower_expr(elem)?),
            }),
            TypedContainerOp::ListSumInt(list) => {
                Ok(VirContainerOp::ListSumInt(Box::new(self.lower_expr(list)?)))
            }
            TypedContainerOp::ListMap { list, param, body } => {
                let vir_list = self.lower_expr(list)?;
                let param_name = self.bind_local(param.id, &param.name, false);
                let param_ty = self.lower_val_type(&param.ty)?;
                let vir_body = self.lower_expr(body)?;
                Ok(VirContainerOp::ListMap {
                    list: Box::new(vir_list),
                    param_name,
                    param_ty,
                    body: Box::new(vir_body),
                })
            }
            TypedContainerOp::ListFilter { list, param, body } => {
                let vir_list = self.lower_expr(list)?;
                let param_name = self.bind_local(param.id, &param.name, false);
                let param_ty = self.lower_val_type(&param.ty)?;
                let vir_body = self.lower_expr(body)?;
                Ok(VirContainerOp::ListFilter {
                    list: Box::new(vir_list),
                    param_name,
                    param_ty,
                    body: Box::new(vir_body),
                })
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                let vir_list = self.lower_expr(list)?;
                let vir_init = self.lower_expr(init)?;
                let acc_name = self.bind_local(acc_param.id, &acc_param.name, false);
                let acc_ty = self.lower_val_type(&acc_param.ty)?;
                let elem_name = self.bind_local(elem_param.id, &elem_param.name, false);
                let elem_ty = self.lower_val_type(&elem_param.ty)?;
                let vir_body = self.lower_expr(body)?;
                Ok(VirContainerOp::ListFold {
                    list: Box::new(vir_list),
                    init: Box::new(vir_init),
                    acc_name,
                    acc_ty,
                    elem_name,
                    elem_ty,
                    body: Box::new(vir_body),
                })
            }
            TypedContainerOp::MapLen(map) => {
                Ok(VirContainerOp::MapLen(Box::new(self.lower_expr(map)?)))
            }
            TypedContainerOp::MapContains { map, key } => Ok(VirContainerOp::MapContains {
                map: Box::new(self.lower_expr(map)?),
                key: Box::new(self.lower_expr(key)?),
            }),
            TypedContainerOp::MapGet { map, key } => Ok(VirContainerOp::MapGet {
                map: Box::new(self.lower_expr(map)?),
                key: Box::new(self.lower_expr(key)?),
            }),
            TypedContainerOp::MapInsert { map, key, val } => Ok(VirContainerOp::MapInsert {
                map: Box::new(self.lower_expr(map)?),
                key: Box::new(self.lower_expr(key)?),
                val: Box::new(self.lower_expr(val)?),
            }),
            TypedContainerOp::MapRemove { map, key } => Ok(VirContainerOp::MapRemove {
                map: Box::new(self.lower_expr(map)?),
                key: Box::new(self.lower_expr(key)?),
            }),
            TypedContainerOp::MapKeys(map) => {
                Ok(VirContainerOp::MapKeys(Box::new(self.lower_expr(map)?)))
            }
            TypedContainerOp::MapValues(map) => {
                Ok(VirContainerOp::MapValues(Box::new(self.lower_expr(map)?)))
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                let vir_map = self.lower_expr(map)?;
                let key_name = self.bind_local(key_param.id, &key_param.name, false);
                let key_ty = self.lower_val_type(&key_param.ty)?;
                let val_name = self.bind_local(val_param.id, &val_param.name, false);
                let val_ty = self.lower_val_type(&val_param.ty)?;
                let vir_body = self.lower_expr(body)?;
                Ok(VirContainerOp::MapMapValues {
                    map: Box::new(vir_map),
                    key_name,
                    key_ty,
                    val_name,
                    val_ty,
                    body: Box::new(vir_body),
                })
            }
        }
    }

    fn lower_quantifier(
        &mut self,
        kind: QuantifierKind,
        pattern: &TypedPattern,
        coll: &TypedExpr,
        body: &TypedExpr,
    ) -> Result<VirExpr, VirLowerError> {
        let vir_coll = self.lower_expr(coll)?;
        let Some(coll_ty) = coll.ty.as_ref() else {
            return Err(VirLowerError::MissingExprType {
                fn_name: self.fn_name.to_string(),
                context: "quantifier collection".to_string(),
            });
        };

        let acc_name = self.alloc_fresh_synthetic("__q");
        let init_val = match kind {
            QuantifierKind::Forall => true,
            QuantifierKind::Exists => false,
        };

        let loop_stmt = match coll_ty {
            ValType::List(_) => {
                let elem_pat = self.lower_pattern(pattern)?;
                let vir_body = self.lower_expr(body)?;
                let check_stmt = build_quantifier_check(kind, &acc_name, vir_body);
                VirStmt::ForList {
                    elem_pat,
                    list: vir_coll,
                    body: vec![check_stmt],
                }
            }
            ValType::Bytes => {
                let elem_pat = self.lower_pattern(pattern)?;
                let vir_body = self.lower_expr(body)?;
                let check_stmt = build_quantifier_check(kind, &acc_name, vir_body);
                VirStmt::ForBytes {
                    elem_pat,
                    bytes: vir_coll,
                    body: vec![check_stmt],
                }
            }
            ValType::Map(_, _) => match pattern {
                TypedPattern::Tuple(ps, _) if ps.len() == 2 => {
                    let key_pat = self.lower_pattern(&ps[0])?;
                    let val_pat = self.lower_pattern(&ps[1])?;
                    let vir_body = self.lower_expr(body)?;
                    let check_stmt = build_quantifier_check(kind, &acc_name, vir_body);
                    VirStmt::ForMap {
                        key_pat,
                        val_pat,
                        map: vir_coll,
                        body: vec![check_stmt],
                    }
                }
                TypedPattern::Wildcard(_) => {
                    let vir_body = self.lower_expr(body)?;
                    let check_stmt = build_quantifier_check(kind, &acc_name, vir_body);
                    VirStmt::ForMap {
                        key_pat: VirPattern::Wildcard,
                        val_pat: VirPattern::Wildcard,
                        map: vir_coll,
                        body: vec![check_stmt],
                    }
                }
                TypedPattern::Bind { id, name, ty, .. } => {
                    let k_name = self.alloc_unique_name("__k");
                    let v_name = self.alloc_unique_name("__v");
                    let bound_name = self.bind_local(*id, name, false);
                    let vir_body = self.lower_expr(body)?;
                    let bind_stmt = VirStmt::Let {
                        name: bound_name,
                        mutable: false,
                        ty: self.lower_val_type(ty)?,
                        value: VirExpr::TupleLit(vec![
                            VirExpr::Var(k_name.clone()),
                            VirExpr::Var(v_name.clone()),
                        ]),
                    };
                    let check_stmt = build_quantifier_check(kind, &acc_name, vir_body);
                    VirStmt::ForMap {
                        key_pat: VirPattern::Bind(k_name),
                        val_pat: VirPattern::Bind(v_name),
                        map: vir_coll,
                        body: vec![bind_stmt, check_stmt],
                    }
                }
                _ => {
                    return Err(VirLowerError::UnsupportedMapLoopPattern {
                        fn_name: self.fn_name.to_string(),
                        context: "quantifier over `Map`".to_string(),
                    });
                }
            },
            other => {
                return Err(VirLowerError::UnexpectedCollectionType {
                    fn_name: self.fn_name.to_string(),
                    context: "quantifier collection".to_string(),
                    found: other.to_string(),
                });
            }
        };

        Ok(VirExpr::Block {
            stmts: vec![
                VirStmt::Let {
                    name: acc_name.clone(),
                    mutable: true,
                    ty: VirType::Bool,
                    value: VirExpr::BoolLit(init_val),
                },
                loop_stmt,
            ],
            tail: Some(Box::new(VirExpr::Var(acc_name))),
        })
    }
}

fn build_quantifier_check(kind: QuantifierKind, acc_name: &str, vir_body: VirExpr) -> VirStmt {
    let (cond, set_val) = match kind {
        QuantifierKind::Forall => (
            VirExpr::Unary {
                op: VirUnaryOp::Not,
                operand_ty: VirType::Bool,
                expr: Box::new(vir_body),
            },
            false,
        ),
        QuantifierKind::Exists => (vir_body, true),
    };

    VirStmt::Expr(VirExpr::If {
        cond: Box::new(cond),
        then_branch: Box::new(VirExpr::Block {
            stmts: vec![
                VirStmt::Assign {
                    target: acc_name.to_string(),
                    value: VirExpr::BoolLit(set_val),
                },
                VirStmt::Break,
            ],
            tail: None,
        }),
        else_branch: None,
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use vouch_front::ast::FnFlavor;
    use vouch_front::sema::{CallEventId, ContractId, FnRole, TypedCallArg};
    use vouch_front::span::{FileId, Span};
    use vouch_sir::{SirFunction, compile, compile_single};

    use super::*;

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn read_repo_file(rel: &str) -> String {
        std::fs::read_to_string(repo_root().join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"))
    }

    fn compile_and_lower_single(name: &str, src: &str) -> VirModule {
        let (sm, res) = compile_single(name, src);
        let sir = res.unwrap_or_else(|ds| {
            let formatted: Vec<String> = ds.iter().map(|d| sm.format_diagnostic(d)).collect();
            panic!("failed to compile {name}:\n{}", formatted.join("\n"));
        });
        lower_sir_to_vir(&sir).unwrap_or_else(|e| panic!("failed to lower {name} to VIR: {e}"))
    }

    fn compile_and_lower_multi(sources: &[(&str, &str)]) -> VirModule {
        let owned: Vec<(String, String)> = sources
            .iter()
            .map(|(n, s)| ((*n).to_string(), (*s).to_string()))
            .collect();
        let (sm, res) = compile(&owned);
        let sir = res.unwrap_or_else(|ds| {
            let formatted: Vec<String> = ds.iter().map(|d| sm.format_diagnostic(d)).collect();
            panic!("failed to compile sources:\n{}", formatted.join("\n"));
        });
        lower_sir_to_vir(&sir).unwrap_or_else(|e| panic!("failed to lower sources to VIR: {e}"))
    }

    fn walk_expr_stmts(expr: &VirExpr, f: &mut impl FnMut(&VirStmt)) {
        match expr {
            VirExpr::Block { stmts, tail } => {
                for s in stmts {
                    walk_stmt(s, f);
                }
                if let Some(t) = tail {
                    walk_expr_stmts(t, f);
                }
            }
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                walk_expr_stmts(cond, f);
                walk_expr_stmts(then_branch, f);
                if let Some(eb) = else_branch {
                    walk_expr_stmts(eb, f);
                }
            }
            VirExpr::Match { scrutinee, arms } => {
                walk_expr_stmts(scrutinee, f);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        walk_expr_stmts(g, f);
                    }
                    walk_expr_stmts(&arm.body, f);
                }
            }
            VirExpr::Unary { expr: inner, .. }
            | VirExpr::IntCast { expr: inner, .. }
            | VirExpr::TupleProj { tuple: inner, .. }
            | VirExpr::OptionSome(inner)
            | VirExpr::FieldAccess { base: inner, .. }
            | VirExpr::Return(inner)
            | VirExpr::CheckedCheck { expr: inner, .. }
            | VirExpr::CheckedFromProved { expr: inner, .. }
            | VirExpr::CheckedValue { expr: inner, .. } => walk_expr_stmts(inner, f),
            VirExpr::Binary { lhs, rhs, .. } => {
                walk_expr_stmts(lhs, f);
                walk_expr_stmts(rhs, f);
            }
            VirExpr::TupleLit(xs) | VirExpr::ListLit { items: xs, .. } => {
                for x in xs {
                    walk_expr_stmts(x, f);
                }
            }
            VirExpr::MapLit { entries, .. } => {
                for (k, v) in entries {
                    walk_expr_stmts(k, f);
                    walk_expr_stmts(v, f);
                }
            }
            VirExpr::StructLit { fields, .. } => {
                for (_, v) in fields {
                    walk_expr_stmts(v, f);
                }
            }
            VirExpr::EnumVariant { payload, .. } => {
                if let Some(p) = payload {
                    walk_expr_stmts(p, f);
                }
            }
            VirExpr::Call { args, .. } => {
                for a in args {
                    walk_expr_stmts(&a.expr, f);
                }
            }
            VirExpr::ContainerOp(op) => match op {
                VirContainerOp::BytesEmpty => {}
                VirContainerOp::ListConcat { lhs, rhs } | VirContainerOp::BytesEq { lhs, rhs } => {
                    walk_expr_stmts(lhs, f);
                    walk_expr_stmts(rhs, f);
                }
                VirContainerOp::BytesSlice { bytes, start, end } => {
                    walk_expr_stmts(bytes, f);
                    walk_expr_stmts(start, f);
                    walk_expr_stmts(end, f);
                }
                VirContainerOp::ListLen(a)
                | VirContainerOp::ListIsEmpty(a)
                | VirContainerOp::ListSumInt(a)
                | VirContainerOp::BytesLen(a)
                | VirContainerOp::BytesIsEmpty(a)
                | VirContainerOp::BytesToList(a)
                | VirContainerOp::BytesFromList(a)
                | VirContainerOp::MapLen(a)
                | VirContainerOp::MapIsEmpty(a)
                | VirContainerOp::MapKeys(a)
                | VirContainerOp::MapValues(a) => walk_expr_stmts(a, f),
                VirContainerOp::ListGet { list: a, index: b }
                | VirContainerOp::BytesGet { bytes: a, index: b }
                | VirContainerOp::ListContains { list: a, elem: b }
                | VirContainerOp::ListPush { list: a, elem: b }
                | VirContainerOp::MapContains { map: a, key: b }
                | VirContainerOp::MapGet { map: a, key: b }
                | VirContainerOp::MapRemove { map: a, key: b } => {
                    walk_expr_stmts(a, f);
                    walk_expr_stmts(b, f);
                }
                VirContainerOp::MapInsert { map, key, val } => {
                    walk_expr_stmts(map, f);
                    walk_expr_stmts(key, f);
                    walk_expr_stmts(val, f);
                }
                VirContainerOp::ListMap { list, body, .. }
                | VirContainerOp::ListFilter { list, body, .. } => {
                    walk_expr_stmts(list, f);
                    walk_expr_stmts(body, f);
                }
                VirContainerOp::ListFold {
                    list, init, body, ..
                } => {
                    walk_expr_stmts(list, f);
                    walk_expr_stmts(init, f);
                    walk_expr_stmts(body, f);
                }
                VirContainerOp::MapMapValues { map, body, .. } => {
                    walk_expr_stmts(map, f);
                    walk_expr_stmts(body, f);
                }
            },
            VirExpr::Unit
            | VirExpr::BoolLit(_)
            | VirExpr::IntLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::U32Lit(_)
            | VirExpr::U8Lit(_)
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::BytesLit(_)
            | VirExpr::Var(_)
            | VirExpr::OldBase(_)
            | VirExpr::OptionNone { .. } => {}
        }
    }

    fn walk_stmt(stmt: &VirStmt, f: &mut impl FnMut(&VirStmt)) {
        f(stmt);
        match stmt {
            VirStmt::Let { value, .. } | VirStmt::Assign { value, .. } => walk_expr_stmts(value, f),
            VirStmt::MapSet { key, val, .. } => {
                walk_expr_stmts(key, f);
                walk_expr_stmts(val, f);
            }
            VirStmt::MapRemove { key, .. } => walk_expr_stmts(key, f),
            VirStmt::ListPush { elem, .. } => walk_expr_stmts(elem, f),
            VirStmt::ForList { list, body, .. } => {
                walk_expr_stmts(list, f);
                for s in body {
                    walk_stmt(s, f);
                }
            }
            VirStmt::ForBytes { bytes, body, .. } => {
                walk_expr_stmts(bytes, f);
                for s in body {
                    walk_stmt(s, f);
                }
            }
            VirStmt::ForMap { map, body, .. } => {
                walk_expr_stmts(map, f);
                for s in body {
                    walk_stmt(s, f);
                }
            }
            VirStmt::Break | VirStmt::Continue => {}
            VirStmt::Expr(e) => walk_expr_stmts(e, f),
        }
    }

    fn expr_contains_container_op(expr: &VirExpr, pred: &impl Fn(&VirContainerOp) -> bool) -> bool {
        match expr {
            VirExpr::ContainerOp(op) => {
                if pred(op) {
                    return true;
                }
                match op {
                    VirContainerOp::BytesEmpty => false,
                    VirContainerOp::ListConcat { lhs, rhs }
                    | VirContainerOp::BytesEq { lhs, rhs } => {
                        expr_contains_container_op(lhs, pred)
                            || expr_contains_container_op(rhs, pred)
                    }
                    VirContainerOp::BytesSlice { bytes, start, end } => {
                        expr_contains_container_op(bytes, pred)
                            || expr_contains_container_op(start, pred)
                            || expr_contains_container_op(end, pred)
                    }
                    VirContainerOp::ListLen(a)
                    | VirContainerOp::ListIsEmpty(a)
                    | VirContainerOp::ListSumInt(a)
                    | VirContainerOp::BytesLen(a)
                    | VirContainerOp::BytesIsEmpty(a)
                    | VirContainerOp::BytesToList(a)
                    | VirContainerOp::BytesFromList(a)
                    | VirContainerOp::MapLen(a)
                    | VirContainerOp::MapIsEmpty(a)
                    | VirContainerOp::MapKeys(a)
                    | VirContainerOp::MapValues(a) => expr_contains_container_op(a, pred),
                    VirContainerOp::ListGet { list: a, index: b }
                    | VirContainerOp::BytesGet { bytes: a, index: b }
                    | VirContainerOp::ListContains { list: a, elem: b }
                    | VirContainerOp::ListPush { list: a, elem: b }
                    | VirContainerOp::MapContains { map: a, key: b }
                    | VirContainerOp::MapGet { map: a, key: b }
                    | VirContainerOp::MapRemove { map: a, key: b } => {
                        expr_contains_container_op(a, pred) || expr_contains_container_op(b, pred)
                    }
                    VirContainerOp::MapInsert { map, key, val } => {
                        expr_contains_container_op(map, pred)
                            || expr_contains_container_op(key, pred)
                            || expr_contains_container_op(val, pred)
                    }
                    VirContainerOp::ListMap { list, body, .. }
                    | VirContainerOp::ListFilter { list, body, .. } => {
                        expr_contains_container_op(list, pred)
                            || expr_contains_container_op(body, pred)
                    }
                    VirContainerOp::ListFold {
                        list, init, body, ..
                    } => {
                        expr_contains_container_op(list, pred)
                            || expr_contains_container_op(init, pred)
                            || expr_contains_container_op(body, pred)
                    }
                    VirContainerOp::MapMapValues { map, body, .. } => {
                        expr_contains_container_op(map, pred)
                            || expr_contains_container_op(body, pred)
                    }
                }
            }
            VirExpr::Block { stmts, tail } => {
                stmts.iter().any(|s| stmt_contains_container_op(s, pred))
                    || tail
                        .as_ref()
                        .is_some_and(|t| expr_contains_container_op(t, pred))
            }
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                expr_contains_container_op(cond, pred)
                    || expr_contains_container_op(then_branch, pred)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| expr_contains_container_op(eb, pred))
            }
            VirExpr::Match { scrutinee, arms } => {
                expr_contains_container_op(scrutinee, pred)
                    || arms.iter().any(|a| {
                        a.guard
                            .as_ref()
                            .is_some_and(|g| expr_contains_container_op(g, pred))
                            || expr_contains_container_op(&a.body, pred)
                    })
            }
            VirExpr::Unary { expr: inner, .. }
            | VirExpr::IntCast { expr: inner, .. }
            | VirExpr::TupleProj { tuple: inner, .. }
            | VirExpr::OptionSome(inner)
            | VirExpr::FieldAccess { base: inner, .. }
            | VirExpr::Return(inner)
            | VirExpr::CheckedCheck { expr: inner, .. }
            | VirExpr::CheckedFromProved { expr: inner, .. }
            | VirExpr::CheckedValue { expr: inner, .. } => expr_contains_container_op(inner, pred),
            VirExpr::Binary { lhs, rhs, .. } => {
                expr_contains_container_op(lhs, pred) || expr_contains_container_op(rhs, pred)
            }
            VirExpr::TupleLit(xs) | VirExpr::ListLit { items: xs, .. } => {
                xs.iter().any(|x| expr_contains_container_op(x, pred))
            }
            VirExpr::MapLit { entries, .. } => entries.iter().any(|(k, v)| {
                expr_contains_container_op(k, pred) || expr_contains_container_op(v, pred)
            }),
            VirExpr::StructLit { fields, .. } => fields
                .iter()
                .any(|(_, v)| expr_contains_container_op(v, pred)),
            VirExpr::EnumVariant { payload, .. } => payload
                .as_ref()
                .is_some_and(|p| expr_contains_container_op(p, pred)),
            VirExpr::Call { args, .. } => args
                .iter()
                .any(|a| expr_contains_container_op(&a.expr, pred)),
            VirExpr::Unit
            | VirExpr::BoolLit(_)
            | VirExpr::IntLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::U32Lit(_)
            | VirExpr::U8Lit(_)
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::BytesLit(_)
            | VirExpr::Var(_)
            | VirExpr::OldBase(_)
            | VirExpr::OptionNone { .. } => false,
        }
    }

    fn stmt_contains_container_op(stmt: &VirStmt, pred: &impl Fn(&VirContainerOp) -> bool) -> bool {
        match stmt {
            VirStmt::Let { value, .. } | VirStmt::Assign { value, .. } => {
                expr_contains_container_op(value, pred)
            }
            VirStmt::MapSet { key, val, .. } => {
                expr_contains_container_op(key, pred) || expr_contains_container_op(val, pred)
            }
            VirStmt::MapRemove { key, .. } => expr_contains_container_op(key, pred),
            VirStmt::ListPush { elem, .. } => expr_contains_container_op(elem, pred),
            VirStmt::ForList { list, body, .. } => {
                expr_contains_container_op(list, pred)
                    || body.iter().any(|s| stmt_contains_container_op(s, pred))
            }
            VirStmt::ForBytes { bytes, body, .. } => {
                expr_contains_container_op(bytes, pred)
                    || body.iter().any(|s| stmt_contains_container_op(s, pred))
            }
            VirStmt::ForMap { map, body, .. } => {
                expr_contains_container_op(map, pred)
                    || body.iter().any(|s| stmt_contains_container_op(s, pred))
            }
            VirStmt::Break | VirStmt::Continue => false,
            VirStmt::Expr(e) => expr_contains_container_op(e, pred),
        }
    }

    #[test]
    fn lower_abs_strict_strips_contract() {
        let src = read_repo_file("examples/abs/strict.vch");
        let vir = compile_and_lower_single("strict.vch", &src);

        assert!(vir.structs.is_empty());
        assert!(vir.enums.is_empty());
        let names: Vec<&str> = vir.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, vec!["abs_bad", "abs_ok"]);

        let abs_ok = vir.find_function("abs_ok").unwrap();
        assert_eq!(abs_ok.params.len(), 1);
        assert_eq!(abs_ok.params[0].name, "x");
        assert_eq!(abs_ok.params[0].ty, VirType::big_int());
        assert_eq!(abs_ok.params[0].mode, VirPassMode::ByRef);
        assert_eq!(abs_ok.ret_ty, VirType::big_int());
    }

    #[test]
    fn lower_spec_sum_sanitizes_dollar_ident_and_call_sites() {
        let spec_src = read_repo_file("examples/sum/spec_sum.vch");
        let vir = compile_and_lower_single("spec_sum.vch", &spec_src);

        assert_eq!(vir.functions.len(), 1);
        let sum_fn = &vir.functions[0];
        assert_eq!(sum_fn.name, "sum__body");
        assert!(!sum_fn.name.contains('$'));
        assert!(expr_contains_container_op(&sum_fn.body, &|op| matches!(
            op,
            VirContainerOp::ListFold { .. }
        )));

        // Calling a `spec` from another function must use the same sanitized callee name,
        // even when a user function already claims `sum__body`.
        let caller_src = format!(
            r#"{spec_src}
pub fn sum__body(x: Int) -> Int {{ x }}
pub fn double_sum(xs: List<Int>) -> Int {{
    sum(xs) + sum__body(1)
}}
"#
        );
        let vir2 = compile_and_lower_single("spec_caller.vch", &caller_src);
        let fn_names: Vec<&str> = vir2.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(fn_names, vec!["sum__body_1", "sum__body", "double_sum"]);
        assert!(fn_names.iter().all(|n| !n.contains('$')));

        let double_sum = vir2.find_function("double_sum").unwrap();
        let VirExpr::Block {
            tail: Some(tail), ..
        } = &double_sum.body
        else {
            panic!("expected block tail");
        };
        let VirExpr::Binary {
            op: VirBinOp::Add,
            lhs,
            rhs,
            ..
        } = tail.as_ref()
        else {
            panic!("expected addition");
        };
        match lhs.as_ref() {
            VirExpr::Call { callee, args } => {
                assert_eq!(callee, "sum__body_1");
                assert_eq!(args.len(), 1);
                assert_eq!(args[0].pass_mode, VirPassMode::ByRef);
                assert!(!args[0].is_inout);
            }
            other => panic!("expected Call to spec body, got {other:?}"),
        }
        match rhs.as_ref() {
            VirExpr::Call { callee, .. } => assert_eq!(callee, "sum__body"),
            other => panic!("expected Call to user sum__body, got {other:?}"),
        }
    }

    #[test]
    fn lower_settlement_v1_strips_specs_and_lowers_quantifier() {
        let v1 = read_repo_file("examples/settlement/v1.vch");
        let vir = compile_and_lower_single("v1.vch", &v1);

        // Structs & enums lowered cleanly
        assert_eq!(vir.structs.len(), 1);
        assert_eq!(vir.structs[0].name, "Transfer");
        assert!(vir.structs[0].is_pub);
        assert_eq!(
            vir.structs[0].fields,
            vec![
                ("from".to_string(), VirType::u64()),
                ("to".to_string(), VirType::u64()),
                ("amount".to_string(), VirType::big_int()),
            ]
        );

        assert_eq!(vir.enums.len(), 1);
        assert_eq!(vir.enums[0].name, "Outcome");
        assert!(vir.enums[0].is_pub);
        assert_eq!(
            vir.enums[0].variants,
            vec![
                (
                    "Commit".to_string(),
                    Some(VirType::Map(
                        Box::new(VirType::u64()),
                        Box::new(VirType::big_int()),
                    ))
                ),
                ("Reject".to_string(), None),
            ]
        );

        // Contract `settle` and all 4 laws stripped; only executable functions remain
        let fn_names: Vec<&str> = vir.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(
            fn_names,
            vec!["nonnegative", "settle_model", "in_order", "reorder_two"]
        );

        // `nonnegative`'s `forall (_, b) in l: b >= 0` lowers to `ForMap` + `Break`
        let nonneg = vir.find_function("nonnegative").unwrap();
        let mut saw_for_map = false;
        let mut saw_break = false;
        walk_expr_stmts(&nonneg.body, &mut |stmt| match stmt {
            VirStmt::ForMap {
                key_pat, val_pat, ..
            } => {
                assert_eq!(*key_pat, VirPattern::Wildcard);
                assert_eq!(*val_pat, VirPattern::Bind("b".to_string()));
                saw_for_map = true;
            }
            VirStmt::Break => saw_break = true,
            _ => {}
        });
        assert!(
            saw_for_map,
            "expected nonnegative to lower to VirStmt::ForMap"
        );
        assert!(
            saw_break,
            "expected nonnegative to emit early-exit VirStmt::Break"
        );

        // `in_order`'s `l.set(...)` lowers to in-place `VirStmt::MapSet`
        let in_order = vir.find_function("in_order").unwrap();
        let mut map_set_count = 0usize;
        walk_expr_stmts(&in_order.body, &mut |stmt| {
            if matches!(stmt, VirStmt::MapSet { target, .. } if target == "l") {
                map_set_count += 1;
            }
        });
        assert_eq!(map_set_count, 2);
        assert!(!expr_contains_container_op(&in_order.body, &|op| matches!(
            op,
            VirContainerOp::MapInsert { .. }
        )));
    }

    #[test]
    fn lower_settle_batch_with_inout_via_and_inplace_container_ops() {
        let v1 = read_repo_file("examples/settlement/v1.vch");
        let fast = r#"
pub enum Status { Committed, Rejected }

pub total fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected if ledger == old(ledger) => Reject,
    }
{
    let mut saved = Ledger {};
    for t in txs {
        if t.amount <= 0 || t.from == t.to {
            for (id, orig) in saved {
                ledger.set(id, orig);
            }
            return Status::Rejected;
        }
        match (ledger.get(t.from), ledger.get(t.to)) {
            (Some(from_bal), Some(to_bal)) => {
                if !saved.contains(t.from) {
                    saved.set(t.from, from_bal);
                }
                if !saved.contains(t.to) {
                    saved.set(t.to, to_bal);
                }
                ledger.set(t.from, from_bal - t.amount);
                ledger.set(t.to, to_bal + t.amount);
            }
            _ => {
                for (id, orig) in saved {
                    ledger.set(id, orig);
                }
                return Status::Rejected;
            }
        }
    }
    for (id, _) in saved {
        match ledger.get(id) {
            Some(final_bal) if final_bal < 0 => {
                for (rid, orig) in saved {
                    ledger.set(rid, orig);
                }
                return Status::Rejected;
            }
            _ => {}
        }
    }
    Status::Committed
}

pub pure fn container_mutations(
    inout m: Ledger,
    inout xs: List<Int>,
    k: u64,
    v: Int,
) -> (Ledger, List<Int>) {
    m.set(k, v);
    m.remove(k);
    xs.push(v);
    let m_pure = m.remove(k);
    let xs_pure = xs.push(v);
    let combined = xs ++ xs_pure;
    (m_pure, combined)
}
"#;

        let vir = compile_and_lower_multi(&[("v1.vch", &v1), ("fast.vch", fast)]);

        // `Status` enum lowered; `contract settle`, laws, and `via` clause stripped
        assert!(vir.find_enum("Status").is_some());
        assert!(vir.find_enum("Outcome").is_some());
        assert!(vir.find_struct("Transfer").is_some());

        // `settle_batch` params & in-place `MapSet`
        let sb = vir.find_function("settle_batch").unwrap();
        assert_eq!(sb.params.len(), 2);
        assert_eq!(sb.params[0].name, "ledger");
        assert_eq!(sb.params[0].mode, VirPassMode::InOutMut);
        assert_eq!(sb.params[1].name, "txs");
        assert_eq!(sb.params[1].mode, VirPassMode::ByRef);
        assert_eq!(sb.ret_ty, VirType::Enum("Status".to_string()));

        let mut ledger_map_sets = 0usize;
        let mut saved_map_sets = 0usize;
        let mut for_map_count = 0usize;
        let mut for_list_count = 0usize;
        walk_expr_stmts(&sb.body, &mut |stmt| match stmt {
            VirStmt::MapSet { target, .. } if target == "ledger" => ledger_map_sets += 1,
            VirStmt::MapSet { target, .. } if target == "saved" => saved_map_sets += 1,
            VirStmt::ForMap { .. } => for_map_count += 1,
            VirStmt::ForList { .. } => for_list_count += 1,
            _ => {}
        });
        // 3 rollback loops + 2 debit/credit updates = 5 `ledger.set` calls
        assert_eq!(ledger_map_sets, 5);
        // 2 backup inserts (`saved.set`)
        assert_eq!(saved_map_sets, 2);
        // 4 `for (...) in saved` loops, 1 `for t in txs` loop
        assert_eq!(for_map_count, 4);
        assert_eq!(for_list_count, 1);
        assert!(!expr_contains_container_op(&sb.body, &|op| matches!(
            op,
            VirContainerOp::MapInsert { .. }
        )));

        // `container_mutations`: `m.remove(k);` -> `VirStmt::MapRemove`,
        // `xs.push(v);` -> `VirStmt::ListPush`, and expression forms stay `VirContainerOp`
        let cm = vir.find_function("container_mutations").unwrap();
        assert_eq!(cm.params[0].mode, VirPassMode::InOutMut);
        assert_eq!(cm.params[1].mode, VirPassMode::InOutMut);
        assert_eq!(cm.params[2].mode, VirPassMode::ByVal); // u64
        assert_eq!(cm.params[3].mode, VirPassMode::ByRef); // BigInt

        let mut saw_stmt_map_set = false;
        let mut saw_stmt_map_remove = false;
        let mut saw_stmt_list_push = false;
        walk_expr_stmts(&cm.body, &mut |stmt| match stmt {
            VirStmt::MapSet { target, .. } if target == "m" => saw_stmt_map_set = true,
            VirStmt::MapRemove { target, .. } if target == "m" => saw_stmt_map_remove = true,
            VirStmt::ListPush { target, .. } if target == "xs" => saw_stmt_list_push = true,
            _ => {}
        });
        assert!(saw_stmt_map_set);
        assert!(saw_stmt_map_remove);
        assert!(saw_stmt_list_push);
        assert!(expr_contains_container_op(&cm.body, &|op| matches!(
            op,
            VirContainerOp::MapRemove { .. }
        )));
        assert!(expr_contains_container_op(&cm.body, &|op| matches!(
            op,
            VirContainerOp::ListPush { .. }
        )));
        assert!(expr_contains_container_op(&cm.body, &|op| matches!(
            op,
            VirContainerOp::ListConcat { .. }
        )));

        // Determinism check across repeated runs
        let vir_repeat = compile_and_lower_multi(&[("v1.vch", &v1), ("fast.vch", fast)]);
        assert_eq!(vir, vir_repeat);
        assert_eq!(vir.digest(), vir_repeat.digest());
        assert_eq!(vir.digest().len(), 64);

        // Also lower the real `examples/settlement/fast.vch` (`settle_batch` + `settle_batch_no_rollback`)
        let repo_fast = read_repo_file("examples/settlement/fast.vch");
        let vir_repo_fast = compile_and_lower_multi(&[("v1.vch", &v1), ("fast.vch", &repo_fast)]);
        assert!(vir_repo_fast.find_function("settle_batch").is_some());
        let no_rb = vir_repo_fast
            .find_function("settle_batch_no_rollback")
            .unwrap();
        assert_eq!(no_rb.params[0].mode, VirPassMode::InOutMut);
        let mut no_rb_ledger_sets = 0usize;
        walk_expr_stmts(&no_rb.body, &mut |stmt| {
            if matches!(stmt, VirStmt::MapSet { target, .. } if target == "ledger") {
                no_rb_ledger_sets += 1;
            }
        });
        assert_eq!(no_rb_ledger_sets, 2);
    }

    #[test]
    fn shadowing_map_bind_patterns_and_exists_quantifiers_lower_cleanly() {
        let src = r#"
pub type Ledger = Map<u64, Int>

pub fn shadow_test(x: Int) -> Int {
    let inner = {
        let x = x + 1;
        let x = x * 2;
        x
    };
    x + inner
}

pub fn map_patterns_and_quantifiers(m: Ledger, xs: List<Int>) -> (Int, bool, bool) {
    let mut acc = 0;
    for entry in m {
        acc = acc + entry.1;
    }
    for _ in m {
        acc = acc + 1;
    }
    let has_pos = exists x in xs: x > 0;
    let has_neg_entry = exists pair in m: pair.1 < 0;
    (acc, has_pos, has_neg_entry)
}
"#;
        let vir = compile_and_lower_single("shadow_and_quant.vch", src);

        // Verify shadowing-safe unique names in `shadow_test` and verify each reference resolves
        // to the right shadowed LocalId (`x` -> `x_1` -> `x_2`, outer tail still reads `x`).
        let st = vir.find_function("shadow_test").unwrap();
        let VirExpr::Block {
            stmts: outer_stmts,
            tail: Some(outer_tail),
        } = &st.body
        else {
            panic!("expected block body in shadow_test");
        };
        assert_eq!(outer_stmts.len(), 1);
        let VirStmt::Let {
            name: inner_name,
            value:
                VirExpr::Block {
                    stmts: inner_stmts,
                    tail: Some(inner_tail),
                },
            ..
        } = &outer_stmts[0]
        else {
            panic!("expected let inner = {{ ... }}");
        };
        assert_eq!(inner_name, "inner");
        assert_eq!(inner_stmts.len(), 2);
        // `let x_1 = x + 1;`
        assert!(matches!(
            &inner_stmts[0],
            VirStmt::Let {
                name,
                value: VirExpr::Binary {
                    op: VirBinOp::Add,
                    lhs,
                    ..
                },
                ..
            } if name == "x_1" && matches!(lhs.as_ref(), VirExpr::Var(v) if v == "x")
        ));
        // `let x_2 = x_1 * 2;`
        assert!(matches!(
            &inner_stmts[1],
            VirStmt::Let {
                name,
                value: VirExpr::Binary {
                    op: VirBinOp::Mul,
                    lhs,
                    ..
                },
                ..
            } if name == "x_2" && matches!(lhs.as_ref(), VirExpr::Var(v) if v == "x_1")
        ));
        // inner tail is `x_2`
        assert_eq!(inner_tail.as_ref(), &VirExpr::Var("x_2".to_string()));
        // outer tail is `x + inner`
        assert!(matches!(
            outer_tail.as_ref(),
            VirExpr::Binary {
                op: VirBinOp::Add,
                lhs,
                rhs,
                ..
            } if matches!(lhs.as_ref(), VirExpr::Var(v) if v == "x")
                && matches!(rhs.as_ref(), VirExpr::Var(v) if v == "inner")
        ));

        // Verify `for entry in m`, `for _ in m`, `exists` over List and Map
        let mp = vir.find_function("map_patterns_and_quantifiers").unwrap();
        let mut saw_bind_entry_map_loop = false;
        let mut saw_wild_map_loop = false;
        let mut saw_exists_list_loop = false;
        let mut break_count = 0usize;
        walk_expr_stmts(&mp.body, &mut |stmt| match stmt {
            VirStmt::ForMap {
                key_pat: VirPattern::Bind(k),
                val_pat: VirPattern::Bind(v),
                body,
                ..
            } if k.starts_with("__k") && v.starts_with("__v") => {
                if matches!(body.first(), Some(VirStmt::Let { name, .. }) if name == "entry") {
                    saw_bind_entry_map_loop = true;
                }
            }
            VirStmt::ForMap {
                key_pat: VirPattern::Wildcard,
                val_pat: VirPattern::Wildcard,
                ..
            } => {
                saw_wild_map_loop = true;
            }
            VirStmt::ForList { .. } => {
                saw_exists_list_loop = true;
            }
            VirStmt::Break => break_count += 1,
            _ => {}
        });
        assert!(saw_bind_entry_map_loop);
        assert!(saw_wild_map_loop);
        assert!(saw_exists_list_loop);
        assert_eq!(break_count, 2);
    }

    #[test]
    fn non_self_assign_container_op_is_not_turned_into_inplace_stmt() {
        let src = r#"
pub type Ledger = Map<u64, Int>
pub fn copy_update(a: Ledger, b: Ledger, k: u64, v: Int) -> Ledger {
    let mut dst = a;
    dst = b.insert(k, v);
    dst = b.remove(k);
    dst
}
"#;
        let vir = compile_and_lower_single("non_self.vch", src);
        let f = vir.find_function("copy_update").unwrap();
        let mut assign_count = 0usize;
        let mut inplace_count = 0usize;
        walk_expr_stmts(&f.body, &mut |stmt| match stmt {
            VirStmt::Assign { .. } => assign_count += 1,
            VirStmt::MapSet { .. } | VirStmt::MapRemove { .. } | VirStmt::ListPush { .. } => {
                inplace_count += 1;
            }
            _ => {}
        });
        assert_eq!(assign_count, 2);
        assert_eq!(inplace_count, 0);
    }

    #[test]
    fn contract_call_in_executable_function_returns_error() {
        let bad_sir = SirModule {
            structs: vec![],
            enums: vec![],
            contracts: vec![],
            functions: vec![SirFunction {
                id: FnId(0),
                name: "bad_exec".to_string(),
                version: None,
                vis: Visibility::Public,
                flavor: FnFlavor::Plain,
                role: FnRole::Standalone,
                params: vec![],
                ret_ty: ValType::Int,
                requires: vec![],
                body: TypedExpr {
                    kind: TypedExprKind::Call {
                        event_id: CallEventId(0),
                        target: CallTarget::Contract(ContractId(0)),
                        callee_name: "abstract_c".to_string(),
                        args: vec![TypedCallArg {
                            is_inout: false,
                            expr: TypedExpr {
                                kind: TypedExprKind::IntLit(0.into()),
                                ty: Some(ValType::Int),
                                diverges: false,
                                span: Span::new(FileId(0), 0, 0),
                            },
                            span: Span::new(FileId(0), 0, 0),
                        }],
                    },
                    ty: Some(ValType::Int),
                    diverges: false,
                    span: Span::new(FileId(0), 0, 0),
                },
                via: None,
                verify_policy: None,
                semantic_digest: String::new(),
                span: Span::new(FileId(0), 0, 0),
            }],
            laws: vec![],
            decisions: vec![],
            use_edges: vec![],
        };

        let err = lower_sir_to_vir(&bad_sir).expect_err("contract call must fail VIR lowering");
        assert_eq!(
            err,
            VirLowerError::ContractCallInExecutable {
                fn_name: "bad_exec".to_string(),
                contract_name: "abstract_c".to_string(),
            }
        );
    }

    #[test]
    fn inout_forwarding_and_unit_type_lowering() {
        let src = r#"
pub type Ledger = Map<u64, Int>

pub fn bump(inout l: Ledger, k: u64, delta: Int) -> () {
    match l.get(k) {
        Some(v) => {
            l.set(k, v + delta);
        }
        None => {
            l.set(k, delta);
        }
    };
    ()
}

pub fn run_bump(inout l: Ledger, flag: bool) -> () {
    if flag {
        bump(inout l, 1u64, 5);
    };
    ()
}
"#;
        let vir = compile_and_lower_single("inout_unit.vch", src);
        let bump = vir.find_function("bump").unwrap();
        assert_eq!(bump.ret_ty, VirType::Unit);
        assert_eq!(bump.params[0].mode, VirPassMode::InOutMut);
        assert_eq!(bump.params[1].mode, VirPassMode::ByVal);
        assert_eq!(bump.params[2].mode, VirPassMode::ByRef);

        let run_bump = vir.find_function("run_bump").unwrap();
        assert_eq!(run_bump.ret_ty, VirType::Unit);
        assert_eq!(run_bump.params[0].mode, VirPassMode::InOutMut);
        assert_eq!(run_bump.params[1].mode, VirPassMode::ByVal);

        let mut saw_call = false;
        walk_expr_stmts(&run_bump.body, &mut |stmt| {
            if let VirStmt::Expr(VirExpr::Call { callee, args }) = stmt
                && callee == "bump"
            {
                assert_eq!(args.len(), 3);
                assert!(args[0].is_inout);
                assert_eq!(args[0].pass_mode, VirPassMode::InOutMut);
                assert!(!args[1].is_inout);
                assert_eq!(args[1].pass_mode, VirPassMode::ByVal);
                assert!(!args[2].is_inout);
                assert_eq!(args[2].pass_mode, VirPassMode::ByRef);
                saw_call = true;
            }
        });
        assert!(saw_call, "expected call to bump inside run_bump");
    }

    #[test]
    fn decisions_and_laws_strip_with_identical_digest_and_all_expr_forms_lower() {
        let v1 = read_repo_file("examples/settlement/v1.vch");
        let d1 = read_repo_file("examples/settlement/decisions/DEC-001.vch");
        let d2 = read_repo_file("examples/settlement/decisions/DEC-002.vch");
        let d3 = read_repo_file("examples/settlement/decisions/DEC-003.vch");

        let vir_base = compile_and_lower_single("v1.vch", &v1);
        let vir_with_decisions = compile_and_lower_multi(&[
            ("v1.vch", &v1),
            ("DEC-001.vch", &d1),
            ("DEC-002.vch", &d2),
            ("DEC-003.vch", &d3),
        ]);
        assert_eq!(vir_base, vir_with_decisions);
        assert_eq!(vir_base.digest(), vir_with_decisions.digest());

        // Exercise remaining literals, projections, option/struct/enum/container ops
        let all_ops_src = r#"
pub type Ledger = Map<u64, Int>
pub struct Pair { key: u64, val: Int }

pub fn all_ops(m: Ledger, xs: List<Int>) -> (Option<Int>, List<u64>, Int, bool) {
    let p = Pair { key: 1u64, val: -42 / 2 % 3 };
    let empty_xs: List<Int> = [];
    let non_empty_map = Ledger { 1: 10, 2: 20 };
    let inserted = non_empty_map.insert(3u64, p.val);
    let keys = inserted.keys();
    let vals = inserted.values();
    let sum_vals = vals.sum() + inserted.len() + m.len();
    let ok = empty_xs.is_empty() && xs.contains(0) && (forall y in xs: y >= 0 || y < 0);
    let maybe: Option<Int> = if ok { xs.get(0) } else { None };
    (maybe, keys, sum_vals, ok)
}
"#;
        let vir_ops = compile_and_lower_single("all_ops.vch", all_ops_src);
        let f = vir_ops.find_function("all_ops").unwrap();
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::MapInsert { .. }
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::MapKeys(_)
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::MapValues(_)
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::MapLen(_)
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::ListSumInt(_)
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::ListIsEmpty(_)
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::ListContains { .. }
        )));
        assert!(expr_contains_container_op(&f.body, &|op| matches!(
            op,
            VirContainerOp::ListGet { .. }
        )));
    }

    #[test]
    fn lower_verify_settle_batch_guarded_t53_structure() {
        let v1 = read_repo_file("examples/settlement/v1.vch");
        let fast = read_repo_file("examples/settlement/fast.vch");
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

        let vir = compile_and_lower_multi(&[
            ("v1.vch", &v1),
            ("fast.vch", &fast),
            ("verified.vch", verified),
        ]);
        assert_eq!(vir.vir_version, crate::VIR_VERSION);

        // Unwrapped S1.1 functions stay bare with `InOutMut`.
        let bare_batch = vir.find_function("settle_batch").unwrap();
        assert!(bare_batch.is_pub);
        assert_eq!(bare_batch.params[0].mode, VirPassMode::InOutMut);
        let bare_no_rb = vir.find_function("settle_batch_no_rollback").unwrap();
        assert!(bare_no_rb.is_pub);
        assert_eq!(bare_no_rb.params[0].mode, VirPassMode::InOutMut);

        // `@verify` candidate is NOT in `vir.functions` under its public name;
        // instead `settle_batch_guarded__raw` + staged helper + staged fallback exist privately.
        assert!(vir.find_function("settle_batch_guarded").is_none());
        let raw_fn = vir.find_function("settle_batch_guarded__raw").unwrap();
        assert!(!raw_fn.is_pub);
        assert_eq!(raw_fn.params[0].mode, VirPassMode::DeltaMapMut);
        assert_eq!(raw_fn.params[1].mode, VirPassMode::ByRef);

        // Body of `settle_batch_guarded__raw` delegates to synthesized `settle_batch_no_rollback__staged`.
        let no_rb_staged = vir
            .find_function("settle_batch_no_rollback__staged")
            .unwrap();
        assert!(!no_rb_staged.is_pub);
        assert_eq!(no_rb_staged.params[0].mode, VirPassMode::DeltaMapMut);

        let fb_staged = vir.find_function("settle_batch__staged").unwrap();
        assert!(!fb_staged.is_pub);
        assert_eq!(fb_staged.params[0].mode, VirPassMode::DeltaMapMut);

        let mut saw_staged_call = false;
        walk_expr_stmts(&raw_fn.body, &mut |stmt| {
            if let VirStmt::Expr(VirExpr::Call { callee, args }) = stmt
                && callee == "settle_batch_no_rollback__staged"
            {
                assert_eq!(args[0].pass_mode, VirPassMode::DeltaMapMut);
                saw_staged_call = true;
            }
        });
        if let VirExpr::Block {
            tail: Some(tail), ..
        } = &raw_fn.body
            && let VirExpr::Call { callee, args } = tail.as_ref()
            && callee == "settle_batch_no_rollback__staged"
        {
            assert_eq!(args[0].pass_mode, VirPassMode::DeltaMapMut);
            saw_staged_call = true;
        }
        assert!(
            saw_staged_call,
            "expected settle_batch_guarded__raw to call settle_batch_no_rollback__staged"
        );

        // Inspect `VirWitnessWrapper`
        assert_eq!(vir.wrappers.len(), 1);
        let w = vir.find_wrapper("settle_batch_guarded").unwrap();
        assert!(w.is_pub);
        assert_eq!(w.params.len(), 2);
        assert_eq!(w.params[0].mode, VirPassMode::InOutMut);
        assert_eq!(w.params[1].mode, VirPassMode::ByRef);
        assert_eq!(w.raw_fn_name, "settle_batch_guarded__raw");
        assert_eq!(w.fallback_fn_name, "settle_batch");
        assert_eq!(
            w.fallback_staged_fn_name.as_deref(),
            Some("settle_batch__staged")
        );
        assert_eq!(w.witness_fn_name, "settle_witness_via_model");
        assert_eq!(
            w.witness_param_modes,
            vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef]
        );
        assert_eq!(w.staged_params.len(), 1);
        assert_eq!(w.staged_params[0].param_name, "ledger");
        assert_eq!(w.staged_params[0].isolation, VirIsolationMode::DeltaMap);

        let cand_via = w.candidate_via.as_ref().unwrap();
        assert_eq!(cand_via.ret_binder, "status");
        assert_eq!(cand_via.contract_param_order, vec![0, 1]);
        assert_eq!(cand_via.arms.len(), 2);
        // Committed arm exposes `ledger`; Rejected arm preserves `ledger` by frame with `Outcome::Reject`.
        assert!(cand_via.arms[0].frame_preserved_params.is_empty());
        assert_eq!(cand_via.arms[0].exposed_inout_params, vec!["ledger"]);
        assert_eq!(cand_via.arms[1].frame_preserved_params, vec!["ledger"]);
        assert!(cand_via.arms[1].exposed_inout_params.is_empty());
        assert_eq!(
            cand_via.arms[1].obs_expr,
            VirExpr::EnumVariant {
                enum_name: "Outcome".to_string(),
                variant_name: "Reject".to_string(),
                payload: None,
            }
        );
        assert!(w.fallback_via.is_some());
    }

    #[test]
    fn lower_verify_plan_buggy_overdraft_t56_pure() {
        let src = r#"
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

@verify(witness = executes_to, fallback = plan_canonical)
pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{
    [Transfer { from: 1u64, to: 3u64, amount: 80 }]
}
"#;
        let vir = compile_and_lower_single("plan.vch", src);
        assert!(vir.find_function("plan_canonical").is_some());
        assert!(vir.find_function("plan_buggy_overdraft").is_none());
        let raw = vir.find_function("plan_buggy_overdraft__raw").unwrap();
        assert!(!raw.is_pub);
        assert_eq!(raw.params[0].mode, VirPassMode::ByRef);
        assert_eq!(raw.params[1].mode, VirPassMode::ByRef);

        let w = vir.find_wrapper("plan_buggy_overdraft").unwrap();
        assert!(w.is_pub);
        assert_eq!(w.raw_fn_name, "plan_buggy_overdraft__raw");
        assert_eq!(w.fallback_fn_name, "plan_canonical");
        assert_eq!(w.fallback_staged_fn_name, None);
        assert_eq!(w.witness_fn_name, "executes_to");
        assert_eq!(
            w.witness_param_modes,
            vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef]
        );
        assert!(w.staged_params.is_empty());
        assert!(w.candidate_via.is_none());
        assert!(w.fallback_via.is_none());
    }

    #[test]
    fn lower_verify_cow_stage_old_guard_param_remap_and_fallback_dedup() {
        let src = r#"
pub enum Res { Ok, Err }
pub enum Out { Done(List<Int>), Fail }

pub contract append_c(xs: List<Int>, v: Int) -> Out

pub total fn check_append(xs: List<Int>, v: Int, out: Out) -> bool {
    match out {
        Done(ys) => ys.len() == xs.len() + 1,
        Fail => v < 0,
    }
}

pub total fn append_fb(inout items: List<Int>, elem: Int) -> Res
    implements append_c(old(items), elem) via |fb_st| {
        Res::Ok => Done(items),
        Res::Err if items == old(items) => Fail,
    }
{
    if elem < 0 {
        return Res::Err;
    }
    items.push(elem);
    Res::Ok
}

@verify(witness = check_append, fallback = append_fb)
pub total fn append_guarded_a(inout xs: List<Int>, v: Int) -> Res
    implements append_c(old(xs), v) via |cand_st| {
        Res::Ok => Done(xs),
        Res::Err if xs == old(xs) => Fail,
    }
{
    append_fb(inout xs, v)
}

@verify(witness = check_append, fallback = append_fb)
pub total fn append_guarded_b(inout xs: List<Int>, v: Int) -> Res
    implements append_c(old(xs), v) via |cand_st| {
        Res::Ok => Done(xs),
        Res::Err => Fail,
    }
{
    append_fb(inout xs, v)
}
"#;

        let vir = compile_and_lower_single("cow.vch", src);

        // `append_fb__staged` must be deduplicated across both wrappers!
        let staged_fb_count = vir
            .functions
            .iter()
            .filter(|f| f.name == "append_fb__staged")
            .count();
        assert_eq!(staged_fb_count, 1);

        let fb_staged = vir.find_function("append_fb__staged").unwrap();
        assert_eq!(fb_staged.params[0].mode, VirPassMode::CowStageMut);
        assert_eq!(fb_staged.params[1].mode, VirPassMode::ByRef);

        let wa = vir.find_wrapper("append_guarded_a").unwrap();
        assert_eq!(wa.staged_params.len(), 1);
        assert_eq!(wa.staged_params[0].param_name, "xs");
        assert_eq!(wa.staged_params[0].isolation, VirIsolationMode::CowStage);
        assert_eq!(
            wa.fallback_staged_fn_name.as_deref(),
            Some("append_fb__staged")
        );

        // Explicit `old(xs)` in candidate guard lowers to `VirExpr::OldBase("xs")`.
        let cand_via = wa.candidate_via.as_ref().unwrap();
        assert_eq!(cand_via.ret_binder, "cand_st");
        assert!(matches!(
            &cand_via.arms[1].guard,
            Some(VirExpr::Binary {
                op: VirBinOp::Eq,
                lhs,
                rhs,
                ..
            }) if lhs.as_ref() == &VirExpr::Var("xs".to_string())
                && rhs.as_ref() == &VirExpr::OldBase("xs".to_string())
        ));

        // Fallback `via` used parameter name `items` and binder `fb_st`;
        // lowering MUST remap `items` -> wrapper's `"xs"` and `old(items)` -> `OldBase("xs")`!
        let fb_via = wa.fallback_via.as_ref().unwrap();
        assert_eq!(fb_via.ret_binder, "fb_st");
        assert_eq!(fb_via.arms[0].exposed_inout_params, vec!["xs"]);
        assert_eq!(fb_via.arms[1].frame_preserved_params, vec!["xs"]);
        assert!(matches!(
            &fb_via.arms[1].guard,
            Some(VirExpr::Binary {
                op: VirBinOp::Eq,
                lhs,
                rhs,
                ..
            }) if lhs.as_ref() == &VirExpr::Var("xs".to_string())
                && rhs.as_ref() == &VirExpr::OldBase("xs".to_string())
        ));
    }

    #[test]
    fn lower_verify_staged_helper_chain_and_mixed_inout_fail_closed() {
        // 1. Transitive staged helper chain + calling helper with local non-staged map
        let ok_src = r#"
pub type Ledger = Map<u64, Int>
pub enum St { Ok, Fail }
pub enum Out { Done(Ledger), Nope }

pub contract c(m: Ledger) -> Out
pub total fn w(m: Ledger, o: Out) -> bool { true }

fn leaf_bump(inout m: Ledger, k: u64) -> () {
    m.set(k, 1);
    ()
}

fn mid_bump(inout m: Ledger) -> () {
    leaf_bump(inout m, 1u64);
    ()
}

pub total fn fb(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    St::Ok
}

@verify(witness = w, fallback = fb)
pub total fn cand(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    let mut local_m = Ledger {};
    leaf_bump(inout local_m, 9u64);
    mid_bump(inout m);
    St::Ok
}
"#;
        let vir = compile_and_lower_single("chain.vch", ok_src);
        assert!(vir.find_function("mid_bump__staged").is_some());
        assert!(vir.find_function("leaf_bump__staged").is_some());
        assert!(vir.find_function("leaf_bump").is_some());

        let cand_raw = vir.find_function("cand__raw").unwrap();
        let mut saw_bare_local_call = false;
        let mut saw_staged_mid_call = false;
        walk_expr_stmts(&cand_raw.body, &mut |stmt| {
            if let VirStmt::Expr(VirExpr::Call { callee, args }) = stmt {
                if callee == "leaf_bump" && args[0].pass_mode == VirPassMode::InOutMut {
                    saw_bare_local_call = true;
                }
                if callee == "mid_bump__staged" && args[0].pass_mode == VirPassMode::DeltaMapMut {
                    saw_staged_mid_call = true;
                }
            }
        });
        assert!(saw_bare_local_call);
        assert!(saw_staged_mid_call);

        // 2. Mixed staged + non-staged `inout` args in a single call MUST fail closed!
        let mixed_src = r#"
pub type Ledger = Map<u64, Int>
pub enum St { Ok, Fail }
pub enum Out { Done(Ledger), Nope }

pub contract c(m: Ledger) -> Out
pub total fn w(m: Ledger, o: Out) -> bool { true }

fn merge_two(inout a: Ledger, inout b: Ledger) -> () {
    a.set(1u64, 1);
    b.set(2u64, 2);
    ()
}

pub total fn fb(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    St::Ok
}

@verify(witness = w, fallback = fb)
pub total fn cand_mixed(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    let mut local_m = Ledger {};
    merge_two(inout m, inout local_m);
    St::Ok
}
"#;
        let (sm, sir_res) = compile_single("mixed.vch", mixed_src);
        let sir = sir_res.unwrap_or_else(|ds| {
            panic!(
                "expected SIR ok:\n{}",
                ds.iter()
                    .map(|d| sm.format_diagnostic(d))
                    .collect::<Vec<_>>()
                    .join("\n")
            )
        });
        let err = lower_sir_to_vir(&sir)
            .expect_err("mixed staged + non-staged inout call must fail closed");
        assert!(
            matches!(
                err,
                VirLowerError::UnsupportedStagedInOutCall { ref callee, .. }
                    if callee == "merge_two"
            ),
            "unexpected error: {err:?}"
        );

        // 3. Calling another `@verify` function with a staged `inout` arg MUST fail closed,
        //    whereas chaining `@verify(fallback = other_verified)` reuses `other_verified__raw`!
        let nested_verify_src = r#"
pub type Ledger = Map<u64, Int>
pub enum St { Ok, Fail }
pub enum Out { Done(Ledger), Nope }

pub contract c(m: Ledger) -> Out
pub total fn w(m: Ledger, o: Out) -> bool { true }

pub total fn base_fb(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    St::Ok
}

@verify(witness = w, fallback = base_fb)
pub total fn mid_verified(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    St::Ok
}

@verify(witness = w, fallback = mid_verified)
pub total fn top_chained_fallback(inout m: Ledger) -> St
    implements c(old(m)) via |s| {
        St::Ok => Done(m),
        St::Fail => Nope,
    }
{
    St::Ok
}
"#;
        let vir_chain = compile_and_lower_single("chained_fb.vch", nested_verify_src);
        let top_w = vir_chain.find_wrapper("top_chained_fallback").unwrap();
        assert_eq!(top_w.fallback_fn_name, "mid_verified");
        assert_eq!(
            top_w.fallback_staged_fn_name.as_deref(),
            Some("mid_verified__raw")
        );

        let bypass_attempt_src = format!(
            r#"{nested_verify_src}
@verify(witness = w, fallback = base_fb)
pub total fn calls_verified_staged(inout m: Ledger) -> St
    implements c(old(m)) via |s| {{
        St::Ok => Done(m),
        St::Fail => Nope,
    }}
{{
    mid_verified(inout m)
}}
"#
        );
        let (sm2, sir_res2) = compile_single("bypass.vch", &bypass_attempt_src);
        let sir2 = sir_res2.unwrap_or_else(|ds| {
            panic!(
                "expected SIR ok:\n{}",
                ds.iter()
                    .map(|d| sm2.format_diagnostic(d))
                    .collect::<Vec<_>>()
                    .join("\n")
            )
        });
        let err2 = lower_sir_to_vir(&sir2)
            .expect_err("calling another @verify fn with staged inout must fail closed");
        assert!(
            matches!(
                err2,
                VirLowerError::UnsupportedStagedInOutCall { ref callee, .. }
                    if callee == "mid_verified"
            ),
            "unexpected error: {err2:?}"
        );
    }

    #[test]
    fn lower_checked_types_exprs_spec_predicates_and_pass_modes() {
        let src = r#"
pub total fn is_sorted(xs: List<Int>) -> bool {
    let mut i = 0;
    for _ in xs {
        if i + 1 < xs.len() {
            match (xs.get(i), xs.get(i + 1)) {
                (Some(a), Some(b)) if a > b => return false,
                _ => {}
            }
        }
        i = i + 1;
    }
    true
}

pub total fn is_nonneg(x: Int) -> bool {
    x >= 0
}

pub spec is_nonzero_u64(x: u64) -> bool {
    x != 0u64
}

pub type SortedInts = Checked<List<Int>, is_sorted>
pub type NonNegInt = Checked<Int, is_nonneg>
pub type NonZeroU64 = Checked<u64, is_nonzero_u64>

pub struct CheckedHolder {
    pub count: NonZeroU64,
    pub val: NonNegInt,
}

pub total fn head_if_sorted(xs: List<Int>) -> Option<Int> {
    match SortedInts::check(xs) {
        Some(s) => s.value().get(0),
        None => None,
    }
}

pub total fn pair_sorted(a: Int, b: Int) -> SortedInts {
    if a <= b {
        SortedInts::from_proved([a, b])
    } else {
        Checked::<List<Int>, is_sorted>::from_proved([b, a])
    }
}

pub total fn scale_u64(x: NonZeroU64, n: NonNegInt) -> u64 {
    100u64 / x.value()
}
"#;

        let vir = compile_and_lower_single("checked_vir.vch", src);
        assert_eq!(vir.vir_version, "vir-s3-v0");

        // Reachability: all predicate functions (including `spec` body `is_nonzero_u64__body`)
        // must be lowered into `vir.functions`!
        assert!(vir.find_function("is_sorted").is_some());
        assert!(vir.find_function("is_nonneg").is_some());
        assert!(vir.find_function("is_nonzero_u64__body").is_some());

        // Struct fields lower `Checked<u64, spec_pred>` with sanitized `pred_fn`!
        let holder = vir.find_struct("CheckedHolder").unwrap();
        assert_eq!(
            holder.fields[0].1,
            VirType::Checked {
                inner: Box::new(VirType::u64()),
                pred_fn: "is_nonzero_u64__body".to_string(),
            }
        );
        assert!(holder.fields[0].1.is_copy_scalar());
        assert_eq!(
            holder.fields[1].1,
            VirType::Checked {
                inner: Box::new(VirType::big_int()),
                pred_fn: "is_nonneg".to_string(),
            }
        );
        assert!(!holder.fields[1].1.is_copy_scalar());

        // Pass modes: `Checked<u64, P>` is `ByVal`, while `Checked<Int, P>` is `ByRef`.
        let scale = vir.find_function("scale_u64").unwrap();
        assert_eq!(scale.params[0].mode, VirPassMode::ByVal);
        assert_eq!(scale.params[1].mode, VirPassMode::ByRef);

        // `head_if_sorted` uses `VirExpr::CheckedCheck` and `VirExpr::CheckedValue`.
        let head_fn = vir.find_function("head_if_sorted").unwrap();
        let head_dbg = format!("{:?}", head_fn.body);
        assert!(head_dbg.contains("CheckedCheck"));
        assert!(head_dbg.contains("CheckedValue"));

        // `pair_sorted` returns `VirType::Checked` and uses `VirExpr::CheckedFromProved`.
        let pair_fn = vir.find_function("pair_sorted").unwrap();
        assert_eq!(
            pair_fn.ret_ty,
            VirType::Checked {
                inner: Box::new(VirType::List(Box::new(VirType::big_int()))),
                pred_fn: "is_sorted".to_string(),
            }
        );
        assert!(!pair_fn.ret_ty.is_copy_scalar());
        let pair_dbg = format!("{:?}", pair_fn.body);
        assert!(pair_dbg.contains("CheckedFromProved"));

        // Unknown `pred_id` in `ValType::Checked` fails closed with `VirLowerError::UnknownFunction`.
        let bad_pred_sir = SirModule {
            structs: vec![],
            enums: vec![],
            contracts: vec![],
            functions: vec![SirFunction {
                id: FnId(0),
                name: "bad_checked".to_string(),
                version: None,
                vis: Visibility::Public,
                flavor: FnFlavor::Total,
                role: FnRole::Standalone,
                params: vec![],
                ret_ty: ValType::Checked {
                    inner: Box::new(ValType::Int),
                    pred_id: FnId(999),
                    pred_name: "missing_pred".to_string(),
                },
                requires: vec![],
                body: TypedExpr {
                    kind: TypedExprKind::CheckedFromProved {
                        inner_ty: ValType::Int,
                        pred_id: FnId(999),
                        pred_name: "missing_pred".to_string(),
                        expr: Box::new(TypedExpr {
                            kind: TypedExprKind::IntLit(0.into()),
                            ty: Some(ValType::Int),
                            diverges: false,
                            span: Span::new(FileId(0), 0, 0),
                        }),
                    },
                    ty: None,
                    diverges: false,
                    span: Span::new(FileId(0), 0, 0),
                },
                via: None,
                verify_policy: None,
                semantic_digest: String::new(),
                span: Span::new(FileId(0), 0, 0),
            }],
            laws: vec![],
            decisions: vec![],
            use_edges: vec![],
        };
        assert_eq!(
            lower_sir_to_vir(&bad_pred_sir).unwrap_err(),
            VirLowerError::UnknownFunction {
                fn_name: "bad_checked".to_string(),
                callee_id: FnId(999),
                callee_name: "missing_pred".to_string(),
            }
        );

        // Digest sensitivity when swapping `from_proved` vs `check` or changing predicate
        let src_alt = src.replace("x >= 0", "x >= 1");
        let vir_alt = compile_and_lower_single("checked_vir_alt.vch", &src_alt);
        assert_ne!(vir.digest(), vir_alt.digest());
    }
}

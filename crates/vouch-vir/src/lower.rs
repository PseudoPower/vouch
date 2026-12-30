//! Lowering from typed Semantic IR (`vouch-sir`) to Verified Execution IR (`vouch-vir`).
//!
//! Responsibilities:
//! - Strips all non-executable specification artifacts (`contract`s, `law`s, `decision`s,
//!   `requires` clauses, and `via` clauses).
//! - Lowers data declarations (`struct`, `enum`) and maps `ValType` to explicit `VirType`
//!   (choosing `BigInt` for `Int` and `CheckedU64` for `u64`).
//! - Assigns explicit parameter passing modes (`InOutMut`, `ByVal`, `ByRef`) and call-site
//!   argument passing modes.
//! - Eliminates local variable shadowing by assigning function-unique names per `LocalId`,
//!   and sanitizes synthetic function names (e.g. `sum$body` → `sum__body`) consistently at
//!   definitions and call sites.
//! - Recognizes in-place container self-updates (`m = MapInsert(m, k, v)`,
//!   `m = MapRemove(m, k)`, `xs = ListPush(xs, e)`) and lowers them directly to
//!   `VirStmt::{MapSet, MapRemove, ListPush}`.
//! - Lowers `for` loops over `List` and `Map`, and lowers bounded `forall`/`exists`
//!   quantifiers into deterministic early-exit loops.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vouch_front::ast::{BinOp, EnumId, QuantifierKind, StructId, UnaryOp, ValType, Visibility};
use vouch_front::sema::{
    CallTarget, FnId, LocalId, TypedContainerOp, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
};
use vouch_sir::{SirFunction, SirModule, SirParamMode};

use crate::ir::{
    VirBinOp, VirCallArg, VirContainerOp, VirEnumDecl, VirExpr, VirFn, VirMatchArm, VirModule,
    VirParam, VirPassMode, VirPattern, VirStmt, VirStructDecl, VirType, VirUnaryOp,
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
        }
    }
}

impl std::error::Error for VirLowerError {}

/// Lower a typed `SirModule` into an executable `VirModule`.
///
/// All bodiless `contract`s, `law`s, `decision`s, `requires` clauses, and `via` clauses
/// are stripped cleanly.
pub fn lower_sir_to_vir(module: &SirModule) -> Result<VirModule, VirLowerError> {
    let structs: Vec<VirStructDecl> = module
        .structs
        .iter()
        .map(|s| VirStructDecl {
            is_pub: s.vis == Visibility::Public,
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|(fname, fty)| (fname.clone(), lower_type(fty)))
                .collect(),
        })
        .collect();

    let enums: Vec<VirEnumDecl> = module
        .enums
        .iter()
        .map(|e| VirEnumDecl {
            is_pub: e.vis == Visibility::Public,
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|(vname, payload)| (vname.clone(), payload.as_ref().map(lower_type)))
                .collect(),
        })
        .collect();

    let fn_names = build_fn_name_table(&module.functions);
    let fn_param_modes = build_fn_param_mode_table(&module.functions);

    let mut functions = Vec::with_capacity(module.functions.len());
    for func in &module.functions {
        let vir_name = &fn_names[&func.id];
        let mut lowerer = FnLowerer {
            module,
            fn_names: &fn_names,
            fn_param_modes: &fn_param_modes,
            fn_name: vir_name,
            local_names: BTreeMap::new(),
            used_names: BTreeSet::new(),
            fresh_counter: 0,
        };
        functions.push(lowerer.lower_function(func, vir_name.clone())?);
    }

    Ok(VirModule::new(structs, enums, functions))
}

/// Map a SIR `ValType` to its explicit executable `VirType`.
fn lower_type(ty: &ValType) -> VirType {
    match ty {
        ValType::Bool => VirType::Bool,
        ValType::Int => VirType::big_int(),
        ValType::U64 => VirType::u64(),
        ValType::Tuple(ts) => {
            if ts.is_empty() {
                VirType::Unit
            } else {
                VirType::Tuple(ts.iter().map(lower_type).collect())
            }
        }
        ValType::Option(inner) => VirType::Option(Box::new(lower_type(inner))),
        ValType::List(inner) => VirType::List(Box::new(lower_type(inner))),
        ValType::Map(k, v) => VirType::Map(Box::new(lower_type(k)), Box::new(lower_type(v))),
        ValType::Struct(_, name) => VirType::Struct(name.clone()),
        ValType::Enum(_, name) => VirType::Enum(name.clone()),
    }
}

fn param_pass_mode(mode: SirParamMode, vir_ty: &VirType) -> VirPassMode {
    match mode {
        SirParamMode::InOut => VirPassMode::InOutMut,
        SirParamMode::In => vir_ty.default_read_pass_mode(),
    }
}

/// Sanitize function names so synthetic SIR names like `sum$body` become valid Rust
/// identifiers (`sum__body`) without colliding with any user-defined function name.
fn build_fn_name_table(functions: &[SirFunction]) -> BTreeMap<FnId, String> {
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
        let name = if used.insert(base.clone()) {
            base
        } else {
            let mut suffix = 1usize;
            loop {
                let candidate = format!("{base}_{suffix}");
                if used.insert(candidate.clone()) {
                    break candidate;
                }
                suffix += 1;
            }
        };
        table.insert(f.id, name);
    }

    table
}

fn build_fn_param_mode_table(functions: &[SirFunction]) -> BTreeMap<FnId, Vec<VirPassMode>> {
    let mut table = BTreeMap::new();
    for f in functions {
        let modes = f
            .params
            .iter()
            .map(|p| {
                let vir_ty = lower_type(&p.ty);
                param_pass_mode(p.mode, &vir_ty)
            })
            .collect();
        table.insert(f.id, modes);
    }
    table
}

struct FnLowerer<'a> {
    module: &'a SirModule,
    fn_names: &'a BTreeMap<FnId, String>,
    fn_param_modes: &'a BTreeMap<FnId, Vec<VirPassMode>>,
    fn_name: &'a str,
    local_names: BTreeMap<LocalId, String>,
    used_names: BTreeSet<String>,
    fresh_counter: usize,
}

impl<'a> FnLowerer<'a> {
    fn lower_function(
        &mut self,
        func: &SirFunction,
        vir_name: String,
    ) -> Result<VirFn, VirLowerError> {
        let mut params = Vec::with_capacity(func.params.len());
        for p in &func.params {
            let vir_ty = lower_type(&p.ty);
            let mode = param_pass_mode(p.mode, &vir_ty);
            let mutable = p.mode == SirParamMode::InOut;
            let name = self.bind_local(p.id, &p.name, mutable);
            params.push(VirParam {
                name,
                ty: vir_ty,
                mode,
            });
        }

        let ret_ty = lower_type(&func.ret_ty);
        let body = self.lower_expr(&func.body)?;

        Ok(VirFn {
            is_pub: func.vis == Visibility::Public,
            name: vir_name,
            params,
            ret_ty,
            body,
        })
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
                    ty: lower_type(ty),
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
                                ty: lower_type(ty),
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
            TypedPattern::U64Lit(u, _) => Ok(VirPattern::U64Lit(*u)),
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
            TypedExprKind::U64Lit(u) => Ok(VirExpr::U64Lit(*u)),
            TypedExprKind::BoolLit(b) => Ok(VirExpr::BoolLit(*b)),
            TypedExprKind::Local { id, name } => Ok(VirExpr::Var(self.resolve_local(*id, name)?)),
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
                elem_ty: lower_type(elem_ty),
            }),
            TypedExprKind::ListLit { elem_ty, items } => {
                let mut lowered = Vec::with_capacity(items.len());
                for item in items {
                    lowered.push(self.lower_expr(item)?);
                }
                Ok(VirExpr::ListLit {
                    elem_ty: lower_type(elem_ty),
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
                    key_ty: lower_type(key_ty),
                    val_ty: lower_type(val_ty),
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
                    Some(t) => lower_type(t),
                    None => match op {
                        UnaryOp::Not => VirType::Bool,
                        UnaryOp::Neg => expr.ty.as_ref().map(lower_type).ok_or_else(|| {
                            VirLowerError::MissingExprType {
                                fn_name: self.fn_name.to_string(),
                                context: "unary negation operand".to_string(),
                            }
                        })?,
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
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => lhs
                        .ty
                        .as_ref()
                        .or(rhs.ty.as_ref())
                        .or(expr.ty.as_ref())
                        .map(lower_type)
                        .ok_or_else(|| VirLowerError::MissingExprType {
                            fn_name: self.fn_name.to_string(),
                            context: format!("binary arithmetic operator `{op:?}`"),
                        })?,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => lhs
                        .ty
                        .as_ref()
                        .or(rhs.ty.as_ref())
                        .map(lower_type)
                        .ok_or_else(|| VirLowerError::MissingExprType {
                            fn_name: self.fn_name.to_string(),
                            context: format!("binary comparison operator `{op:?}`"),
                        })?,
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
                    let vir_callee = self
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
                            callee: vir_callee,
                            expected: param_modes.len(),
                            actual: args.len(),
                        });
                    }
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
        }
    }

    fn lower_container_op(
        &mut self,
        cop: &TypedContainerOp,
    ) -> Result<VirContainerOp, VirLowerError> {
        match cop {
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
                let param_ty = lower_type(&param.ty);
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
                let param_ty = lower_type(&param.ty);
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
                let acc_ty = lower_type(&acc_param.ty);
                let elem_name = self.bind_local(elem_param.id, &elem_param.name, false);
                let elem_ty = lower_type(&elem_param.ty);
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
                let key_ty = lower_type(&key_param.ty);
                let val_name = self.bind_local(val_param.id, &val_param.name, false);
                let val_ty = lower_type(&val_param.ty);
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
                        ty: lower_type(ty),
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
            | VirExpr::TupleProj { tuple: inner, .. }
            | VirExpr::OptionSome(inner)
            | VirExpr::FieldAccess { base: inner, .. }
            | VirExpr::Return(inner) => walk_expr_stmts(inner, f),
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
                VirContainerOp::ListConcat { lhs, rhs } => {
                    walk_expr_stmts(lhs, f);
                    walk_expr_stmts(rhs, f);
                }
                VirContainerOp::ListLen(a)
                | VirContainerOp::ListIsEmpty(a)
                | VirContainerOp::ListSumInt(a)
                | VirContainerOp::MapLen(a)
                | VirContainerOp::MapIsEmpty(a)
                | VirContainerOp::MapKeys(a)
                | VirContainerOp::MapValues(a) => walk_expr_stmts(a, f),
                VirContainerOp::ListGet { list: a, index: b }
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
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::Var(_)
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
                    VirContainerOp::ListConcat { lhs, rhs } => {
                        expr_contains_container_op(lhs, pred)
                            || expr_contains_container_op(rhs, pred)
                    }
                    VirContainerOp::ListLen(a)
                    | VirContainerOp::ListIsEmpty(a)
                    | VirContainerOp::ListSumInt(a)
                    | VirContainerOp::MapLen(a)
                    | VirContainerOp::MapIsEmpty(a)
                    | VirContainerOp::MapKeys(a)
                    | VirContainerOp::MapValues(a) => expr_contains_container_op(a, pred),
                    VirContainerOp::ListGet { list: a, index: b }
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
            | VirExpr::TupleProj { tuple: inner, .. }
            | VirExpr::OptionSome(inner)
            | VirExpr::FieldAccess { base: inner, .. }
            | VirExpr::Return(inner) => expr_contains_container_op(inner, pred),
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
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::Var(_)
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
                semantic_digest: String::new(),
                span: Span::new(FileId(0), 0, 0),
            }],
            laws: vec![],
            decisions: vec![],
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
}

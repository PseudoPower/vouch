use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vouch_front::ast::{
    BinOp, EnumId as FrontEnumId, FnFlavor, QuantifierKind, StructId as FrontStructId, UnaryOp,
    ValType,
};
use vouch_front::sema::{
    CallTarget, FnId, LocalId, TypedContainerOp, TypedExprKind, TypedMatchArm, TypedParam,
    TypedPattern, TypedStmt,
};
use vouch_front::span::{SourceMap, Span};
use vouch_kernel::{
    DefId, EnumId, SourceOrigin, StructId, VarId, VclBinOp, VclContainerOp, VclDef, VclEnumDecl,
    VclEnv, VclGoal, VclMatchArm, VclPattern, VclStructDecl, VclTerm, VclType, VclUnaryOp,
    VclValue,
};
use vouch_sir::{DecisionCase, SirExpr, SirFunction, SirModule};

/// Fault injection hooks used exclusively by T08 regression tests to verify that
/// SIR↔VCL dual-evaluation catches lowering bugs and blocks certificate issuance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LowerFault {
    #[default]
    None,
    /// Corrupt `for`-loop early `return` lowering so `Return(r)` turns into `Continue(state)`.
    DropLoopEarlyReturn,
    /// Corrupt `Map::map_values` key parameter binding so `id` freezes to constant `1u64`.
    FreezeMapValuesKeyToOne,
}

#[derive(Debug, Clone)]
pub enum LowerError {
    PlainFunctionNotAdmissible { fn_name: String, span: Span },
    AbstractContractInTerm { callee: String, span: Span },
    UnsupportedImperativeControlFlow { reason: String, span: Span },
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
                write!(f, "unsupported control flow in K0 lowerer: {reason}")
            }
        }
    }
}

impl LowerError {
    pub fn span(&self) -> Span {
        match self {
            LowerError::PlainFunctionNotAdmissible { span, .. }
            | LowerError::AbstractContractInTerm { span, .. }
            | LowerError::UnsupportedImperativeControlFlow { span, .. } => *span,
        }
    }
}

pub struct LoweredTarget {
    pub env: VclEnv,
    pub target_def: DefId,
}

pub fn lower_val_type(ty: &ValType) -> VclType {
    match ty {
        ValType::Bool => VclType::Bool,
        ValType::Int => VclType::Int,
        ValType::U64 => VclType::U64,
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
    }
}

pub fn lower_function_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
) -> Result<LoweredTarget, LowerError> {
    lower_function_env_with_fault(module, sm, target_fn_id, LowerFault::None)
}

pub fn lower_function_env_with_fault(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
    fault: LowerFault,
) -> Result<LoweredTarget, LowerError> {
    let mut reachable = BTreeSet::new();
    let mut queue = vec![target_fn_id];
    while let Some(fid) = queue.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            for r in &func.requires {
                collect_fn_callees(&r.expr, &mut queue);
            }
            collect_fn_callees(&func.body, &mut queue);
        }
    }

    let max_fn_id = module.functions.iter().map(|f| f.id.0).max().unwrap_or(0);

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

    let mut ctx = LowerBuilder {
        sm,
        fault,
        next_def_id: max_fn_id + 1000,
        next_var_id: 100_000,
        lifted_defs: Vec::new(),
    };

    let mut user_defs = Vec::with_capacity(reachable.len());
    for fid in reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    let mut all_defs = ctx.lifted_defs;
    all_defs.extend(user_defs);

    Ok(LoweredTarget {
        env: VclEnv {
            structs,
            enums,
            defs: all_defs,
        },
        target_def: DefId(target_fn_id.0),
    })
}

/// Construct a closed VCL `EvalEq` goal for a `DecisionCase` against `target_fn`
/// without ever injecting `decision.expect` into `lhs`.
pub fn lower_decision_goal(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
) -> Result<VclGoal, LowerError> {
    let max_def = env.defs.iter().map(|d| d.id.0).max().unwrap_or(1000);
    let mut ctx = LowerBuilder {
        sm,
        fault: LowerFault::None,
        next_def_id: max_def + 100,
        next_var_id: 500_000,
        lifted_defs: Vec::new(),
    };
    let empty_map = BTreeMap::new();
    let empty_muts = BTreeSet::new();
    let mut args = Vec::with_capacity(decision.inputs.len());
    for inp in &decision.inputs {
        args.push(ctx.lower_expr(inp, &empty_map, &empty_muts, None)?);
    }
    let lhs = VclTerm::Call {
        callee: DefId(target_fn.id.0),
        args,
        origin: span_to_origin(sm, decision.span),
    };
    let rhs = ctx.lower_expr(&decision.expect, &empty_map, &empty_muts, None)?;
    env.defs.extend(ctx.lifted_defs);

    let _ = module;
    Ok(VclGoal {
        goal_id: format!("{}::{}", target_fn.name, decision.name),
        target_def: DefId(target_fn.id.0),
        expected_target_version: target_fn.version.clone(),
        expected_target_digest: None,
        lhs,
        rhs,
    })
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

struct LowerBuilder<'a> {
    sm: &'a SourceMap,
    fault: LowerFault,
    next_def_id: u32,
    next_var_id: u32,
    lifted_defs: Vec<VclDef>,
}

impl<'a> LowerBuilder<'a> {
    fn alloc_def(&mut self) -> DefId {
        let id = DefId(self.next_def_id);
        self.next_def_id += 1;
        id
    }

    fn alloc_var(&mut self) -> VarId {
        let id = VarId(self.next_var_id);
        self.next_var_id += 1;
        id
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
        for p in &func.params {
            let vid = VarId(p.id.0);
            let vty = lower_val_type(&p.ty);
            var_map.insert(p.id, (vid, vty.clone()));
            params.push((vid, p.name.clone(), vty));
        }
        let mut_locals = BTreeSet::new();
        let fn_ret_ty = lower_val_type(&func.ret_ty);

        let requires = if func.requires.is_empty() {
            None
        } else {
            let mut iter = func.requires.iter();
            let first = iter.next().unwrap();
            let mut acc = self.lower_expr(&first.expr, &var_map, &mut_locals, None)?;
            for clause in iter {
                let rhs = self.lower_expr(&clause.expr, &var_map, &mut_locals, None)?;
                acc = VclTerm::and_short_circuit(acc, rhs, span_to_origin(self.sm, clause.span));
            }
            Some(acc)
        };

        let body = self.lower_expr(&func.body, &var_map, &mut_locals, Some(&fn_ret_ty))?;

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
    }

    fn lower_pattern(
        &mut self,
        pat: &TypedPattern,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
    ) -> VclPattern {
        match pat {
            TypedPattern::Wildcard(_) => VclPattern::Wildcard,
            TypedPattern::Bind { id, ty, .. } => {
                let vid = self.alloc_var();
                var_map.insert(*id, (vid, lower_val_type(ty)));
                VclPattern::Bind(vid)
            }
            TypedPattern::BoolLit(b, _) => VclPattern::Lit(VclValue::Bool(*b)),
            TypedPattern::IntLit(n, _) => VclPattern::Lit(VclValue::Int(n.clone())),
            TypedPattern::U64Lit(u, _) => VclPattern::Lit(VclValue::U64(*u)),
            TypedPattern::Tuple(ps, _) => {
                VclPattern::Tuple(ps.iter().map(|p| self.lower_pattern(p, var_map)).collect())
            }
            TypedPattern::OptionSome(p, _) => {
                VclPattern::OptionSome(Box::new(self.lower_pattern(p, var_map)))
            }
            TypedPattern::OptionNone(_) => VclPattern::OptionNone,
            TypedPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload,
                ..
            } => VclPattern::EnumVariant {
                enum_id: EnumId(enum_id.0),
                variant_idx: *variant_idx,
                payload: payload
                    .as_ref()
                    .map(|p| Box::new(self.lower_pattern(p, var_map))),
            },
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
        let mut bound = BTreeSet::new();
        for p in closure_params {
            bound.insert(p.id);
        }
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &bound, &mut free_locals);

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
            let cap_vid = self.alloc_var();
            inner_var_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        for (idx, p) in closure_params.iter().enumerate() {
            let pvid = self.alloc_var();
            let pty = lower_val_type(&p.ty);
            if self.fault == LowerFault::FreezeMapValuesKeyToOne
                && label == "map_values"
                && idx == 0
                && pty == VclType::U64
            {
                // Fault injection for T08: map `id` to a dummy constant `1u64` let-binding instead of `pvid`!
                let frozen_vid = self.alloc_var();
                inner_var_map.insert(p.id, (frozen_vid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            } else {
                inner_var_map.insert(p.id, (pvid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            }
        }

        let ret_ty = lower_val_type(body.ty.as_ref().expect("typed closure body has value type"));
        let mut lowered_body = self.lower_expr(body, &inner_var_map, &BTreeSet::new(), None)?;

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

        let def_id = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: def_id,
            name: format!("lifted${label}${}", def_id.0),
            version: None,
            params: vcl_params,
            ret_ty,
            requires: None,
            body: lowered_body,
            origin: span_to_origin(self.sm, origin_span),
        });

        Ok((def_id, env_args))
    }

    fn lower_expr(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        fn_ret_ty: Option<&VclType>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::IntLit(n) => Ok(VclTerm::Lit {
                value: VclValue::Int(n.clone()),
                origin,
            }),
            TypedExprKind::U64Lit(u) => Ok(VclTerm::Lit {
                value: VclValue::U64(*u),
                origin,
            }),
            TypedExprKind::BoolLit(b) => Ok(VclTerm::Lit {
                value: VclValue::Bool(*b),
                origin,
            }),
            TypedExprKind::Local { id, .. } => {
                let (vid, _) = var_map[id];
                Ok(VclTerm::Var { id: vid, origin })
            }
            TypedExprKind::TupleLit(items) => {
                if items.is_empty() {
                    return Ok(VclTerm::Lit {
                        value: VclValue::Unit,
                        origin,
                    });
                }
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    vitems.push(self.lower_expr(i, var_map, mut_locals, fn_ret_ty)?);
                }
                Ok(VclTerm::TupleLit {
                    items: vitems,
                    origin,
                })
            }
            TypedExprKind::TupleProj { tuple, index } => Ok(VclTerm::TupleProj {
                tuple: Box::new(self.lower_expr(tuple, var_map, mut_locals, fn_ret_ty)?),
                index: *index,
                origin,
            }),
            TypedExprKind::OptionSome { elem_ty, value } => Ok(VclTerm::SomeLit {
                elem_ty: lower_val_type(elem_ty),
                value: Box::new(self.lower_expr(value, var_map, mut_locals, fn_ret_ty)?),
                origin,
            }),
            TypedExprKind::OptionNone { elem_ty } => Ok(VclTerm::NoneLit {
                elem_ty: lower_val_type(elem_ty),
                origin,
            }),
            TypedExprKind::ListLit { elem_ty, items } => {
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    vitems.push(self.lower_expr(i, var_map, mut_locals, fn_ret_ty)?);
                }
                Ok(VclTerm::ListLit {
                    elem_ty: lower_val_type(elem_ty),
                    items: vitems,
                    origin,
                })
            }
            TypedExprKind::MapLit {
                key_ty,
                val_ty,
                entries,
            } => {
                let mut ventries = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    ventries.push((
                        self.lower_expr(k, var_map, mut_locals, fn_ret_ty)?,
                        self.lower_expr(v, var_map, mut_locals, fn_ret_ty)?,
                    ));
                }
                Ok(VclTerm::MapLit {
                    key_ty: lower_val_type(key_ty),
                    val_ty: lower_val_type(val_ty),
                    entries: ventries,
                    origin,
                })
            }
            TypedExprKind::StructLit { id, fields } => {
                let mut vfields = Vec::with_capacity(fields.len());
                for f in fields {
                    vfields.push(self.lower_expr(f, var_map, mut_locals, fn_ret_ty)?);
                }
                Ok(VclTerm::StructLit {
                    id: StructId(id.0),
                    fields: vfields,
                    origin,
                })
            }
            TypedExprKind::FieldProj {
                base, field_idx, ..
            } => Ok(VclTerm::FieldProj {
                base: Box::new(self.lower_expr(base, var_map, mut_locals, fn_ret_ty)?),
                field_idx: *field_idx,
                origin,
            }),
            TypedExprKind::EnumLit {
                id,
                variant_idx,
                payload,
            } => {
                let vpayload = match payload {
                    Some(p) => Some(Box::new(
                        self.lower_expr(p, var_map, mut_locals, fn_ret_ty)?,
                    )),
                    None => None,
                };
                Ok(VclTerm::EnumLit {
                    id: EnumId(id.0),
                    variant_idx: *variant_idx,
                    payload: vpayload,
                    origin,
                })
            }
            TypedExprKind::Unary { op, expr: inner } => {
                let vop = match op {
                    UnaryOp::Neg => VclUnaryOp::Neg,
                    UnaryOp::Not => VclUnaryOp::Not,
                };
                Ok(VclTerm::Unary {
                    op: vop,
                    expr: Box::new(self.lower_expr(inner, var_map, mut_locals, fn_ret_ty)?),
                    origin,
                })
            }
            TypedExprKind::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(lhs, var_map, mut_locals, fn_ret_ty)?;
                let r = self.lower_expr(rhs, var_map, mut_locals, fn_ret_ty)?;
                match op {
                    BinOp::And => Ok(VclTerm::and_short_circuit(l, r, origin)),
                    BinOp::Or => Ok(VclTerm::or_short_circuit(l, r, origin)),
                    BinOp::Concat => Ok(VclTerm::Container {
                        op: VclContainerOp::ListConcat {
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        },
                        origin,
                    }),
                    _ => {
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
                        Ok(VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            origin,
                        })
                    }
                }
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let Some(eb) = else_branch else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`if` without `else` in value position".to_string(),
                        span: expr.span,
                    });
                };
                Ok(VclTerm::If {
                    cond: Box::new(self.lower_expr(cond, var_map, mut_locals, fn_ret_ty)?),
                    then_branch: Box::new(self.lower_expr(
                        then_branch,
                        var_map,
                        mut_locals,
                        fn_ret_ty,
                    )?),
                    else_branch: Box::new(self.lower_expr(eb, var_map, mut_locals, fn_ret_ty)?),
                    origin,
                })
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let vscrut = self.lower_expr(scrutinee, var_map, mut_locals, fn_ret_ty)?;
                let mut varms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut arm_map = var_map.clone();
                    let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                    let vguard = match &arm.guard {
                        Some(g) => Some(self.lower_expr(g, &arm_map, mut_locals, fn_ret_ty)?),
                        None => None,
                    };
                    let vbody = self.lower_expr(&arm.body, &arm_map, mut_locals, fn_ret_ty)?;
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
            }
            TypedExprKind::Call {
                target,
                callee_name,
                args,
                ..
            } => match target {
                CallTarget::Function(fid) => {
                    let mut vargs = Vec::with_capacity(args.len());
                    for a in args {
                        vargs.push(self.lower_expr(a, var_map, mut_locals, fn_ret_ty)?);
                    }
                    Ok(VclTerm::Call {
                        callee: DefId(fid.0),
                        args: vargs,
                        origin,
                    })
                }
                CallTarget::Contract(_) => Err(LowerError::AbstractContractInTerm {
                    callee: callee_name.clone(),
                    span: expr.span,
                }),
            },
            TypedExprKind::ContainerOp(cop) => {
                self.lower_container_op(cop, expr.span, var_map, mut_locals, fn_ret_ty)
            }
            TypedExprKind::Quantifier {
                kind,
                pattern,
                elem_ty,
                coll,
                body,
            } => self.lower_quantifier(
                *kind, pattern, elem_ty, coll, body, expr.span, var_map, mut_locals, fn_ret_ty,
            ),
            TypedExprKind::Return { value } => {
                self.lower_expr(value, var_map, mut_locals, fn_ret_ty)
            }
            TypedExprKind::Block { stmts, tail } => self.lower_block(
                stmts,
                tail.as_deref(),
                expr.span,
                var_map,
                mut_locals,
                fn_ret_ty,
            ),
        }
    }

    fn lower_container_op(
        &mut self,
        cop: &TypedContainerOp,
        span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        fn_ret_ty: Option<&VclType>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, span);
        match cop {
            TypedContainerOp::ListLen(list) => Ok(VclTerm::Container {
                op: VclContainerOp::ListLen {
                    list: Box::new(self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::ListIsEmpty(list) => {
                let len_term = VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?),
                    },
                    origin: origin.clone(),
                };
                Ok(VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: Box::new(len_term),
                    rhs: Box::new(VclTerm::int_lit(0)),
                    origin,
                })
            }
            TypedContainerOp::ListGet { list, index } => Ok(VclTerm::Container {
                op: VclContainerOp::ListGet {
                    list: Box::new(self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?),
                    index: Box::new(self.lower_expr(index, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::ListContains { list, elem } => Ok(VclTerm::Container {
                op: VclContainerOp::ListContains {
                    list: Box::new(self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?),
                    elem: Box::new(self.lower_expr(elem, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::ListSumInt(list) => Ok(VclTerm::Container {
                op: VclContainerOp::ListSumInt {
                    list: Box::new(self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::ListMap { list, param, body } => {
                let vlist = self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?;
                let (map_def, env_args) =
                    self.lift_closure("map", std::slice::from_ref(param), body, var_map, span)?;
                Ok(VclTerm::ListMap {
                    list: Box::new(vlist),
                    map_def,
                    env_args,
                    origin,
                })
            }
            TypedContainerOp::ListFilter { list, param, body } => {
                let vlist = self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?;
                let (pred_def, env_args) =
                    self.lift_closure("filter", std::slice::from_ref(param), body, var_map, span)?;
                Ok(VclTerm::ListFilter {
                    list: Box::new(vlist),
                    pred_def,
                    env_args,
                    origin,
                })
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                let vlist = self.lower_expr(list, var_map, mut_locals, fn_ret_ty)?;
                let vinit = self.lower_expr(init, var_map, mut_locals, fn_ret_ty)?;
                let (step_def, env_args) = self.lift_closure(
                    "fold",
                    &[acc_param.clone(), elem_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok(VclTerm::ListFold {
                    coll: Box::new(vlist),
                    init: Box::new(vinit),
                    step_def,
                    env_args,
                    origin,
                })
            }
            TypedContainerOp::MapLen(map) => Ok(VclTerm::Container {
                op: VclContainerOp::MapLen {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapContains { map, key } => Ok(VclTerm::Container {
                op: VclContainerOp::MapContains {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                    key: Box::new(self.lower_expr(key, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapGet { map, key } => Ok(VclTerm::Container {
                op: VclContainerOp::MapGet {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                    key: Box::new(self.lower_expr(key, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapInsert { map, key, val } => Ok(VclTerm::Container {
                op: VclContainerOp::MapSet {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                    key: Box::new(self.lower_expr(key, var_map, mut_locals, fn_ret_ty)?),
                    val: Box::new(self.lower_expr(val, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapKeys(map) => Ok(VclTerm::Container {
                op: VclContainerOp::MapKeys {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapValues(map) => Ok(VclTerm::Container {
                op: VclContainerOp::MapValues {
                    map: Box::new(self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?),
                },
                origin,
            }),
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                let vmap = self.lower_expr(map, var_map, mut_locals, fn_ret_ty)?;
                let (map_def, env_args) = self.lift_closure(
                    "map_values",
                    &[key_param.clone(), val_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok(VclTerm::MapMapValues {
                    map: Box::new(vmap),
                    map_def,
                    env_args,
                    origin,
                })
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
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        fn_ret_ty: Option<&VclType>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, span);
        let vcoll = self.lower_expr(coll, var_map, mut_locals, fn_ret_ty)?;

        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &pat_bound, &mut free_locals);

        let mut env_args = Vec::with_capacity(free_locals.len());
        let mut vcl_params = Vec::with_capacity(free_locals.len() + 2);
        let mut inner_map = BTreeMap::new();

        for lid in free_locals {
            let (outer_vid, vty) = var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: origin.clone(),
            });
            let cap_vid = self.alloc_var();
            inner_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let acc_vid = self.alloc_var();
        let elem_vid = self.alloc_var();
        let vcl_elem_ty = lower_val_type(elem_ty);
        vcl_params.push((acc_vid, "acc".to_string(), VclType::Bool));
        vcl_params.push((elem_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut inner_map);
        let vpred = self.lower_expr(body, &inner_map, &BTreeSet::new(), None)?;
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

        let step_def = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: step_def,
            name: format!("lifted$quant${}", step_def.0),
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

    fn lower_block(
        &mut self,
        stmts: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        fn_ret_ty: Option<&VclType>,
    ) -> Result<VclTerm, LowerError> {
        let Some((first, rest)) = stmts.split_first() else {
            let Some(t) = tail else {
                return Err(LowerError::UnsupportedImperativeControlFlow {
                    reason: "block reaches end without value or return".to_string(),
                    span: block_span,
                });
            };
            return self.lower_expr(t, var_map, mut_locals, fn_ret_ty);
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
                if value.diverges {
                    return self.lower_expr(value, var_map, mut_locals, fn_ret_ty);
                }
                let val_term = self.lower_expr(value, var_map, mut_locals, fn_ret_ty)?;
                let vid = self.alloc_var();
                let vty = lower_val_type(ty);
                let mut inner_map = var_map.clone();
                inner_map.insert(*id, (vid, vty.clone()));
                let mut inner_muts = mut_locals.clone();
                if *mutable {
                    inner_muts.insert(*id);
                }
                let body_term =
                    self.lower_block(rest, tail, block_span, &inner_map, &inner_muts, fn_ret_ty)?;
                Ok(VclTerm::Let {
                    var: vid,
                    ty: vty,
                    val: Box::new(val_term),
                    body: Box::new(body_term),
                    origin: span_to_origin(self.sm, *span),
                })
            }
            TypedStmt::Assign {
                id, value, span, ..
            } => {
                if value.diverges {
                    return self.lower_expr(value, var_map, mut_locals, fn_ret_ty);
                }
                let (_, vty) = var_map[id].clone();
                let val_term = self.lower_expr(value, var_map, mut_locals, fn_ret_ty)?;
                let vid = self.alloc_var();
                let mut inner_map = var_map.clone();
                inner_map.insert(*id, (vid, vty.clone()));
                let body_term =
                    self.lower_block(rest, tail, block_span, &inner_map, mut_locals, fn_ret_ty)?;
                Ok(VclTerm::Let {
                    var: vid,
                    ty: vty,
                    val: Box::new(val_term),
                    body: Box::new(body_term),
                    origin: span_to_origin(self.sm, *span),
                })
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                span,
            } => {
                let Some(ret_ty) = fn_ret_ty else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`for` loop is only supported inside a function body".to_string(),
                        span: *span,
                    });
                };
                self.lower_for_stmt(
                    pattern, elem_ty, iter, body, *span, rest, tail, block_span, var_map,
                    mut_locals, ret_ty,
                )
            }
            TypedStmt::Expr { expr: e, span } => {
                if e.diverges {
                    return self.lower_expr(e, var_map, mut_locals, fn_ret_ty);
                }
                if let TypedExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } = &e.kind
                    && then_branch.diverges
                    && else_branch.is_none()
                {
                    let c_term = self.lower_expr(cond, var_map, mut_locals, fn_ret_ty)?;
                    let t_term = self.lower_expr(then_branch, var_map, mut_locals, fn_ret_ty)?;
                    let cont_term =
                        self.lower_block(rest, tail, block_span, var_map, mut_locals, fn_ret_ty)?;
                    return Ok(VclTerm::If {
                        cond: Box::new(c_term),
                        then_branch: Box::new(t_term),
                        else_branch: Box::new(cont_term),
                        origin: span_to_origin(self.sm, *span),
                    });
                }

                // Handle statement `if` or `match` that mutates outer `let mut` locals or early-returns!
                if matches!(
                    e.kind,
                    TypedExprKind::If { .. } | TypedExprKind::Match { .. }
                ) && let Some(ret_ty) = fn_ret_ty
                {
                    return self.lower_branching_stmt_via_step(
                        e, *span, rest, tail, block_span, var_map, mut_locals, ret_ty,
                    );
                }

                if let Some(ty) = &e.ty {
                    let e_term = self.lower_expr(e, var_map, mut_locals, fn_ret_ty)?;
                    let dummy = self.alloc_var();
                    let cont =
                        self.lower_block(rest, tail, block_span, var_map, mut_locals, fn_ret_ty)?;
                    Ok(VclTerm::Let {
                        var: dummy,
                        ty: lower_val_type(ty),
                        val: Box::new(e_term),
                        body: Box::new(cont),
                        origin: span_to_origin(self.sm, *span),
                    })
                } else {
                    Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "unsupported void statement in K0 lowerer".to_string(),
                        span: *span,
                    })
                }
            }
        }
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
        ret_ty: &VclType,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, loop_span);
        let viter = self.lower_expr(iter, var_map, mut_locals, Some(ret_ty))?;

        // Determine outer mutable variables assigned inside `loop_body`, sorted by `LocalId`.
        let mut assigned_set = BTreeSet::new();
        collect_assigned_locals_stmts(loop_body, mut_locals, &mut assigned_set);
        let state_vars: Vec<LocalId> = assigned_set.iter().copied().collect();
        let state_ty = make_state_type(&state_vars, var_map);
        let init_term = pack_state_term(&state_vars, var_map, origin.clone());

        // Determine read-only captured outer variables (excluding `pattern` bindings and `state_vars`).
        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_in_loop = BTreeSet::new();
        collect_free_in_stmts(loop_body, &pat_bound, &mut free_in_loop);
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
            let cap_vid = self.alloc_var();
            step_var_map.insert(lid, (cap_vid, vty.clone()));
            step_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let state_param_vid = self.alloc_var();
        let elem_param_vid = self.alloc_var();
        let vcl_elem_ty = lower_val_type(elem_ty);
        step_params.push((state_param_vid, "state".to_string(), state_ty.clone()));
        step_params.push((elem_param_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut step_var_map);
        let inner_muts: BTreeSet<LocalId> = state_vars.iter().copied().collect();

        // Unpack `state_param_vid` into `step_var_map` for `state_vars`, then lower `loop_body` in Step mode.
        let step_body_inner = self.with_unpacked_state(
            state_param_vid,
            &state_vars,
            var_map,
            &mut step_var_map,
            origin.clone(),
            |this, smap| {
                this.lower_stmts_in_step_mode(
                    loop_body,
                    smap,
                    &inner_muts,
                    &state_vars,
                    &state_ty,
                    ret_ty,
                    loop_span,
                )
            },
        )?;

        let step_body = VclTerm::Match {
            scrutinee: Box::new(VclTerm::var(elem_param_vid)),
            arms: vec![VclMatchArm {
                pattern: vpat,
                guard: None,
                body: step_body_inner,
            }],
            origin: origin.clone(),
        };

        let step_def_id = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: step_def_id,
            name: format!("lifted$for_step${}", step_def_id.0),
            version: None,
            params: step_params,
            ret_ty: VclType::Step {
                ret_ty: Box::new(ret_ty.clone()),
                state_ty: Box::new(state_ty.clone()),
            },
            requires: None,
            body: step_body,
            origin: origin.clone(),
        });

        let fold_call = VclTerm::FoldUntil {
            coll: Box::new(viter),
            init: Box::new(init_term),
            step_def: step_def_id,
            env_args,
            origin: origin.clone(),
        };

        let ret_var = self.alloc_var();
        let out_state_var = self.alloc_var();
        let mut cont_map = var_map.clone();
        let cont_term = self.with_unpacked_state(
            out_state_var,
            &state_vars,
            var_map,
            &mut cont_map,
            origin.clone(),
            |this, cmap| this.lower_block(rest, tail, block_span, cmap, mut_locals, Some(ret_ty)),
        )?;

        Ok(VclTerm::Match {
            scrutinee: Box::new(fold_call),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_var))),
                    guard: None,
                    body: VclTerm::var(ret_var),
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(out_state_var))),
                    guard: None,
                    body: cont_term,
                },
            ],
            origin,
        })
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
        ret_ty: &VclType,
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
            ret_ty,
            stmt_span,
        )?;

        let ret_var = self.alloc_var();
        let next_state_var = self.alloc_var();
        let mut cont_map = var_map.clone();
        let cont_term = self.with_unpacked_state(
            next_state_var,
            &state_vars,
            var_map,
            &mut cont_map,
            origin.clone(),
            |this, cmap| this.lower_block(rest, tail, block_span, cmap, mut_locals, Some(ret_ty)),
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
        ret_ty: &VclType,
        span: Span,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, span);
        let Some((first, rest)) = stmts.split_first() else {
            let packed = pack_state_term(state_vars, var_map, origin.clone());
            return Ok(VclTerm::StepContinue {
                ret_ty: ret_ty.clone(),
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
            } => {
                let val_term = self.lower_expr(value, var_map, mut_locals, Some(ret_ty))?;
                let vid = self.alloc_var();
                let vty = lower_val_type(ty);
                let mut inner_map = var_map.clone();
                inner_map.insert(*id, (vid, vty.clone()));
                let mut inner_muts = mut_locals.clone();
                if *mutable {
                    inner_muts.insert(*id);
                }
                let cont = self.lower_stmts_in_step_mode(
                    rest,
                    &inner_map,
                    &inner_muts,
                    state_vars,
                    state_ty,
                    ret_ty,
                    span,
                )?;
                Ok(VclTerm::Let {
                    var: vid,
                    ty: vty,
                    val: Box::new(val_term),
                    body: Box::new(cont),
                    origin: span_to_origin(self.sm, *sspan),
                })
            }
            TypedStmt::Assign {
                id,
                value,
                span: sspan,
                ..
            } => {
                let (_, vty) = var_map[id].clone();
                let val_term = self.lower_expr(value, var_map, mut_locals, Some(ret_ty))?;
                let vid = self.alloc_var();
                let mut inner_map = var_map.clone();
                inner_map.insert(*id, (vid, vty.clone()));
                let cont = self.lower_stmts_in_step_mode(
                    rest, &inner_map, mut_locals, state_vars, state_ty, ret_ty, span,
                )?;
                Ok(VclTerm::Let {
                    var: vid,
                    ty: vty,
                    val: Box::new(val_term),
                    body: Box::new(cont),
                    origin: span_to_origin(self.sm, *sspan),
                })
            }
            TypedStmt::For { span: fspan, .. } => {
                Err(LowerError::UnsupportedImperativeControlFlow {
                    reason: "nested `for` inside `for` should use combinators in S0/K0".to_string(),
                    span: *fspan,
                })
            }
            TypedStmt::Expr {
                expr: e,
                span: espan,
            } => {
                let step_one = self.lower_expr_in_step_mode(
                    e, var_map, mut_locals, state_vars, state_ty, ret_ty,
                )?;
                if rest.is_empty() {
                    return Ok(step_one);
                }
                let r_vid = self.alloc_var();
                let s_vid = self.alloc_var();
                let mut cont_map = var_map.clone();
                let e_origin = span_to_origin(self.sm, *espan);
                let cont = self.with_unpacked_state(
                    s_vid,
                    state_vars,
                    var_map,
                    &mut cont_map,
                    e_origin.clone(),
                    |this, cmap| {
                        this.lower_stmts_in_step_mode(
                            rest, cmap, mut_locals, state_vars, state_ty, ret_ty, span,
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
                                ret_ty: ret_ty.clone(),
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
        ret_ty: &VclType,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::Return { value } => {
                if self.fault == LowerFault::DropLoopEarlyReturn {
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    return Ok(VclTerm::StepContinue {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin,
                    });
                }
                let rv = self.lower_expr(value, var_map, mut_locals, Some(ret_ty))?;
                Ok(VclTerm::StepReturn {
                    ret_ty: ret_ty.clone(),
                    state_ty: state_ty.clone(),
                    value: Box::new(rv),
                    origin,
                })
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
                    &all_stmts, var_map, mut_locals, state_vars, state_ty, ret_ty, expr.span,
                )
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let vc = self.lower_expr(cond, var_map, mut_locals, Some(ret_ty))?;
                let vt = self.lower_expr_in_step_mode(
                    then_branch,
                    var_map,
                    mut_locals,
                    state_vars,
                    state_ty,
                    ret_ty,
                )?;
                let ve = if let Some(eb) = else_branch {
                    self.lower_expr_in_step_mode(
                        eb, var_map, mut_locals, state_vars, state_ty, ret_ty,
                    )?
                } else {
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    VclTerm::StepContinue {
                        ret_ty: ret_ty.clone(),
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
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let vs = self.lower_expr(scrutinee, var_map, mut_locals, Some(ret_ty))?;
                let mut varms = Vec::with_capacity(arms.len());
                for TypedMatchArm {
                    pattern,
                    guard,
                    body,
                    ..
                } in arms
                {
                    let mut arm_map = var_map.clone();
                    let vpat = self.lower_pattern(pattern, &mut arm_map);
                    let vguard = match guard {
                        Some(g) => Some(self.lower_expr(g, &arm_map, mut_locals, Some(ret_ty))?),
                        None => None,
                    };
                    let vbody = self.lower_expr_in_step_mode(
                        body, &arm_map, mut_locals, state_vars, state_ty, ret_ty,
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
            }
            _ => {
                // Pure expression in statement position inside loop: evaluate for domain check, keep state.
                if let Some(ty) = &expr.ty {
                    let v = self.lower_expr(expr, var_map, mut_locals, Some(ret_ty))?;
                    let dummy = self.alloc_var();
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    Ok(VclTerm::Let {
                        var: dummy,
                        ty: lower_val_type(ty),
                        val: Box::new(v),
                        body: Box::new(VclTerm::StepContinue {
                            ret_ty: ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            state: Box::new(packed),
                            origin: origin.clone(),
                        }),
                        origin,
                    })
                } else {
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    Ok(VclTerm::StepContinue {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin,
                    })
                }
            }
        }
    }

    fn with_unpacked_state<F>(
        &mut self,
        state_vid: VarId,
        state_vars: &[LocalId],
        type_source: &BTreeMap<LocalId, (VarId, VclType)>,
        target_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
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
                    let fvid = self.alloc_var();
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
        | TypedPattern::U64Lit(_, _)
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
        TypedExprKind::Block { stmts, tail } => {
            collect_assigned_locals_stmts(stmts, candidate_muts, out);
            if let Some(t) = tail {
                collect_assigned_locals_expr(t, candidate_muts, out);
            }
        }
        _ => {}
    }
}

fn collect_free_in_expr(
    expr: &SirExpr,
    bound: &BTreeSet<LocalId>,
    free_out: &mut BTreeSet<LocalId>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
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
                collect_free_in_expr(x, bound, free_out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_free_in_expr(k, bound, free_out);
                collect_free_in_expr(v, bound, free_out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => collect_free_in_expr(inner, bound, free_out),
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_free_in_expr(p, bound, free_out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_free_in_expr(lhs, bound, free_out);
            collect_free_in_expr(rhs, bound, free_out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_in_expr(cond, bound, free_out);
            collect_free_in_expr(then_branch, bound, free_out);
            if let Some(eb) = else_branch {
                collect_free_in_expr(eb, bound, free_out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_free_in_expr(scrutinee, bound, free_out);
            for a in arms {
                let mut arm_bound = bound.clone();
                collect_pattern_locals(&a.pattern, &mut arm_bound);
                if let Some(g) = &a.guard {
                    collect_free_in_expr(g, &arm_bound, free_out);
                }
                collect_free_in_expr(&a.body, &arm_bound, free_out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                collect_free_in_expr(a, bound, free_out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => collect_free_in_expr(a, bound, free_out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b } => {
                collect_free_in_expr(a, bound, free_out);
                collect_free_in_expr(b, bound, free_out);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                collect_free_in_expr(map, bound, free_out);
                collect_free_in_expr(key, bound, free_out);
                collect_free_in_expr(val, bound, free_out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_free_in_expr(list, bound, free_out);
                let mut inner = bound.clone();
                inner.insert(param.id);
                collect_free_in_expr(body, &inner, free_out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_free_in_expr(list, bound, free_out);
                collect_free_in_expr(init, bound, free_out);
                let mut inner = bound.clone();
                inner.insert(acc_param.id);
                inner.insert(elem_param.id);
                collect_free_in_expr(body, &inner, free_out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_free_in_expr(map, bound, free_out);
                let mut inner = bound.clone();
                inner.insert(key_param.id);
                inner.insert(val_param.id);
                collect_free_in_expr(body, &inner, free_out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            coll,
            body,
            ..
        } => {
            collect_free_in_expr(coll, bound, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_expr(body, &inner, free_out);
        }
        TypedExprKind::Block { stmts, tail } => {
            let mut local_bound = bound.clone();
            for s in stmts {
                collect_free_in_stmt(s, &mut local_bound, free_out);
            }
            if let Some(t) = tail {
                collect_free_in_expr(t, &local_bound, free_out);
            }
        }
    }
}

fn collect_free_in_stmts(
    stmts: &[TypedStmt],
    bound: &BTreeSet<LocalId>,
    free_out: &mut BTreeSet<LocalId>,
) {
    let mut local_bound = bound.clone();
    for s in stmts {
        collect_free_in_stmt(s, &mut local_bound, free_out);
    }
}

fn collect_free_in_stmt(
    stmt: &TypedStmt,
    bound: &mut BTreeSet<LocalId>,
    free_out: &mut BTreeSet<LocalId>,
) {
    match stmt {
        TypedStmt::Let { id, value, .. } => {
            collect_free_in_expr(value, bound, free_out);
            bound.insert(*id);
        }
        TypedStmt::Assign { id, value, .. } => {
            collect_free_in_expr(value, bound, free_out);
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
            collect_free_in_expr(iter, bound, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_stmts(body, &inner, free_out);
        }
        TypedStmt::Expr { expr: e, .. } => collect_free_in_expr(e, bound, free_out),
    }
}

fn collect_fn_callees(expr: &SirExpr, out: &mut Vec<FnId>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_fn_callees(x, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_fn_callees(k, out);
                collect_fn_callees(v, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => collect_fn_callees(inner, out),
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_fn_callees(p, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_fn_callees(lhs, out);
            collect_fn_callees(rhs, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_fn_callees(cond, out);
            collect_fn_callees(then_branch, out);
            if let Some(eb) = else_branch {
                collect_fn_callees(eb, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_fn_callees(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_fn_callees(g, out);
                }
                collect_fn_callees(&a.body, out);
            }
        }
        TypedExprKind::Call { target, args, .. } => {
            if let CallTarget::Function(fid) = target {
                out.push(*fid);
            }
            for a in args {
                collect_fn_callees(a, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => collect_fn_callees(a, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b } => {
                collect_fn_callees(a, out);
                collect_fn_callees(b, out);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                collect_fn_callees(map, out);
                collect_fn_callees(key, out);
                collect_fn_callees(val, out);
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                collect_fn_callees(list, out);
                collect_fn_callees(body, out);
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_fn_callees(list, out);
                collect_fn_callees(init, out);
                collect_fn_callees(body, out);
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                collect_fn_callees(map, out);
                collect_fn_callees(body, out);
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            collect_fn_callees(coll, out);
            collect_fn_callees(body, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_fn_callees_stmts(stmts, out);
            if let Some(t) = tail {
                collect_fn_callees(t, out);
            }
        }
    }
}

fn collect_fn_callees_stmts(stmts: &[TypedStmt], out: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                collect_fn_callees(value, out);
            }
            TypedStmt::For { iter, body, .. } => {
                collect_fn_callees(iter, out);
                collect_fn_callees_stmts(body, out);
            }
            TypedStmt::Expr { expr: e, .. } => collect_fn_callees(e, out),
        }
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

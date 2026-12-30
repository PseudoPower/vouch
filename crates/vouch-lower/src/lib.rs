use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vouch_front::ast::{BinOp, FnFlavor, UnaryOp, ValType};
use vouch_front::sema::{CallTarget, FnId, LocalId, TypedExprKind, TypedStmt};
use vouch_front::span::{SourceMap, Span};
use vouch_kernel::{
    DefId, SourceOrigin, VarId, VclBinOp, VclDef, VclEnv, VclGoal, VclTerm, VclType, VclUnaryOp,
    VclValue,
};
use vouch_sir::{DecisionCase, SirExpr, SirFunction, SirModule};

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
                write!(
                    f,
                    "unsupported control flow in K0.1 scalar lowerer: {reason}"
                )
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
    }
}

/// Lower a target `SirFunction` and all its transitive callees into an isolated `VclEnv`.
pub fn lower_function_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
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

    let mut defs = Vec::with_capacity(reachable.len());
    for fid in reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        defs.push(lower_single_fn(func, sm)?);
    }

    Ok(LoweredTarget {
        env: VclEnv { defs },
        target_def: DefId(target_fn_id.0),
    })
}

/// Construct a closed VCL `EvalEq` goal for a `DecisionCase` against `target_fn`
/// without ever reading or injecting `decision.expect` into `lhs`.
pub fn lower_decision_goal(
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
) -> Result<VclGoal, LowerError> {
    let mut next_var = 100_000u32;
    let empty_map = BTreeMap::new();
    let mut args = Vec::with_capacity(decision.inputs.len());
    for inp in &decision.inputs {
        args.push(lower_expr(inp, sm, &empty_map, &mut next_var)?);
    }
    let lhs = VclTerm::Call {
        callee: DefId(target_fn.id.0),
        args,
        origin: span_to_origin(sm, decision.span),
    };
    let rhs = lower_expr(&decision.expect, sm, &empty_map, &mut next_var)?;

    Ok(VclGoal {
        goal_id: format!("{}::{}", target_fn.name, decision.name),
        target_def: DefId(target_fn.id.0),
        expected_target_version: target_fn.version.clone(),
        expected_target_digest: None,
        lhs,
        rhs,
    })
}

/// Construct a closed VCL `EvalEq` goal for concrete input values and an expected value.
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

fn lower_single_fn(func: &SirFunction, sm: &SourceMap) -> Result<VclDef, LowerError> {
    if func.flavor == FnFlavor::Plain {
        return Err(LowerError::PlainFunctionNotAdmissible {
            fn_name: func.name.clone(),
            span: func.span,
        });
    }

    let mut var_map = BTreeMap::new();
    let mut max_var = 0u32;
    let mut params = Vec::with_capacity(func.params.len());
    for p in &func.params {
        let vid = VarId(p.id.0);
        max_var = max_var.max(p.id.0 + 1);
        var_map.insert(p.id, (vid, lower_val_type(&p.ty)));
        params.push((vid, p.name.clone(), lower_val_type(&p.ty)));
    }
    let mut next_var = max_var + 1000;

    let requires = if func.requires.is_empty() {
        None
    } else {
        let mut iter = func.requires.iter();
        let first = iter.next().unwrap();
        let mut acc = lower_expr(&first.expr, sm, &var_map, &mut next_var)?;
        for clause in iter {
            let rhs = lower_expr(&clause.expr, sm, &var_map, &mut next_var)?;
            acc = VclTerm::and_short_circuit(acc, rhs, span_to_origin(sm, clause.span));
        }
        Some(acc)
    };

    let body = lower_expr(&func.body, sm, &var_map, &mut next_var)?;

    Ok(VclDef {
        id: DefId(func.id.0),
        name: func.name.clone(),
        version: func.version.clone(),
        params,
        ret_ty: lower_val_type(&func.ret_ty),
        requires,
        body,
        origin: span_to_origin(sm, func.span),
    })
}

fn lower_expr(
    expr: &SirExpr,
    sm: &SourceMap,
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    next_var: &mut u32,
) -> Result<VclTerm, LowerError> {
    let origin = span_to_origin(sm, expr.span);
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
        TypedExprKind::Unary { op, expr: inner } => {
            let vop = match op {
                UnaryOp::Neg => VclUnaryOp::Neg,
                UnaryOp::Not => VclUnaryOp::Not,
            };
            Ok(VclTerm::Unary {
                op: vop,
                expr: Box::new(lower_expr(inner, sm, var_map, next_var)?),
                origin,
            })
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let l = lower_expr(lhs, sm, var_map, next_var)?;
            let r = lower_expr(rhs, sm, var_map, next_var)?;
            match op {
                BinOp::And => Ok(VclTerm::and_short_circuit(l, r, origin)),
                BinOp::Or => Ok(VclTerm::or_short_circuit(l, r, origin)),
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
                        BinOp::And | BinOp::Or => unreachable!(),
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
                cond: Box::new(lower_expr(cond, sm, var_map, next_var)?),
                then_branch: Box::new(lower_expr(then_branch, sm, var_map, next_var)?),
                else_branch: Box::new(lower_expr(eb, sm, var_map, next_var)?),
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
                    vargs.push(lower_expr(a, sm, var_map, next_var)?);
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
        TypedExprKind::Return { value } => lower_expr(value, sm, var_map, next_var),
        TypedExprKind::Block { stmts, tail } => {
            lower_block(stmts, tail.as_deref(), expr.span, sm, var_map, next_var)
        }
    }
}

fn lower_block(
    stmts: &[TypedStmt],
    tail: Option<&SirExpr>,
    block_span: Span,
    sm: &SourceMap,
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    next_var: &mut u32,
) -> Result<VclTerm, LowerError> {
    let Some((first, rest)) = stmts.split_first() else {
        let Some(t) = tail else {
            return Err(LowerError::UnsupportedImperativeControlFlow {
                reason: "block reaches end without value or return".to_string(),
                span: block_span,
            });
        };
        return lower_expr(t, sm, var_map, next_var);
    };

    match first {
        TypedStmt::Let {
            id,
            ty,
            value,
            span,
            ..
        } => {
            if value.diverges {
                return lower_expr(value, sm, var_map, next_var);
            }
            let val_term = lower_expr(value, sm, var_map, next_var)?;
            let vid = alloc_var(next_var);
            let vty = lower_val_type(ty);
            let mut inner_map = var_map.clone();
            inner_map.insert(*id, (vid, vty.clone()));
            let body_term = lower_block(rest, tail, block_span, sm, &inner_map, next_var)?;
            Ok(VclTerm::Let {
                var: vid,
                ty: vty,
                val: Box::new(val_term),
                body: Box::new(body_term),
                origin: span_to_origin(sm, *span),
            })
        }
        TypedStmt::Assign {
            id, value, span, ..
        } => {
            if value.diverges {
                return lower_expr(value, sm, var_map, next_var);
            }
            let (_, vty) = var_map[id].clone();
            let val_term = lower_expr(value, sm, var_map, next_var)?;
            let vid = alloc_var(next_var);
            let mut inner_map = var_map.clone();
            inner_map.insert(*id, (vid, vty.clone()));
            let body_term = lower_block(rest, tail, block_span, sm, &inner_map, next_var)?;
            Ok(VclTerm::Let {
                var: vid,
                ty: vty,
                val: Box::new(val_term),
                body: Box::new(body_term),
                origin: span_to_origin(sm, *span),
            })
        }
        TypedStmt::Expr { expr: e, span } => {
            if e.diverges {
                return lower_expr(e, sm, var_map, next_var);
            }
            // Handle early-return guard statement `if cond { return ret_e; }; rest`
            if let TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } = &e.kind
                && then_branch.diverges
                && else_branch.is_none()
            {
                let c_term = lower_expr(cond, sm, var_map, next_var)?;
                let t_term = lower_expr(then_branch, sm, var_map, next_var)?;
                let cont_term = lower_block(rest, tail, block_span, sm, var_map, next_var)?;
                return Ok(VclTerm::If {
                    cond: Box::new(c_term),
                    then_branch: Box::new(t_term),
                    else_branch: Box::new(cont_term),
                    origin: span_to_origin(sm, *span),
                });
            }
            // Pure value expression statement whose result is unused: evaluate for domain safety via dummy Let, then continue.
            if let Some(ty) = &e.ty {
                let e_term = lower_expr(e, sm, var_map, next_var)?;
                let dummy = alloc_var(next_var);
                let cont = lower_block(rest, tail, block_span, sm, var_map, next_var)?;
                Ok(VclTerm::Let {
                    var: dummy,
                    ty: lower_val_type(ty),
                    val: Box::new(e_term),
                    body: Box::new(cont),
                    origin: span_to_origin(sm, *span),
                })
            } else {
                Err(LowerError::UnsupportedImperativeControlFlow {
                    reason: "branching mutation inside `if` statement requires K0.2 state tuple lowering".to_string(),
                    span: *span,
                })
            }
        }
    }
}

fn alloc_var(next_var: &mut u32) -> VarId {
    let id = VarId(*next_var);
    *next_var += 1;
    id
}

fn collect_fn_callees(expr: &SirExpr, out: &mut Vec<FnId>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. } => {}
        TypedExprKind::Unary { expr: inner, .. } | TypedExprKind::Return { value: inner } => {
            collect_fn_callees(inner, out)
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
        TypedExprKind::Call { target, args, .. } => {
            if let CallTarget::Function(fid) = target {
                out.push(*fid);
            }
            for a in args {
                collect_fn_callees(a, out);
            }
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                match s {
                    TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                        collect_fn_callees(value, out)
                    }
                    TypedStmt::Expr { expr: e, .. } => collect_fn_callees(e, out),
                }
            }
            if let Some(t) = tail {
                collect_fn_callees(t, out);
            }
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

use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::admit::{TypeRegistry, collect_callees, typecheck_term};
use crate::types::*;

/// Evaluate a closed VCL term under an admitted environment and step budget.
pub fn eval_closed(
    env: &AdmittedEnv,
    term: &VclTerm,
    max_steps: u64,
) -> Result<(VclValue, u64), KernelError> {
    let reg = TypeRegistry {
        structs: env.structs.iter().map(|(&k, v)| (k, v)).collect(),
        enums: env.enums.iter().map(|(&k, v)| (k, v)).collect(),
        defs: env.defs.iter().map(|(&k, v)| (k, &v.def)).collect(),
    };
    let _ = typecheck_term(term, &BTreeMap::new(), &reg, "closed term")?;
    let mut fuel = max_steps;
    let val = eval_term(env, term, &BTreeMap::new(), &mut fuel, max_steps)?;
    Ok((val, max_steps - fuel))
}

/// Check a closed `EvalEq(lhs, rhs)` goal and emit a kernel certificate if verified.
pub fn check_eval_eq(
    env: &AdmittedEnv,
    goal: &VclGoal,
    max_steps: u64,
) -> Result<VclCertificate, KernelError> {
    let adef = env
        .get(goal.target_def)
        .ok_or(KernelError::UnknownDefinition {
            id: goal.target_def,
        })?;

    if let Some(expected_ver) = &goal.expected_target_version
        && adef.def.version.as_ref() != Some(expected_ver)
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' version {:?} does not match requested version '{}'",
                adef.def.name, adef.def.version, expected_ver
            ),
        });
    }

    if let Some(expected_digest) = &goal.expected_target_digest
        && &adef.digest != expected_digest
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' digest '{}' does not match expected '{}'",
                adef.def.name, adef.digest, expected_digest
            ),
        });
    }

    match &goal.lhs {
        VclTerm::Call { callee, .. } if *callee == goal.target_def => {}
        _ => {
            return Err(KernelError::GoalBindingMismatch {
                reason: format!(
                    "goal '{}' lhs must be a direct call to target '{}'",
                    goal.goal_id, adef.def.name
                ),
            });
        }
    }

    let mut rhs_callees = Vec::new();
    collect_callees(&goal.rhs, &mut rhs_callees);
    if rhs_callees.contains(&goal.target_def) {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "goal '{}' rhs cannot reference target '{}' under test",
                goal.goal_id, adef.def.name
            ),
        });
    }

    let reg = TypeRegistry {
        structs: env.structs.iter().map(|(&k, v)| (k, v)).collect(),
        enums: env.enums.iter().map(|(&k, v)| (k, v)).collect(),
        defs: env.defs.iter().map(|(&k, v)| (k, &v.def)).collect(),
    };
    let empty_scope = BTreeMap::new();
    let lhs_ty = typecheck_term(&goal.lhs, &empty_scope, &reg, "goal lhs")?;
    let rhs_ty = typecheck_term(&goal.rhs, &empty_scope, &reg, "goal rhs")?;
    if lhs_ty != rhs_ty {
        return Err(KernelError::TypeMismatch {
            context: format!("EvalEq goal '{}'", goal.goal_id),
            expected: lhs_ty.to_string(),
            actual: rhs_ty.to_string(),
            origin: goal.rhs.origin().cloned(),
        });
    }

    let (lhs_val, lhs_steps) = eval_closed(env, &goal.lhs, max_steps)?;
    let (rhs_val, rhs_steps) = eval_closed(env, &goal.rhs, max_steps)?;

    if lhs_val != rhs_val {
        return Err(KernelError::EvalNotEqual {
            goal_id: goal.goal_id.clone(),
            lhs_value: Box::new(lhs_val),
            rhs_value: Box::new(rhs_val),
        });
    }

    Ok(VclCertificate {
        vcl_version: VCL_VERSION.to_string(),
        goal_id: goal.goal_id.clone(),
        target_def: goal.target_def,
        target_name: adef.def.name.clone(),
        target_version: adef.def.version.clone(),
        target_digest: adef.digest.clone(),
        env_digest: env.env_digest.clone(),
        canonical_value: lhs_val,
        lhs_steps,
        rhs_steps,
    })
}

fn eval_term(
    env: &AdmittedEnv,
    term: &VclTerm,
    locals: &BTreeMap<VarId, VclValue>,
    fuel: &mut u64,
    limit: u64,
) -> Result<VclValue, KernelError> {
    if *fuel == 0 {
        return Err(KernelError::BudgetExhausted { limit });
    }
    *fuel -= 1;

    match term {
        VclTerm::Lit { value, .. } => Ok(value.clone()),
        VclTerm::Var { id, .. } => {
            locals
                .get(id)
                .cloned()
                .ok_or_else(|| KernelError::UnboundVariable {
                    context: "evaluation".to_string(),
                    var: *id,
                })
        }
        VclTerm::Let { var, val, body, .. } => {
            let v = eval_term(env, val, locals, fuel, limit)?;
            let mut inner = locals.clone();
            inner.insert(*var, v);
            eval_term(env, body, &inner, fuel, limit)
        }
        VclTerm::Unary { op, expr, origin } => {
            let v = eval_term(env, expr, locals, fuel, limit)?;
            match (op, v) {
                (VclUnaryOp::Neg, VclValue::Int(n)) => Ok(VclValue::Int(-n)),
                (VclUnaryOp::Not, VclValue::Bool(b)) => Ok(VclValue::Bool(!b)),
                (_, other) => Err(KernelError::TypeMismatch {
                    context: "unary evaluation".to_string(),
                    expected: "matching operand".to_string(),
                    actual: other.ty().to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            let lv = eval_term(env, lhs, locals, fuel, limit)?;
            let rv = eval_term(env, rhs, locals, fuel, limit)?;
            match (op, lv, rv) {
                (VclBinOp::Add, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a + b)),
                (VclBinOp::Sub, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a - b)),
                (VclBinOp::Mul, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a * b)),
                (VclBinOp::Div, VclValue::Int(a), VclValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(KernelError::StuckDomainError {
                            op: "div",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    Ok(VclValue::Int(a / b))
                }
                (VclBinOp::Mod, VclValue::Int(a), VclValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(KernelError::StuckDomainError {
                            op: "mod",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    Ok(VclValue::Int(a % b))
                }
                (VclBinOp::Add, VclValue::U64(a), VclValue::U64(b)) => a
                    .checked_add(b)
                    .map(VclValue::U64)
                    .ok_or_else(|| KernelError::StuckDomainError {
                        op: "u64_add",
                        origin: origin.clone(),
                    }),
                (VclBinOp::Sub, VclValue::U64(a), VclValue::U64(b)) => a
                    .checked_sub(b)
                    .map(VclValue::U64)
                    .ok_or_else(|| KernelError::StuckDomainError {
                        op: "u64_sub",
                        origin: origin.clone(),
                    }),
                (VclBinOp::Mul, VclValue::U64(a), VclValue::U64(b)) => a
                    .checked_mul(b)
                    .map(VclValue::U64)
                    .ok_or_else(|| KernelError::StuckDomainError {
                        op: "u64_mul",
                        origin: origin.clone(),
                    }),
                (VclBinOp::Div, VclValue::U64(a), VclValue::U64(b)) => a
                    .checked_div(b)
                    .map(VclValue::U64)
                    .ok_or_else(|| KernelError::StuckDomainError {
                        op: "u64_div",
                        origin: rhs.origin().cloned().or_else(|| origin.clone()),
                    }),
                (VclBinOp::Mod, VclValue::U64(a), VclValue::U64(b)) => a
                    .checked_rem(b)
                    .map(VclValue::U64)
                    .ok_or_else(|| KernelError::StuckDomainError {
                        op: "u64_rem",
                        origin: rhs.origin().cloned().or_else(|| origin.clone()),
                    }),
                (VclBinOp::Eq, a, b) => Ok(VclValue::Bool(a == b)),
                (VclBinOp::Ne, a, b) => Ok(VclValue::Bool(a != b)),
                (VclBinOp::Lt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a < b)),
                (VclBinOp::Le, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a <= b)),
                (VclBinOp::Gt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a > b)),
                (VclBinOp::Ge, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a >= b)),
                (VclBinOp::Lt, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a < b)),
                (VclBinOp::Le, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a <= b)),
                (VclBinOp::Gt, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a > b)),
                (VclBinOp::Ge, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a >= b)),
                (_, l, r) => Err(KernelError::TypeMismatch {
                    context: "binary evaluation".to_string(),
                    expected: "compatible operands".to_string(),
                    actual: format!("({}, {})", l.ty(), r.ty()),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => {
            let cv = eval_term(env, cond, locals, fuel, limit)?;
            match cv {
                VclValue::Bool(true) => eval_term(env, then_branch, locals, fuel, limit),
                VclValue::Bool(false) => eval_term(env, else_branch, locals, fuel, limit),
                other => Err(KernelError::TypeMismatch {
                    context: "if condition evaluation".to_string(),
                    expected: "Bool".to_string(),
                    actual: other.ty().to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            invoke_def(env, *callee, &arg_vals, fuel, limit, origin)
        }
        VclTerm::TupleLit { items, .. } => {
            let mut vs = Vec::with_capacity(items.len());
            for i in items {
                vs.push(eval_term(env, i, locals, fuel, limit)?);
            }
            Ok(VclValue::Tuple(vs))
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            let VclValue::Tuple(vs) = eval_term(env, tuple, locals, fuel, limit)? else {
                unreachable!("typechecked TupleProj")
            };
            Ok(vs[*index].clone())
        }
        VclTerm::SomeLit { elem_ty, value, .. } => {
            let v = eval_term(env, value, locals, fuel, limit)?;
            Ok(VclValue::Option {
                elem_ty: elem_ty.clone(),
                value: Some(Box::new(v)),
            })
        }
        VclTerm::NoneLit { elem_ty, .. } => Ok(VclValue::Option {
            elem_ty: elem_ty.clone(),
            value: None,
        }),
        VclTerm::ListLit { elem_ty, items, .. } => {
            let mut vs = Vec::with_capacity(items.len());
            for i in items {
                vs.push(eval_term(env, i, locals, fuel, limit)?);
            }
            Ok(VclValue::List {
                elem_ty: elem_ty.clone(),
                items: vs,
            })
        }
        VclTerm::ListCons { head, tail, .. } => {
            let hv = eval_term(env, head, locals, fuel, limit)?;
            let VclValue::List { elem_ty, items } = eval_term(env, tail, locals, fuel, limit)?
            else {
                unreachable!("typechecked ListCons")
            };
            let mut out = Vec::with_capacity(items.len() + 1);
            out.push(hv);
            out.extend(items);
            Ok(VclValue::List {
                elem_ty,
                items: out,
            })
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            ..
        } => {
            let mut map = BTreeMap::new();
            for (k, v) in entries {
                let kv = eval_term(env, k, locals, fuel, limit)?;
                let vv = eval_term(env, v, locals, fuel, limit)?;
                map.insert(kv, vv);
            }
            Ok(VclValue::Map {
                key_ty: key_ty.clone(),
                val_ty: val_ty.clone(),
                entries: map,
            })
        }
        VclTerm::StructLit { id, fields, .. } => {
            let mut fs = Vec::with_capacity(fields.len());
            for f in fields {
                fs.push(eval_term(env, f, locals, fuel, limit)?);
            }
            Ok(VclValue::Struct {
                id: *id,
                fields: fs,
            })
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            let VclValue::Struct { fields, .. } = eval_term(env, base, locals, fuel, limit)? else {
                unreachable!("typechecked FieldProj")
            };
            Ok(fields[*field_idx].clone())
        }
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            ..
        } => {
            let pval = match payload {
                Some(p) => Some(Box::new(eval_term(env, p, locals, fuel, limit)?)),
                None => None,
            };
            Ok(VclValue::Enum {
                id: *id,
                variant_idx: *variant_idx,
                payload: pval,
            })
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            ..
        } => {
            let sv = eval_term(env, state, locals, fuel, limit)?;
            Ok(VclValue::Step {
                ret_ty: ret_ty.clone(),
                state_ty: state_ty.clone(),
                is_return: false,
                payload: Box::new(sv),
            })
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            ..
        } => {
            let rv = eval_term(env, value, locals, fuel, limit)?;
            Ok(VclValue::Step {
                ret_ty: ret_ty.clone(),
                state_ty: state_ty.clone(),
                is_return: true,
                payload: Box::new(rv),
            })
        }
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => {
            let sval = eval_term(env, scrutinee, locals, fuel, limit)?;
            for arm in arms {
                let mut bound = BTreeMap::new();
                if match_pattern(&arm.pattern, &sval, &mut bound) {
                    let mut arm_locals = locals.clone();
                    arm_locals.extend(bound);
                    if let Some(g) = &arm.guard {
                        let gv = eval_term(env, g, &arm_locals, fuel, limit)?;
                        if gv != VclValue::Bool(true) {
                            continue;
                        }
                    }
                    return eval_term(env, &arm.body, &arm_locals, fuel, limit);
                }
            }
            Err(KernelError::NonExhaustiveMatch {
                context: "runtime match".to_string(),
                origin: origin.clone(),
            })
        }
        VclTerm::Container { op, .. } => eval_container_op(env, op, locals, fuel, limit),
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let coll_val = eval_term(env, coll, locals, fuel, limit)?;
            let mut state_val = eval_term(env, init, locals, fuel, limit)?;
            let mut env_vals = Vec::with_capacity(env_args.len());
            for a in env_args {
                env_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            let sdef = &env.get(*step_def).unwrap().def;
            let VclType::Step { ret_ty, state_ty } = &sdef.ret_ty else {
                unreachable!("typechecked FoldUntil")
            };

            let items = iter_collection_elements(&coll_val);
            for elem in items {
                let mut call_args = Vec::with_capacity(env_vals.len() + 2);
                call_args.extend(env_vals.iter().cloned());
                call_args.push(state_val);
                call_args.push(elem);

                let step_res = invoke_def(env, *step_def, &call_args, fuel, limit, origin)?;
                match step_res {
                    ret @ VclValue::Step {
                        is_return: true, ..
                    } => {
                        // Early exit: immediately propagate `Return(r)` without evaluating remaining items!
                        return Ok(ret);
                    }
                    VclValue::Step {
                        is_return: false,
                        payload,
                        ..
                    } => {
                        state_val = *payload;
                    }
                    _ => unreachable!("typechecked Step result"),
                }
            }

            Ok(VclValue::Step {
                ret_ty: (**ret_ty).clone(),
                state_ty: (**state_ty).clone(),
                is_return: false,
                payload: Box::new(state_val),
            })
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let coll_val = eval_term(env, coll, locals, fuel, limit)?;
            let mut acc_val = eval_term(env, init, locals, fuel, limit)?;
            let mut env_vals = Vec::with_capacity(env_args.len());
            for a in env_args {
                env_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            for elem in iter_collection_elements(&coll_val) {
                let mut call_args = Vec::with_capacity(env_vals.len() + 2);
                call_args.extend(env_vals.iter().cloned());
                call_args.push(acc_val);
                call_args.push(elem);
                acc_val = invoke_def(env, *step_def, &call_args, fuel, limit, origin)?;
            }
            Ok(acc_val)
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            origin,
        } => {
            let VclValue::List { items, .. } = eval_term(env, list, locals, fuel, limit)? else {
                unreachable!("typechecked ListMap")
            };
            let mut env_vals = Vec::with_capacity(env_args.len());
            for a in env_args {
                env_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            let out_elem_ty = env.get(*map_def).unwrap().def.ret_ty.clone();
            let mut out_items = Vec::with_capacity(items.len());
            for item in items {
                let mut call_args = Vec::with_capacity(env_vals.len() + 1);
                call_args.extend(env_vals.iter().cloned());
                call_args.push(item);
                out_items.push(invoke_def(env, *map_def, &call_args, fuel, limit, origin)?);
            }
            Ok(VclValue::List {
                elem_ty: out_elem_ty,
                items: out_items,
            })
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            origin,
        } => {
            let VclValue::List { elem_ty, items } = eval_term(env, list, locals, fuel, limit)?
            else {
                unreachable!("typechecked ListFilter")
            };
            let mut env_vals = Vec::with_capacity(env_args.len());
            for a in env_args {
                env_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            let mut out_items = Vec::new();
            for item in items {
                let mut call_args = Vec::with_capacity(env_vals.len() + 1);
                call_args.extend(env_vals.iter().cloned());
                call_args.push(item.clone());
                let keep = invoke_def(env, *pred_def, &call_args, fuel, limit, origin)?;
                if keep == VclValue::Bool(true) {
                    out_items.push(item);
                }
            }
            Ok(VclValue::List {
                elem_ty,
                items: out_items,
            })
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => {
            let VclValue::Map {
                key_ty, entries, ..
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!("typechecked MapMapValues")
            };
            let mut env_vals = Vec::with_capacity(env_args.len());
            for a in env_args {
                env_vals.push(eval_term(env, a, locals, fuel, limit)?);
            }
            let out_val_ty = env.get(*map_def).unwrap().def.ret_ty.clone();
            let mut out_entries = BTreeMap::new();
            // `entries` is a `BTreeMap`, so iteration is strictly in canonical ascending key order!
            for (k, v) in entries {
                let mut call_args = Vec::with_capacity(env_vals.len() + 2);
                call_args.extend(env_vals.iter().cloned());
                call_args.push(k.clone());
                call_args.push(v);
                let new_v = invoke_def(env, *map_def, &call_args, fuel, limit, origin)?;
                out_entries.insert(k, new_v);
            }
            Ok(VclValue::Map {
                key_ty,
                val_ty: out_val_ty,
                entries: out_entries,
            })
        }
    }
}

fn iter_collection_elements(coll: &VclValue) -> Vec<VclValue> {
    match coll {
        VclValue::List { items, .. } => items.clone(),
        VclValue::Map { entries, .. } => entries
            .iter()
            .map(|(k, v)| VclValue::Tuple(vec![k.clone(), v.clone()]))
            .collect(),
        _ => unreachable!("typechecked collection"),
    }
}

fn invoke_def(
    env: &AdmittedEnv,
    callee: DefId,
    arg_vals: &[VclValue],
    fuel: &mut u64,
    limit: u64,
    origin: &Option<SourceOrigin>,
) -> Result<VclValue, KernelError> {
    let adef = env
        .get(callee)
        .ok_or(KernelError::UnknownDefinition { id: callee })?;
    let mut callee_locals = BTreeMap::new();
    for ((vid, _, _), val) in adef.def.params.iter().zip(arg_vals) {
        callee_locals.insert(*vid, val.clone());
    }
    if let Some(req) = &adef.def.requires {
        let rv = eval_term(env, req, &callee_locals, fuel, limit)?;
        if rv != VclValue::Bool(true) {
            return Err(KernelError::PreconditionViolated {
                callee: adef.def.name.clone(),
                origin: origin.clone(),
            });
        }
    }
    eval_term(env, &adef.def.body, &callee_locals, fuel, limit)
}

fn match_pattern(
    pat: &VclPattern,
    val: &VclValue,
    bindings: &mut BTreeMap<VarId, VclValue>,
) -> bool {
    match (pat, val) {
        (VclPattern::Wildcard, _) => true,
        (VclPattern::Bind(vid), v) => {
            bindings.insert(*vid, v.clone());
            true
        }
        (VclPattern::Lit(pv), v) => pv == v,
        (VclPattern::Tuple(ps), VclValue::Tuple(vs)) => {
            ps.len() == vs.len()
                && ps
                    .iter()
                    .zip(vs)
                    .all(|(p, v)| match_pattern(p, v, bindings))
        }
        (
            VclPattern::OptionSome(p),
            VclValue::Option {
                value: Some(inner), ..
            },
        ) => match_pattern(p, inner, bindings),
        (VclPattern::OptionNone, VclValue::Option { value: None, .. }) => true,
        (
            VclPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload: pat_p,
            },
            VclValue::Enum {
                id,
                variant_idx: val_idx,
                payload: val_p,
            },
        ) if enum_id == id && variant_idx == val_idx => match (pat_p, val_p) {
            (None, None) => true,
            (Some(p), Some(v)) => match_pattern(p, v, bindings),
            _ => false,
        },
        (
            VclPattern::StepContinue(p),
            VclValue::Step {
                is_return: false,
                payload,
                ..
            },
        ) => match_pattern(p, payload, bindings),
        (
            VclPattern::StepReturn(p),
            VclValue::Step {
                is_return: true,
                payload,
                ..
            },
        ) => match_pattern(p, payload, bindings),
        _ => false,
    }
}

fn eval_container_op(
    env: &AdmittedEnv,
    op: &VclContainerOp,
    locals: &BTreeMap<VarId, VclValue>,
    fuel: &mut u64,
    limit: u64,
) -> Result<VclValue, KernelError> {
    match op {
        VclContainerOp::ListConcat { lhs, rhs } => {
            let VclValue::List {
                elem_ty,
                items: mut l,
            } = eval_term(env, lhs, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let VclValue::List { items: r, .. } = eval_term(env, rhs, locals, fuel, limit)? else {
                unreachable!()
            };
            l.extend(r);
            Ok(VclValue::List { elem_ty, items: l })
        }
        VclContainerOp::ListLen { list } => {
            let VclValue::List { items, .. } = eval_term(env, list, locals, fuel, limit)? else {
                unreachable!()
            };
            Ok(VclValue::Int(BigInt::from(items.len())))
        }
        VclContainerOp::ListGet { list, index } => {
            let VclValue::List { elem_ty, items } = eval_term(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let VclValue::Int(idx) = eval_term(env, index, locals, fuel, limit)? else {
                unreachable!()
            };
            let found = if idx.is_negative() {
                None
            } else {
                idx.to_usize().and_then(|i| items.get(i).cloned())
            };
            Ok(VclValue::Option {
                elem_ty,
                value: found.map(Box::new),
            })
        }
        VclContainerOp::ListContains { list, elem } => {
            let VclValue::List { items, .. } = eval_term(env, list, locals, fuel, limit)? else {
                unreachable!()
            };
            let ev = eval_term(env, elem, locals, fuel, limit)?;
            Ok(VclValue::Bool(items.contains(&ev)))
        }
        VclContainerOp::ListPush { list, elem } => {
            let VclValue::List { elem_ty, mut items } = eval_term(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let ev = eval_term(env, elem, locals, fuel, limit)?;
            items.push(ev);
            Ok(VclValue::List { elem_ty, items })
        }
        VclContainerOp::ListSumInt { list } => {
            let VclValue::List { items, .. } = eval_term(env, list, locals, fuel, limit)? else {
                unreachable!()
            };
            let mut sum = BigInt::zero();
            for item in items {
                let VclValue::Int(n) = item else {
                    unreachable!()
                };
                sum += n;
            }
            Ok(VclValue::Int(sum))
        }
        VclContainerOp::MapLen { map } => {
            let VclValue::Map { entries, .. } = eval_term(env, map, locals, fuel, limit)? else {
                unreachable!()
            };
            Ok(VclValue::Int(BigInt::from(entries.len())))
        }
        VclContainerOp::MapContains { map, key } => {
            let VclValue::Map { entries, .. } = eval_term(env, map, locals, fuel, limit)? else {
                unreachable!()
            };
            let kv = eval_term(env, key, locals, fuel, limit)?;
            Ok(VclValue::Bool(entries.contains_key(&kv)))
        }
        VclContainerOp::MapGet { map, key } => {
            let VclValue::Map {
                val_ty, entries, ..
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term(env, key, locals, fuel, limit)?;
            Ok(VclValue::Option {
                elem_ty: val_ty,
                value: entries.get(&kv).cloned().map(Box::new),
            })
        }
        VclContainerOp::MapSet { map, key, val } => {
            let VclValue::Map {
                key_ty,
                val_ty,
                mut entries,
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term(env, key, locals, fuel, limit)?;
            let vv = eval_term(env, val, locals, fuel, limit)?;
            entries.insert(kv, vv);
            Ok(VclValue::Map {
                key_ty,
                val_ty,
                entries,
            })
        }
        VclContainerOp::MapRemove { map, key } => {
            let VclValue::Map {
                key_ty,
                val_ty,
                mut entries,
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term(env, key, locals, fuel, limit)?;
            entries.remove(&kv);
            Ok(VclValue::Map {
                key_ty,
                val_ty,
                entries,
            })
        }
        VclContainerOp::MapKeys { map } => {
            let VclValue::Map {
                key_ty, entries, ..
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            Ok(VclValue::List {
                elem_ty: key_ty,
                items: entries.keys().cloned().collect(),
            })
        }
        VclContainerOp::MapValues { map } => {
            let VclValue::Map {
                val_ty, entries, ..
            } = eval_term(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            Ok(VclValue::List {
                elem_ty: val_ty,
                items: entries.values().cloned().collect(),
            })
        }
    }
}

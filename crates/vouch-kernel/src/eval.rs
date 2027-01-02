use std::collections::{BTreeMap, BTreeSet};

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
    let reg = TypeRegistry::from_admitted(env);
    let _ = typecheck_term(term, &BTreeMap::new(), &reg, "closed term")?;
    let mut fuel = max_steps;
    let mut empty = BTreeMap::new();
    let val = eval_term_mut(env, term, &mut empty, &mut fuel, max_steps)?;
    Ok((val, max_steps - fuel))
}

/// Shared target-binding validation and T47 transitive self-reference ban for closed goals.
#[allow(clippy::too_many_arguments)]
fn validate_goal_target_binding<'a>(
    env: &'a AdmittedEnv,
    goal_id: &str,
    target_def: DefId,
    expected_target_version: &Option<String>,
    expected_target_digest: &Option<String>,
    lhs: &VclTerm,
    rhs_term: &VclTerm,
    rhs_label: &str,
) -> Result<&'a AdmittedDef, KernelError> {
    let adef = env
        .get(target_def)
        .ok_or(KernelError::UnknownDefinition { id: target_def })?;

    if let Some(expected_ver) = expected_target_version
        && adef.def.version.as_ref() != Some(expected_ver)
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' version {:?} does not match requested version '{}'",
                adef.def.name, adef.def.version, expected_ver
            ),
        });
    }

    if let Some(expected_digest) = expected_target_digest
        && &adef.digest != expected_digest
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' digest '{}' does not match expected '{}'",
                adef.def.name, adef.digest, expected_digest
            ),
        });
    }

    match lhs {
        VclTerm::Call { callee, .. } if *callee == target_def => {}
        _ => {
            return Err(KernelError::GoalBindingMismatch {
                reason: format!(
                    "goal '{}' lhs must be a direct call to target '{}'",
                    goal_id, adef.def.name
                ),
            });
        }
    }

    // Forbid `rhs_term` from referencing `target_def` either directly OR transitively
    // through helper functions, combinator callbacks, or preconditions. When `target_def`
    // is a `via` wrapper (`<f>$dec_eval`), also forbid `<f>`, `<f>$adapter_ok`, and `<f>$obs`.
    let mut forbidden_rhs_defs = BTreeSet::new();
    forbidden_rhs_defs.insert(target_def);
    if let Some(base) = adef.def.name.strip_suffix("$dec_eval") {
        let adapter_name = format!("{base}$adapter_ok");
        let obs_name = format!("{base}$obs");
        for (&cid, cdef) in &env.defs {
            if cdef.def.name == base || cdef.def.name == adapter_name || cdef.def.name == obs_name {
                forbidden_rhs_defs.insert(cid);
            }
        }
    }
    if let Some(hit) = rhs_transitively_references_any(env, rhs_term, &forbidden_rhs_defs) {
        let hit_name = env
            .get(hit)
            .map(|d| d.def.name.as_str())
            .unwrap_or("<unknown>");
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "goal '{}' {} cannot reference target '{}' (transitively reached '{}')",
                goal_id, rhs_label, adef.def.name, hit_name
            ),
        });
    }

    Ok(adef)
}

/// Check a closed `EvalEq(lhs, rhs)` goal and emit a kernel certificate if verified.
pub fn check_eval_eq(
    env: &AdmittedEnv,
    goal: &VclGoal,
    max_steps: u64,
) -> Result<VclCertificate, KernelError> {
    let adef = validate_goal_target_binding(
        env,
        &goal.goal_id,
        goal.target_def,
        &goal.expected_target_version,
        &goal.expected_target_digest,
        &goal.lhs,
        &goal.rhs,
        "rhs",
    )?;

    let reg = TypeRegistry::from_admitted(env);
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

/// Check a closed `EvalPred(lhs, |result_var| predicate)` goal (`expect_where`) and emit a
/// kernel certificate binding the target's canonical result value if `predicate(lhs) == true`.
pub fn check_eval_pred(
    env: &AdmittedEnv,
    goal: &VclPredGoal,
    max_steps: u64,
) -> Result<VclCertificate, KernelError> {
    let adef = validate_goal_target_binding(
        env,
        &goal.goal_id,
        goal.target_def,
        &goal.expected_target_version,
        &goal.expected_target_digest,
        &goal.lhs,
        &goal.predicate,
        "predicate",
    )?;

    let reg = TypeRegistry::from_admitted(env);
    let empty_scope = BTreeMap::new();
    let lhs_ty = typecheck_term(&goal.lhs, &empty_scope, &reg, "goal lhs")?;

    let mut pred_scope = BTreeMap::new();
    pred_scope.insert(goal.result_var, lhs_ty);
    let pred_ty = typecheck_term(&goal.predicate, &pred_scope, &reg, "goal predicate")?;
    if pred_ty != VclType::Bool {
        return Err(KernelError::TypeMismatch {
            context: format!("EvalPred goal '{}'", goal.goal_id),
            expected: VclType::Bool.to_string(),
            actual: pred_ty.to_string(),
            origin: goal.predicate.origin().cloned(),
        });
    }

    let (lhs_val, lhs_steps) = eval_closed(env, &goal.lhs, max_steps)?;
    let mut pred_fuel = max_steps;
    let mut pred_locals = BTreeMap::new();
    pred_locals.insert(goal.result_var, lhs_val.clone());
    let pred_val = eval_term_mut(
        env,
        &goal.predicate,
        &mut pred_locals,
        &mut pred_fuel,
        max_steps,
    )?;
    let rhs_steps = max_steps - pred_fuel;

    if pred_val != VclValue::Bool(true) {
        return Err(KernelError::EvalNotEqual {
            goal_id: goal.goal_id.clone(),
            lhs_value: Box::new(pred_val),
            rhs_value: Box::new(VclValue::Bool(true)),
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

fn rhs_transitively_references_any(
    env: &AdmittedEnv,
    rhs: &VclTerm,
    forbidden: &BTreeSet<DefId>,
) -> Option<DefId> {
    let mut queue = Vec::new();
    collect_callees(rhs, &mut queue);
    let mut visited = BTreeSet::new();
    while let Some(def_id) = queue.pop() {
        if forbidden.contains(&def_id) {
            return Some(def_id);
        }
        if !visited.insert(def_id) {
            continue;
        }
        if let Some(adef) = env.get(def_id) {
            if let Some(req) = &adef.def.requires {
                collect_callees(req, &mut queue);
            }
            collect_callees(&adef.def.body, &mut queue);
        }
    }
    None
}

fn eval_term_mut(
    env: &AdmittedEnv,
    mut term: &VclTerm,
    locals: &mut BTreeMap<VarId, VclValue>,
    fuel: &mut u64,
    limit: u64,
) -> Result<VclValue, KernelError> {
    // Track local bindings introduced by tail-iterated `Let` / `Match` steps so we mutate
    // `locals` in O(1) without cloning and restore every overwritten/inserted key on exit.
    let mut undo: Vec<(VarId, Option<VclValue>)> = Vec::new();
    let res = 'eval: loop {
        if *fuel == 0 {
            break Err(KernelError::BudgetExhausted { limit });
        }
        *fuel -= 1;

        match term {
            VclTerm::Lit { value, .. } => break Ok(value.clone()),
            VclTerm::Var { id, .. } => {
                break locals
                    .get(id)
                    .cloned()
                    .ok_or_else(|| KernelError::UnboundVariable {
                        context: "evaluation".to_string(),
                        var: *id,
                    });
            }
            VclTerm::Let { var, val, body, .. } => {
                let v = match eval_term_mut(env, val, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let prev = locals.insert(*var, v);
                undo.push((*var, prev));
                term = body;
            }
            VclTerm::Unary { op, expr, origin } => {
                let v = match eval_term_mut(env, expr, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break match (op, v) {
                    (VclUnaryOp::Neg, VclValue::Int(n)) => Ok(VclValue::Int(-n)),
                    (VclUnaryOp::Neg, VclValue::I64(n)) => n
                        .checked_neg()
                        .map(VclValue::I64)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: "i64_neg",
                            origin: origin.clone(),
                        }),
                    (VclUnaryOp::Not, VclValue::Bool(b)) => Ok(VclValue::Bool(!b)),
                    (_, other) => Err(KernelError::TypeMismatch {
                        context: "unary evaluation".to_string(),
                        expected: "matching operand".to_string(),
                        actual: other.ty().to_string(),
                        origin: origin.clone(),
                    }),
                };
            }
            VclTerm::Binary {
                op,
                lhs,
                rhs,
                origin,
            } => {
                let lv = match eval_term_mut(env, lhs, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let rv = match eval_term_mut(env, rhs, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break match (op, lv, rv) {
                    (VclBinOp::Add, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a + b)),
                    (VclBinOp::Sub, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a - b)),
                    (VclBinOp::Mul, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a * b)),
                    (VclBinOp::Div, VclValue::Int(a), VclValue::Int(b)) => {
                        if b.is_zero() {
                            Err(KernelError::StuckDomainError {
                                op: "div",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            })
                        } else {
                            Ok(VclValue::Int(a / b))
                        }
                    }
                    (VclBinOp::Mod, VclValue::Int(a), VclValue::Int(b)) => {
                        if b.is_zero() {
                            Err(KernelError::StuckDomainError {
                                op: "mod",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            })
                        } else {
                            Ok(VclValue::Int(a % b))
                        }
                    }
                    (VclBinOp::Eq, a, b) => Ok(VclValue::Bool(a == b)),
                    (VclBinOp::Ne, a, b) => Ok(VclValue::Bool(a != b)),
                    (VclBinOp::Lt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a < b)),
                    (VclBinOp::Le, VclValue::Int(a), VclValue::Int(b)) => {
                        Ok(VclValue::Bool(a <= b))
                    }
                    (VclBinOp::Gt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a > b)),
                    (VclBinOp::Ge, VclValue::Int(a), VclValue::Int(b)) => {
                        Ok(VclValue::Bool(a >= b))
                    }
                    (_, l, r) => eval_fixed_binop(*op, &l, &r, rhs.origin(), origin)
                        .unwrap_or_else(|| {
                            Err(KernelError::TypeMismatch {
                                context: "binary evaluation".to_string(),
                                expected: "compatible operands".to_string(),
                                actual: format!("({}, {})", l.ty(), r.ty()),
                                origin: origin.clone(),
                            })
                        }),
                };
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                origin,
            } => {
                let cv = match eval_term_mut(env, cond, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                match cv {
                    VclValue::Bool(true) => term = then_branch,
                    VclValue::Bool(false) => term = else_branch,
                    other => {
                        break Err(KernelError::TypeMismatch {
                            context: "if condition evaluation".to_string(),
                            expected: "Bool".to_string(),
                            actual: other.ty().to_string(),
                            origin: origin.clone(),
                        });
                    }
                }
            }
            VclTerm::Call {
                callee,
                args,
                origin,
            } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                let mut err = None;
                for a in args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => arg_vals.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = err {
                    break Err(e);
                }
                break invoke_def(env, *callee, &arg_vals, fuel, limit, origin);
            }
            VclTerm::TupleLit { items, .. } => {
                let mut vs = Vec::with_capacity(items.len());
                let mut err = None;
                for i in items {
                    match eval_term_mut(env, i, locals, fuel, limit) {
                        Ok(v) => vs.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::Tuple(vs)),
                };
            }
            VclTerm::TupleProj { tuple, index, .. } => {
                let VclValue::Tuple(vs) = (match eval_term_mut(env, tuple, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                }) else {
                    unreachable!("typechecked TupleProj")
                };
                break Ok(vs[*index].clone());
            }
            VclTerm::SomeLit { elem_ty, value, .. } => {
                let v = match eval_term_mut(env, value, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break Ok(VclValue::Option {
                    elem_ty: elem_ty.clone(),
                    value: Some(Box::new(v)),
                });
            }
            VclTerm::NoneLit { elem_ty, .. } => {
                break Ok(VclValue::Option {
                    elem_ty: elem_ty.clone(),
                    value: None,
                });
            }
            VclTerm::ListLit { elem_ty, items, .. } => {
                let mut vs = Vec::with_capacity(items.len());
                let mut err = None;
                for i in items {
                    match eval_term_mut(env, i, locals, fuel, limit) {
                        Ok(v) => vs.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::List {
                        elem_ty: elem_ty.clone(),
                        items: vs,
                    }),
                };
            }
            VclTerm::ListCons { head, tail, .. } => {
                let hv = match eval_term_mut(env, head, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let VclValue::List { elem_ty, items } =
                    (match eval_term_mut(env, tail, locals, fuel, limit) {
                        Ok(v) => v,
                        Err(e) => break Err(e),
                    })
                else {
                    unreachable!("typechecked ListCons")
                };
                let mut out = Vec::with_capacity(items.len() + 1);
                out.push(hv);
                out.extend(items);
                break Ok(VclValue::List {
                    elem_ty,
                    items: out,
                });
            }
            VclTerm::MapLit {
                key_ty,
                val_ty,
                entries,
                ..
            } => {
                let mut map = BTreeMap::new();
                let mut err = None;
                for (k, v) in entries {
                    let kv = match eval_term_mut(env, k, locals, fuel, limit) {
                        Ok(val) => val,
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    };
                    let vv = match eval_term_mut(env, v, locals, fuel, limit) {
                        Ok(val) => val,
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    };
                    map.insert(kv, vv);
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::Map {
                        key_ty: key_ty.clone(),
                        val_ty: val_ty.clone(),
                        entries: map,
                    }),
                };
            }
            VclTerm::StructLit { id, fields, .. } => {
                let mut fs = Vec::with_capacity(fields.len());
                let mut err = None;
                for f in fields {
                    match eval_term_mut(env, f, locals, fuel, limit) {
                        Ok(v) => fs.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::Struct {
                        id: *id,
                        fields: fs,
                    }),
                };
            }
            VclTerm::FieldProj {
                base, field_idx, ..
            } => {
                let VclValue::Struct { fields, .. } =
                    (match eval_term_mut(env, base, locals, fuel, limit) {
                        Ok(v) => v,
                        Err(e) => break Err(e),
                    })
                else {
                    unreachable!("typechecked FieldProj")
                };
                break Ok(fields[*field_idx].clone());
            }
            VclTerm::EnumLit {
                id,
                variant_idx,
                payload,
                ..
            } => {
                let pval = match payload {
                    Some(p) => match eval_term_mut(env, p, locals, fuel, limit) {
                        Ok(v) => Some(Box::new(v)),
                        Err(e) => break Err(e),
                    },
                    None => None,
                };
                break Ok(VclValue::Enum {
                    id: *id,
                    variant_idx: *variant_idx,
                    payload: pval,
                });
            }
            VclTerm::StepContinue {
                ret_ty,
                state_ty,
                state,
                ..
            } => {
                let sv = match eval_term_mut(env, state, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break Ok(VclValue::Step {
                    ret_ty: ret_ty.clone(),
                    state_ty: state_ty.clone(),
                    is_return: false,
                    payload: Box::new(sv),
                });
            }
            VclTerm::StepReturn {
                ret_ty,
                state_ty,
                value,
                ..
            } => {
                let rv = match eval_term_mut(env, value, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break Ok(VclValue::Step {
                    ret_ty: ret_ty.clone(),
                    state_ty: state_ty.clone(),
                    is_return: true,
                    payload: Box::new(rv),
                });
            }
            VclTerm::Match {
                scrutinee,
                arms,
                origin,
            } => {
                let sval = match eval_term_mut(env, scrutinee, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let mut matched_body: Option<&VclTerm> = None;
                let mut guard_err: Option<KernelError> = None;
                for arm in arms {
                    let mut bound = BTreeMap::new();
                    if match_pattern(&arm.pattern, &sval, &mut bound) {
                        let undo_mark = undo.len();
                        for (vid, val) in bound {
                            let prev = locals.insert(vid, val);
                            undo.push((vid, prev));
                        }
                        if let Some(g) = &arm.guard {
                            match eval_term_mut(env, g, locals, fuel, limit) {
                                Ok(VclValue::Bool(true)) => {}
                                Ok(_) => {
                                    while undo.len() > undo_mark {
                                        let (vid, prev) = undo.pop().unwrap();
                                        restore_local(locals, vid, prev);
                                    }
                                    continue;
                                }
                                Err(e) => {
                                    guard_err = Some(e);
                                    break;
                                }
                            }
                        }
                        matched_body = Some(&arm.body);
                        break;
                    }
                }
                if let Some(e) = guard_err {
                    break Err(e);
                }
                if let Some(body) = matched_body {
                    term = body;
                } else {
                    break Err(KernelError::NonExhaustiveMatch {
                        context: "runtime match".to_string(),
                        origin: origin.clone(),
                    });
                }
            }
            VclTerm::Container { op, .. } => {
                break eval_container_op(env, op, locals, fuel, limit);
            }
            VclTerm::FoldUntil {
                coll,
                init,
                step_def,
                env_args,
                origin,
            } => {
                let coll_val = match eval_term_mut(env, coll, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let mut state_val = match eval_term_mut(env, init, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let mut env_vals = Vec::with_capacity(env_args.len());
                let mut err = None;
                for a in env_args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => env_vals.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = err {
                    break Err(e);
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

                    match invoke_def(env, *step_def, &call_args, fuel, limit, origin) {
                        Ok(
                            ret @ VclValue::Step {
                                is_return: true, ..
                            },
                        ) => {
                            break 'eval Ok(ret);
                        }
                        Ok(VclValue::Step {
                            is_return: false,
                            payload,
                            ..
                        }) => {
                            state_val = *payload;
                        }
                        Ok(_) => unreachable!("typechecked Step result"),
                        Err(e) => {
                            break 'eval Err(e);
                        }
                    }
                }
                break Ok(VclValue::Step {
                    ret_ty: (**ret_ty).clone(),
                    state_ty: (**state_ty).clone(),
                    is_return: false,
                    payload: Box::new(state_val),
                });
            }
            VclTerm::ListFold {
                coll,
                init,
                step_def,
                env_args,
                origin,
            } => {
                let coll_val = match eval_term_mut(env, coll, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let mut acc_val = match eval_term_mut(env, init, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let mut env_vals = Vec::with_capacity(env_args.len());
                for a in env_args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => env_vals.push(v),
                        Err(e) => break 'eval Err(e),
                    }
                }
                for elem in iter_collection_elements(&coll_val) {
                    let mut call_args = Vec::with_capacity(env_vals.len() + 2);
                    call_args.extend(env_vals.iter().cloned());
                    call_args.push(acc_val);
                    call_args.push(elem);
                    match invoke_def(env, *step_def, &call_args, fuel, limit, origin) {
                        Ok(v) => acc_val = v,
                        Err(e) => break 'eval Err(e),
                    }
                }
                break Ok(acc_val);
            }
            VclTerm::ListMap {
                list,
                map_def,
                env_args,
                origin,
            } => {
                let VclValue::List { items, .. } =
                    (match eval_term_mut(env, list, locals, fuel, limit) {
                        Ok(v) => v,
                        Err(e) => break Err(e),
                    })
                else {
                    unreachable!("typechecked ListMap")
                };
                let mut env_vals = Vec::with_capacity(env_args.len());
                let mut err = None;
                for a in env_args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => env_vals.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = err {
                    break Err(e);
                }
                let out_elem_ty = env.get(*map_def).unwrap().def.ret_ty.clone();
                let mut out_items = Vec::with_capacity(items.len());
                for item in items {
                    let mut call_args = Vec::with_capacity(env_vals.len() + 1);
                    call_args.extend(env_vals.iter().cloned());
                    call_args.push(item);
                    match invoke_def(env, *map_def, &call_args, fuel, limit, origin) {
                        Ok(v) => out_items.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::List {
                        elem_ty: out_elem_ty,
                        items: out_items,
                    }),
                };
            }
            VclTerm::ListFilter {
                list,
                pred_def,
                env_args,
                origin,
            } => {
                let VclValue::List { elem_ty, items } =
                    (match eval_term_mut(env, list, locals, fuel, limit) {
                        Ok(v) => v,
                        Err(e) => break Err(e),
                    })
                else {
                    unreachable!("typechecked ListFilter")
                };
                let mut env_vals = Vec::with_capacity(env_args.len());
                let mut err = None;
                for a in env_args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => env_vals.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = err {
                    break Err(e);
                }
                let mut out_items = Vec::new();
                for item in items {
                    let mut call_args = Vec::with_capacity(env_vals.len() + 1);
                    call_args.extend(env_vals.iter().cloned());
                    call_args.push(item.clone());
                    match invoke_def(env, *pred_def, &call_args, fuel, limit, origin) {
                        Ok(keep) => {
                            if keep == VclValue::Bool(true) {
                                out_items.push(item);
                            }
                        }
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::List {
                        elem_ty,
                        items: out_items,
                    }),
                };
            }
            VclTerm::MapMapValues {
                map,
                map_def,
                env_args,
                origin,
            } => {
                let VclValue::Map {
                    key_ty, entries, ..
                } = (match eval_term_mut(env, map, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                })
                else {
                    unreachable!("typechecked MapMapValues")
                };
                let mut env_vals = Vec::with_capacity(env_args.len());
                let mut err = None;
                for a in env_args {
                    match eval_term_mut(env, a, locals, fuel, limit) {
                        Ok(v) => env_vals.push(v),
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                if let Some(e) = err {
                    break Err(e);
                }
                let out_val_ty = env.get(*map_def).unwrap().def.ret_ty.clone();
                let mut out_entries = BTreeMap::new();
                for (k, v) in entries {
                    let mut call_args = Vec::with_capacity(env_vals.len() + 2);
                    call_args.extend(env_vals.iter().cloned());
                    call_args.push(k.clone());
                    call_args.push(v);
                    match invoke_def(env, *map_def, &call_args, fuel, limit, origin) {
                        Ok(new_v) => {
                            out_entries.insert(k, new_v);
                        }
                        Err(e) => {
                            err = Some(e);
                            break;
                        }
                    }
                }
                break match err {
                    Some(e) => Err(e),
                    None => Ok(VclValue::Map {
                        key_ty,
                        val_ty: out_val_ty,
                        entries: out_entries,
                    }),
                };
            }
            VclTerm::CheckedCheck {
                inner_ty,
                pred,
                expr,
                origin,
            } => {
                let v = match eval_term_mut(env, expr, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                let checked_ty = VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred: *pred,
                };
                break match invoke_def(env, *pred, std::slice::from_ref(&v), fuel, limit, origin) {
                    Ok(VclValue::Bool(true)) => Ok(VclValue::Option {
                        elem_ty: checked_ty,
                        value: Some(Box::new(VclValue::Checked {
                            inner_ty: inner_ty.clone(),
                            pred: *pred,
                            value: Box::new(v),
                        })),
                    }),
                    Ok(VclValue::Bool(false)) => Ok(VclValue::Option {
                        elem_ty: checked_ty,
                        value: None,
                    }),
                    Ok(other) => Err(KernelError::TypeMismatch {
                        context: "Checked::check predicate evaluation".to_string(),
                        expected: "Bool".to_string(),
                        actual: other.ty().to_string(),
                        origin: origin.clone(),
                    }),
                    Err(e) => Err(e),
                };
            }
            VclTerm::CheckedFromProved {
                inner_ty,
                pred,
                expr,
                origin,
                ..
            } => {
                let v = match eval_term_mut(env, expr, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break match invoke_def(env, *pred, std::slice::from_ref(&v), fuel, limit, origin) {
                    Ok(VclValue::Bool(true)) => Ok(VclValue::Checked {
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        value: Box::new(v),
                    }),
                    Ok(_) => Err(KernelError::StuckDomainError {
                        op: "checked_from_proved",
                        origin: origin.clone(),
                    }),
                    Err(e) => Err(e),
                };
            }
            VclTerm::CheckedValue { expr, origin } => {
                let v = match eval_term_mut(env, expr, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break match v {
                    VclValue::Checked { value, .. } => Ok(*value),
                    other => Err(KernelError::TypeMismatch {
                        context: "Checked::value evaluation".to_string(),
                        expected: "Checked<T, P>".to_string(),
                        actual: other.ty().to_string(),
                        origin: origin.clone(),
                    }),
                };
            }
            VclTerm::IntCast {
                expr,
                from_ty,
                to_ty,
                checked,
                origin,
            } => {
                let v = match eval_term_mut(env, expr, locals, fuel, limit) {
                    Ok(v) => v,
                    Err(e) => break Err(e),
                };
                break eval_int_cast(&v, from_ty, to_ty, *checked, origin);
            }
        }
    };

    for (vid, prev) in undo.into_iter().rev() {
        restore_local(locals, vid, prev);
    }
    res
}

fn restore_local(locals: &mut BTreeMap<VarId, VclValue>, vid: VarId, prev: Option<VclValue>) {
    match prev {
        Some(v) => {
            locals.insert(vid, v);
        }
        None => {
            locals.remove(&vid);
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
        VclValue::Bytes(bs) => bs.iter().copied().map(VclValue::U8).collect(),
        _ => unreachable!("typechecked collection"),
    }
}

macro_rules! impl_fixed_arith {
    ($op:expr, $a:expr, $b:expr, $wrap:path, $add:expr, $sub:expr, $mul:expr, $div:expr, $rem:expr, $origin:expr, $rhs_origin:expr) => {
        match $op {
            VclBinOp::Add => {
                Some(
                    $a.checked_add($b)
                        .map($wrap)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: $add,
                            origin: $origin.clone(),
                        }),
                )
            }
            VclBinOp::Sub => {
                Some(
                    $a.checked_sub($b)
                        .map($wrap)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: $sub,
                            origin: $origin.clone(),
                        }),
                )
            }
            VclBinOp::Mul => {
                Some(
                    $a.checked_mul($b)
                        .map($wrap)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: $mul,
                            origin: $origin.clone(),
                        }),
                )
            }
            VclBinOp::Div => {
                Some(
                    $a.checked_div($b)
                        .map($wrap)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: $div,
                            origin: $rhs_origin.cloned().or_else(|| $origin.clone()),
                        }),
                )
            }
            VclBinOp::Mod => {
                Some(
                    $a.checked_rem($b)
                        .map($wrap)
                        .ok_or_else(|| KernelError::StuckDomainError {
                            op: $rem,
                            origin: $rhs_origin.cloned().or_else(|| $origin.clone()),
                        }),
                )
            }
            VclBinOp::Lt => Some(Ok(VclValue::Bool($a < $b))),
            VclBinOp::Le => Some(Ok(VclValue::Bool($a <= $b))),
            VclBinOp::Gt => Some(Ok(VclValue::Bool($a > $b))),
            VclBinOp::Ge => Some(Ok(VclValue::Bool($a >= $b))),
            _ => None,
        }
    };
}

fn eval_fixed_binop(
    op: VclBinOp,
    lhs: &VclValue,
    rhs: &VclValue,
    rhs_origin: Option<&SourceOrigin>,
    origin: &Option<SourceOrigin>,
) -> Option<Result<VclValue, KernelError>> {
    match (lhs, rhs) {
        (VclValue::U64(a), VclValue::U64(b)) => impl_fixed_arith!(
            op,
            *a,
            *b,
            VclValue::U64,
            "u64_add",
            "u64_sub",
            "u64_mul",
            "u64_div",
            "u64_rem",
            origin,
            rhs_origin
        ),
        (VclValue::U32(a), VclValue::U32(b)) => impl_fixed_arith!(
            op,
            *a,
            *b,
            VclValue::U32,
            "u32_add",
            "u32_sub",
            "u32_mul",
            "u32_div",
            "u32_rem",
            origin,
            rhs_origin
        ),
        (VclValue::U8(a), VclValue::U8(b)) => impl_fixed_arith!(
            op,
            *a,
            *b,
            VclValue::U8,
            "u8_add",
            "u8_sub",
            "u8_mul",
            "u8_div",
            "u8_rem",
            origin,
            rhs_origin
        ),
        (VclValue::I64(a), VclValue::I64(b)) => impl_fixed_arith!(
            op,
            *a,
            *b,
            VclValue::I64,
            "i64_add",
            "i64_sub",
            "i64_mul",
            "i64_div",
            "i64_rem",
            origin,
            rhs_origin
        ),
        _ => None,
    }
}

fn eval_int_cast(
    val: &VclValue,
    from_ty: &VclType,
    to_ty: &VclType,
    checked: bool,
    origin: &Option<SourceOrigin>,
) -> Result<VclValue, KernelError> {
    if !is_valid_int_cast(from_ty, to_ty, checked) || &val.ty() != from_ty {
        return Err(KernelError::TypeMismatch {
            context: "integer cast evaluation".to_string(),
            expected: from_ty.to_string(),
            actual: val.ty().to_string(),
            origin: origin.clone(),
        });
    }
    let converted = match (val, to_ty) {
        (VclValue::U8(x), VclType::U32) => Some(VclValue::U32(u32::from(*x))),
        (VclValue::U8(x), VclType::U64) => Some(VclValue::U64(u64::from(*x))),
        (VclValue::U8(x), VclType::I64) => Some(VclValue::I64(i64::from(*x))),
        (VclValue::U8(x), VclType::Int) => Some(VclValue::Int(BigInt::from(*x))),
        (VclValue::U32(x), VclType::U64) => Some(VclValue::U64(u64::from(*x))),
        (VclValue::U32(x), VclType::I64) => Some(VclValue::I64(i64::from(*x))),
        (VclValue::U32(x), VclType::Int) => Some(VclValue::Int(BigInt::from(*x))),
        (VclValue::U64(x), VclType::Int) => Some(VclValue::Int(BigInt::from(*x))),
        (VclValue::I64(x), VclType::Int) => Some(VclValue::Int(BigInt::from(*x))),
        (VclValue::Int(x), VclType::I64) => x.to_i64().map(VclValue::I64),
        (VclValue::Int(x), VclType::U64) => x.to_u64().map(VclValue::U64),
        (VclValue::Int(x), VclType::U32) => x.to_u32().map(VclValue::U32),
        (VclValue::Int(x), VclType::U8) => x.to_u8().map(VclValue::U8),
        (VclValue::I64(x), VclType::U64) => u64::try_from(*x).ok().map(VclValue::U64),
        (VclValue::I64(x), VclType::U32) => u32::try_from(*x).ok().map(VclValue::U32),
        (VclValue::I64(x), VclType::U8) => u8::try_from(*x).ok().map(VclValue::U8),
        (VclValue::U64(x), VclType::I64) => i64::try_from(*x).ok().map(VclValue::I64),
        (VclValue::U64(x), VclType::U32) => u32::try_from(*x).ok().map(VclValue::U32),
        (VclValue::U64(x), VclType::U8) => u8::try_from(*x).ok().map(VclValue::U8),
        (VclValue::U32(x), VclType::U8) => u8::try_from(*x).ok().map(VclValue::U8),
        _ => None,
    };
    if checked {
        Ok(VclValue::Option {
            elem_ty: to_ty.clone(),
            value: converted.map(Box::new),
        })
    } else {
        converted.ok_or_else(|| KernelError::StuckDomainError {
            op: "int_cast",
            origin: origin.clone(),
        })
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
        let rv = eval_term_mut(env, req, &mut callee_locals, fuel, limit)?;
        if rv != VclValue::Bool(true) {
            return Err(KernelError::PreconditionViolated {
                callee: adef.def.name.clone(),
                origin: origin.clone(),
            });
        }
    }
    eval_term_mut(env, &adef.def.body, &mut callee_locals, fuel, limit)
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
    locals: &mut BTreeMap<VarId, VclValue>,
    fuel: &mut u64,
    limit: u64,
) -> Result<VclValue, KernelError> {
    match op {
        VclContainerOp::ListConcat { lhs, rhs } => {
            let VclValue::List {
                elem_ty,
                items: mut l,
            } = eval_term_mut(env, lhs, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let VclValue::List { items: r, .. } = eval_term_mut(env, rhs, locals, fuel, limit)?
            else {
                unreachable!()
            };
            l.extend(r);
            Ok(VclValue::List { elem_ty, items: l })
        }
        VclContainerOp::ListLen { list } => {
            let VclValue::List { items, .. } = eval_term_mut(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            Ok(VclValue::Int(BigInt::from(items.len())))
        }
        VclContainerOp::ListGet { list, index } => {
            let VclValue::List { elem_ty, items } = eval_term_mut(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let VclValue::Int(idx) = eval_term_mut(env, index, locals, fuel, limit)? else {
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
            let VclValue::List { items, .. } = eval_term_mut(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let ev = eval_term_mut(env, elem, locals, fuel, limit)?;
            Ok(VclValue::Bool(items.contains(&ev)))
        }
        VclContainerOp::ListPush { list, elem } => {
            let VclValue::List { elem_ty, mut items } =
                eval_term_mut(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let ev = eval_term_mut(env, elem, locals, fuel, limit)?;
            items.push(ev);
            Ok(VclValue::List { elem_ty, items })
        }
        VclContainerOp::ListSumInt { list } => {
            let VclValue::List { items, .. } = eval_term_mut(env, list, locals, fuel, limit)?
            else {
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
            let VclValue::Map { entries, .. } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            Ok(VclValue::Int(BigInt::from(entries.len())))
        }
        VclContainerOp::MapContains { map, key } => {
            let VclValue::Map { entries, .. } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term_mut(env, key, locals, fuel, limit)?;
            Ok(VclValue::Bool(entries.contains_key(&kv)))
        }
        VclContainerOp::MapGet { map, key } => {
            let VclValue::Map {
                val_ty, entries, ..
            } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term_mut(env, key, locals, fuel, limit)?;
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
            } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term_mut(env, key, locals, fuel, limit)?;
            let vv = eval_term_mut(env, val, locals, fuel, limit)?;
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
            } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let kv = eval_term_mut(env, key, locals, fuel, limit)?;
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
            } = eval_term_mut(env, map, locals, fuel, limit)?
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
            } = eval_term_mut(env, map, locals, fuel, limit)?
            else {
                unreachable!()
            };
            Ok(VclValue::List {
                elem_ty: val_ty,
                items: entries.values().cloned().collect(),
            })
        }
        VclContainerOp::BytesLen { bytes } => {
            let VclValue::Bytes(bs) = eval_term_mut(env, bytes, locals, fuel, limit)? else {
                unreachable!()
            };
            Ok(VclValue::Int(BigInt::from(bs.len())))
        }
        VclContainerOp::BytesIsEmpty { bytes } => {
            let VclValue::Bytes(bs) = eval_term_mut(env, bytes, locals, fuel, limit)? else {
                unreachable!()
            };
            Ok(VclValue::Bool(bs.is_empty()))
        }
        VclContainerOp::BytesGet { bytes, index } => {
            let VclValue::Bytes(bs) = eval_term_mut(env, bytes, locals, fuel, limit)? else {
                unreachable!()
            };
            let VclValue::Int(idx) = eval_term_mut(env, index, locals, fuel, limit)? else {
                unreachable!()
            };
            let found = if idx.is_negative() {
                None
            } else {
                idx.to_usize().and_then(|i| bs.get(i).copied())
            };
            Ok(VclValue::Option {
                elem_ty: VclType::U8,
                value: found.map(|b| Box::new(VclValue::U8(b))),
            })
        }
        VclContainerOp::BytesSlice { bytes, start, end } => {
            let VclValue::Bytes(bs) = eval_term_mut(env, bytes, locals, fuel, limit)? else {
                unreachable!()
            };
            let VclValue::Int(sv) = eval_term_mut(env, start, locals, fuel, limit)? else {
                unreachable!()
            };
            let VclValue::Int(ev) = eval_term_mut(env, end, locals, fuel, limit)? else {
                unreachable!()
            };
            let sliced = if sv.is_negative() || ev < sv {
                None
            } else {
                match (sv.to_usize(), ev.to_usize()) {
                    (Some(s), Some(e)) if s <= e && e <= bs.len() => Some(bs[s..e].to_vec()),
                    _ => None,
                }
            };
            Ok(VclValue::Option {
                elem_ty: VclType::Bytes,
                value: sliced.map(|v| Box::new(VclValue::Bytes(v))),
            })
        }
        VclContainerOp::BytesToList { bytes } => {
            let VclValue::Bytes(bs) = eval_term_mut(env, bytes, locals, fuel, limit)? else {
                unreachable!()
            };
            Ok(VclValue::List {
                elem_ty: VclType::U8,
                items: bs.into_iter().map(VclValue::U8).collect(),
            })
        }
        VclContainerOp::BytesFromList { list } => {
            let VclValue::List { items, .. } = eval_term_mut(env, list, locals, fuel, limit)?
            else {
                unreachable!()
            };
            let mut bs = Vec::with_capacity(items.len());
            for item in items {
                let VclValue::U8(b) = item else {
                    unreachable!()
                };
                bs.push(b);
            }
            Ok(VclValue::Bytes(bs))
        }
    }
}

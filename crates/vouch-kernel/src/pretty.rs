use std::collections::BTreeMap;

use crate::proof::VclProp;
use crate::types::*;

/// Format an admitted VCL term directly from the kernel's first-order AST (for `audit --show`),
/// using an explicit heap stack so deeply nested `Let`/`Match` chains never overflow the stack.
pub fn format_term(term: &VclTerm, env: &VclEnv, var_names: &BTreeMap<VarId, String>) -> String {
    enum FmtWork<'a> {
        Term(&'a VclTerm),
        Str(&'static str),
        Owned(String),
        BindVar { var: VarId, name: String },
        EnterMatchArm { arm: &'a VclMatchArm },
        RestoreVars(Vec<(VarId, Option<String>)>),
    }

    let def_name = |id: DefId| -> String {
        env.defs
            .iter()
            .find(|d| d.id == id)
            .map(|d| d.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string())
    };

    let mut out = String::new();
    let mut names = var_names.clone();
    let mut work = vec![FmtWork::Term(term)];

    while let Some(item) = work.pop() {
        match item {
            FmtWork::Str(s) => out.push_str(s),
            FmtWork::Owned(s) => out.push_str(&s),
            FmtWork::BindVar { var, name } => {
                names.insert(var, name);
            }
            FmtWork::RestoreVars(saved) => {
                for (vid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(n) => {
                            names.insert(vid, n);
                        }
                        None => {
                            names.remove(&vid);
                        }
                    }
                }
            }
            FmtWork::EnterMatchArm { arm } => {
                let mut saved = Vec::new();
                let pat_str = format_pattern_tracked(&arm.pattern, env, &mut names, &mut saved);
                out.push_str(&pat_str);
                work.push(FmtWork::RestoreVars(saved));
                work.push(FmtWork::Term(&arm.body));
                work.push(FmtWork::Str(" => "));
                if let Some(g) = &arm.guard {
                    work.push(FmtWork::Term(g));
                    work.push(FmtWork::Str(" if "));
                }
            }
            FmtWork::Term(t) => match t {
                VclTerm::Lit { value, .. } => out.push_str(&value.to_string()),
                VclTerm::Var { id, .. } => {
                    if let Some(n) = names.get(id) {
                        out.push_str(n);
                    } else {
                        out.push_str(&format!("v${}", id.0));
                    }
                }
                VclTerm::Let {
                    var, ty, val, body, ..
                } => {
                    let name = names
                        .get(var)
                        .cloned()
                        .unwrap_or_else(|| format!("v${}", var.0));
                    let prev = names.get(var).cloned();
                    out.push_str(&format!("(let {name}: {ty} = "));
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::RestoreVars(vec![(*var, prev)]));
                    work.push(FmtWork::Term(body));
                    work.push(FmtWork::BindVar {
                        var: *var,
                        name: name.clone(),
                    });
                    work.push(FmtWork::Str(" in "));
                    work.push(FmtWork::Term(val));
                }
                VclTerm::Unary { op, expr, .. } => {
                    let sym = match op {
                        VclUnaryOp::Neg => "(-",
                        VclUnaryOp::Not => "(!",
                    };
                    out.push_str(sym);
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(expr));
                }
                VclTerm::Binary { op, lhs, rhs, .. } => {
                    let sym = match op {
                        VclBinOp::Add => " + ",
                        VclBinOp::Sub => " - ",
                        VclBinOp::Mul => " * ",
                        VclBinOp::Div => " / ",
                        VclBinOp::Mod => " % ",
                        VclBinOp::Eq => " == ",
                        VclBinOp::Ne => " != ",
                        VclBinOp::Lt => " < ",
                        VclBinOp::Le => " <= ",
                        VclBinOp::Gt => " > ",
                        VclBinOp::Ge => " >= ",
                    };
                    out.push('(');
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(rhs));
                    work.push(FmtWork::Str(sym));
                    work.push(FmtWork::Term(lhs));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    out.push_str("(if ");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(else_branch));
                    work.push(FmtWork::Str(" else "));
                    work.push(FmtWork::Term(then_branch));
                    work.push(FmtWork::Str(" then "));
                    work.push(FmtWork::Term(cond));
                }
                VclTerm::Call { callee, args, .. } => {
                    out.push_str(&def_name(*callee));
                    out.push('(');
                    work.push(FmtWork::Str(")"));
                    for (idx, a) in args.iter().enumerate().rev() {
                        work.push(FmtWork::Term(a));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                }
                VclTerm::TupleLit { items, .. } => {
                    out.push('(');
                    work.push(FmtWork::Str(")"));
                    for (idx, i) in items.iter().enumerate().rev() {
                        work.push(FmtWork::Term(i));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                }
                VclTerm::TupleProj { tuple, index, .. } => {
                    work.push(FmtWork::Owned(format!(".{index}")));
                    work.push(FmtWork::Term(tuple));
                }
                VclTerm::SomeLit { value, .. } => {
                    out.push_str("Some(");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(value));
                }
                VclTerm::NoneLit { .. } => out.push_str("None"),
                VclTerm::ListLit { items, .. } => {
                    out.push('[');
                    work.push(FmtWork::Str("]"));
                    for (idx, i) in items.iter().enumerate().rev() {
                        work.push(FmtWork::Term(i));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                }
                VclTerm::ListCons { head, tail, .. } => {
                    out.push_str("cons(");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(tail));
                    work.push(FmtWork::Str(", "));
                    work.push(FmtWork::Term(head));
                }
                VclTerm::MapLit { entries, .. } => {
                    out.push_str("Map{");
                    work.push(FmtWork::Str("}"));
                    for (idx, (k, v)) in entries.iter().enumerate().rev() {
                        work.push(FmtWork::Term(v));
                        work.push(FmtWork::Str(": "));
                        work.push(FmtWork::Term(k));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                }
                VclTerm::StructLit { id, fields, .. } => {
                    let sname = env
                        .structs
                        .iter()
                        .find(|s| s.id == *id)
                        .map(|s| s.name.as_str())
                        .unwrap_or("Struct");
                    out.push_str(sname);
                    out.push('(');
                    work.push(FmtWork::Str(")"));
                    for (idx, f) in fields.iter().enumerate().rev() {
                        work.push(FmtWork::Term(f));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                }
                VclTerm::FieldProj {
                    base, field_idx, ..
                } => {
                    work.push(FmtWork::Owned(format!(".#{field_idx}")));
                    work.push(FmtWork::Term(base));
                }
                VclTerm::EnumLit {
                    id,
                    variant_idx,
                    payload,
                    ..
                } => {
                    let label = env
                        .enums
                        .iter()
                        .find(|e| e.id == *id)
                        .and_then(|e| {
                            e.variants
                                .get(*variant_idx)
                                .map(|(vn, _)| format!("{}::{vn}", e.name))
                        })
                        .unwrap_or_else(|| format!("Enum#{}::{variant_idx}", id.0));
                    out.push_str(&label);
                    if let Some(p) = payload {
                        out.push('(');
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(p));
                    }
                }
                VclTerm::StepContinue { state, .. } => {
                    out.push_str("Continue(");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(state));
                }
                VclTerm::StepReturn { value, .. } => {
                    out.push_str("Return(");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(value));
                }
                VclTerm::Match {
                    scrutinee, arms, ..
                } => {
                    out.push_str("(match ");
                    work.push(FmtWork::Str(" })"));
                    for (idx, arm) in arms.iter().enumerate().rev() {
                        work.push(FmtWork::EnterMatchArm { arm });
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                    work.push(FmtWork::Str(" { "));
                    work.push(FmtWork::Term(scrutinee));
                }
                VclTerm::Container { op, .. } => match op {
                    VclContainerOp::ListConcat { lhs, rhs } => {
                        out.push('(');
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(rhs));
                        work.push(FmtWork::Str(" ++ "));
                        work.push(FmtWork::Term(lhs));
                    }
                    VclContainerOp::ListLen { list } => {
                        out.push_str("list_len(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(list));
                    }
                    VclContainerOp::ListGet { list, index } => {
                        out.push_str("list_get(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(index));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(list));
                    }
                    VclContainerOp::ListContains { list, elem } => {
                        out.push_str("list_contains(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(elem));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(list));
                    }
                    VclContainerOp::ListPush { list, elem } => {
                        out.push_str("list_push(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(elem));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(list));
                    }
                    VclContainerOp::ListSumInt { list } => {
                        out.push_str("list_sum(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(list));
                    }
                    VclContainerOp::MapLen { map } => {
                        out.push_str("map_len(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapContains { map, key } => {
                        out.push_str("map_contains(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(key));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapGet { map, key } => {
                        out.push_str("map_get(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(key));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapSet { map, key, val } => {
                        out.push_str("map_set(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(val));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(key));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapRemove { map, key } => {
                        out.push_str("map_remove(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(key));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapKeys { map } => {
                        out.push_str("map_keys(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::MapValues { map } => {
                        out.push_str("map_values_list(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(map));
                    }
                    VclContainerOp::BytesLen { bytes } => {
                        out.push_str("bytes_len(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(bytes));
                    }
                    VclContainerOp::BytesIsEmpty { bytes } => {
                        out.push_str("bytes_is_empty(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(bytes));
                    }
                    VclContainerOp::BytesGet { bytes, index } => {
                        out.push_str("bytes_get(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(index));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(bytes));
                    }
                    VclContainerOp::BytesSlice { bytes, start, end } => {
                        out.push_str("bytes_slice(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(end));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(start));
                        work.push(FmtWork::Str(", "));
                        work.push(FmtWork::Term(bytes));
                    }
                    VclContainerOp::BytesToList { bytes } => {
                        out.push_str("bytes_to_list(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(bytes));
                    }
                    VclContainerOp::BytesFromList { list } => {
                        out.push_str("bytes_from_list(");
                        work.push(FmtWork::Str(")"));
                        work.push(FmtWork::Term(list));
                    }
                },
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                }
                | VclTerm::ListFold {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    let fname = if matches!(t, VclTerm::FoldUntil { .. }) {
                        "fold_until("
                    } else {
                        "fold("
                    };
                    out.push_str(fname);
                    work.push(FmtWork::Str("])"));
                    for (idx, a) in env_args.iter().enumerate().rev() {
                        work.push(FmtWork::Term(a));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                    work.push(FmtWork::Owned(format!(", {}, [", def_name(*step_def))));
                    work.push(FmtWork::Term(init));
                    work.push(FmtWork::Str(", "));
                    work.push(FmtWork::Term(coll));
                }
                VclTerm::ListMap {
                    list,
                    map_def,
                    env_args,
                    ..
                }
                | VclTerm::ListFilter {
                    list,
                    pred_def: map_def,
                    env_args,
                    ..
                }
                | VclTerm::MapMapValues {
                    map: list,
                    map_def,
                    env_args,
                    ..
                } => {
                    let fname = match t {
                        VclTerm::ListMap { .. } => "list_map(",
                        VclTerm::ListFilter { .. } => "list_filter(",
                        VclTerm::MapMapValues { .. } => "map_values(",
                        _ => unreachable!(),
                    };
                    out.push_str(fname);
                    work.push(FmtWork::Str("])"));
                    for (idx, a) in env_args.iter().enumerate().rev() {
                        work.push(FmtWork::Term(a));
                        if idx > 0 {
                            work.push(FmtWork::Str(", "));
                        }
                    }
                    work.push(FmtWork::Owned(format!(", {}, [", def_name(*map_def))));
                    work.push(FmtWork::Term(list));
                }
                VclTerm::CheckedCheck {
                    inner_ty,
                    pred,
                    expr,
                    ..
                } => {
                    out.push_str(&format!("checked_check<{inner_ty}, {}>(", def_name(*pred)));
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(expr));
                }
                VclTerm::CheckedFromProved {
                    inner_ty,
                    pred,
                    expr,
                    ..
                } => {
                    out.push_str(&format!(
                        "checked_from_proved<{inner_ty}, {}>(",
                        def_name(*pred)
                    ));
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(expr));
                }
                VclTerm::CheckedValue { expr, .. } => {
                    out.push_str("checked_value(");
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(expr));
                }
                VclTerm::IntCast {
                    expr,
                    from_ty,
                    to_ty,
                    checked,
                    ..
                } => {
                    let prefix = if *checked { "try_to" } else { "to" };
                    let suffix = match to_ty {
                        VclType::Int => "int",
                        _ => &to_ty.to_string(),
                    };
                    out.push_str(&format!("{from_ty}::{prefix}_{suffix}("));
                    work.push(FmtWork::Str(")"));
                    work.push(FmtWork::Term(expr));
                }
            },
        }
    }
    out
}

fn format_pattern_tracked(
    pat: &VclPattern,
    env: &VclEnv,
    var_names: &mut BTreeMap<VarId, String>,
    saved: &mut Vec<(VarId, Option<String>)>,
) -> String {
    match pat {
        VclPattern::Wildcard => "_".to_string(),
        VclPattern::Bind(vid) => {
            if let Some(existing) = var_names.get(vid) {
                existing.clone()
            } else {
                let name = format!("p${}", vid.0);
                let prev = var_names.insert(*vid, name.clone());
                saved.push((*vid, prev));
                name
            }
        }
        VclPattern::Lit(v) => v.to_string(),
        VclPattern::Tuple(ps) => {
            let s: Vec<String> = ps
                .iter()
                .map(|p| format_pattern_tracked(p, env, var_names, saved))
                .collect();
            format!("({})", s.join(", "))
        }
        VclPattern::OptionSome(p) => {
            format!("Some({})", format_pattern_tracked(p, env, var_names, saved))
        }
        VclPattern::OptionNone => "None".to_string(),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            let label = env
                .enums
                .iter()
                .find(|e| e.id == *enum_id)
                .and_then(|e| {
                    e.variants
                        .get(*variant_idx)
                        .map(|(vn, _)| format!("{}::{vn}", e.name))
                })
                .unwrap_or_else(|| format!("Enum#{}::{variant_idx}", enum_id.0));
            if let Some(p) = payload {
                format!(
                    "{label}({})",
                    format_pattern_tracked(p, env, var_names, saved)
                )
            } else {
                label
            }
        }
        VclPattern::StepContinue(p) => format!(
            "Continue({})",
            format_pattern_tracked(p, env, var_names, saved)
        ),
        VclPattern::StepReturn(p) => format!(
            "Return({})",
            format_pattern_tracked(p, env, var_names, saved)
        ),
    }
}

pub fn format_def(def: &VclDef, env: &VclEnv) -> String {
    let mut var_names = BTreeMap::new();
    let mut params_rendered = Vec::new();
    for (vid, name, ty) in &def.params {
        var_names.insert(*vid, name.clone());
        params_rendered.push(format!("{name}: {ty}"));
    }
    let req_str = def
        .requires
        .as_ref()
        .map(|r| format!(" requires {}", format_term(r, env, &var_names)))
        .unwrap_or_default();
    format!(
        "def {}({}) -> {}{} := {}",
        def.name,
        params_rendered.join(", "),
        def.ret_ty,
        req_str,
        format_term(&def.body, env, &var_names)
    )
}

/// Format a first-order VCL proposition for audit diagnostics.
pub fn format_prop(prop: &VclProp, env: &VclEnv, var_names: &BTreeMap<VarId, String>) -> String {
    match prop {
        VclProp::Eq(lhs, rhs) => format!(
            "({} == {})",
            format_term(lhs, env, var_names),
            format_term(rhs, env, var_names)
        ),
        VclProp::BoolTrue(t) => format_term(t, env, var_names),
        VclProp::Not(p) => format!("(!{})", format_prop(p, env, var_names)),
        VclProp::And(a, b) => format!(
            "({} && {})",
            format_prop(a, env, var_names),
            format_prop(b, env, var_names)
        ),
        VclProp::Implies(a, b) => format!(
            "({} ==> {})",
            format_prop(a, env, var_names),
            format_prop(b, env, var_names)
        ),
        VclProp::Forall { var, ty, body } => {
            let name = var_names
                .get(var)
                .cloned()
                .unwrap_or_else(|| format!("v${}", var.0));
            let mut inner = var_names.clone();
            inner.insert(*var, name.clone());
            format!("(forall {name}: {ty}. {})", format_prop(body, env, &inner))
        }
    }
}

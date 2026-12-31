use std::collections::BTreeMap;

use crate::proof::VclProp;
use crate::types::*;

/// Format an admitted VCL term directly from the kernel's first-order AST (for `audit --show`).
pub fn format_term(term: &VclTerm, env: &VclEnv, var_names: &BTreeMap<VarId, String>) -> String {
    let def_name = |id: DefId| -> &str {
        env.defs
            .iter()
            .find(|d| d.id == id)
            .map(|d| d.name.as_str())
            .unwrap_or("<unknown>")
    };

    match term {
        VclTerm::Lit { value, .. } => value.to_string(),
        VclTerm::Var { id, .. } => var_names
            .get(id)
            .cloned()
            .unwrap_or_else(|| format!("v${}", id.0)),
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            let name = var_names
                .get(var)
                .cloned()
                .unwrap_or_else(|| format!("v${}", var.0));
            let mut inner = var_names.clone();
            inner.insert(*var, name.clone());
            format!(
                "(let {name}: {ty} = {} in {})",
                format_term(val, env, var_names),
                format_term(body, env, &inner)
            )
        }
        VclTerm::Unary { op, expr, .. } => {
            let sym = match op {
                VclUnaryOp::Neg => "-",
                VclUnaryOp::Not => "!",
            };
            format!("({sym}{})", format_term(expr, env, var_names))
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            let sym = match op {
                VclBinOp::Add => "+",
                VclBinOp::Sub => "-",
                VclBinOp::Mul => "*",
                VclBinOp::Div => "/",
                VclBinOp::Mod => "%",
                VclBinOp::Eq => "==",
                VclBinOp::Ne => "!=",
                VclBinOp::Lt => "<",
                VclBinOp::Le => "<=",
                VclBinOp::Gt => ">",
                VclBinOp::Ge => ">=",
            };
            format!(
                "({} {sym} {})",
                format_term(lhs, env, var_names),
                format_term(rhs, env, var_names)
            )
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => format!(
            "(if {} then {} else {})",
            format_term(cond, env, var_names),
            format_term(then_branch, env, var_names),
            format_term(else_branch, env, var_names)
        ),
        VclTerm::Call { callee, args, .. } => {
            let rendered: Vec<String> = args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!("{}({})", def_name(*callee), rendered.join(", "))
        }
        VclTerm::TupleLit { items, .. } => {
            let s: Vec<String> = items
                .iter()
                .map(|i| format_term(i, env, var_names))
                .collect();
            format!("({})", s.join(", "))
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            format!("{}.{}", format_term(tuple, env, var_names), index)
        }
        VclTerm::SomeLit { value, .. } => {
            format!("Some({})", format_term(value, env, var_names))
        }
        VclTerm::NoneLit { .. } => "None".to_string(),
        VclTerm::ListLit { items, .. } => {
            let s: Vec<String> = items
                .iter()
                .map(|i| format_term(i, env, var_names))
                .collect();
            format!("[{}]", s.join(", "))
        }
        VclTerm::ListCons { head, tail, .. } => format!(
            "cons({}, {})",
            format_term(head, env, var_names),
            format_term(tail, env, var_names)
        ),
        VclTerm::MapLit { entries, .. } => {
            let s: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        format_term(k, env, var_names),
                        format_term(v, env, var_names)
                    )
                })
                .collect();
            format!("Map{{{}}}", s.join(", "))
        }
        VclTerm::StructLit { id, fields, .. } => {
            let sname = env
                .structs
                .iter()
                .find(|s| s.id == *id)
                .map(|s| s.name.as_str())
                .unwrap_or("Struct");
            let fs: Vec<String> = fields
                .iter()
                .map(|f| format_term(f, env, var_names))
                .collect();
            format!("{sname}({})", fs.join(", "))
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => format!("{}.#{field_idx}", format_term(base, env, var_names)),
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
            if let Some(p) = payload {
                format!("{label}({})", format_term(p, env, var_names))
            } else {
                label
            }
        }
        VclTerm::StepContinue { state, .. } => {
            format!("Continue({})", format_term(state, env, var_names))
        }
        VclTerm::StepReturn { value, .. } => {
            format!("Return({})", format_term(value, env, var_names))
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            let mut rendered_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut arm_vars = var_names.clone();
                let pat_str = format_pattern(&arm.pattern, env, &mut arm_vars);
                let g_str = arm
                    .guard
                    .as_ref()
                    .map(|g| format!(" if {}", format_term(g, env, &arm_vars)))
                    .unwrap_or_default();
                rendered_arms.push(format!(
                    "{pat_str}{g_str} => {}",
                    format_term(&arm.body, env, &arm_vars)
                ));
            }
            format!(
                "(match {} {{ {} }})",
                format_term(scrutinee, env, var_names),
                rendered_arms.join(", ")
            )
        }
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, rhs } => format!(
                "({} ++ {})",
                format_term(lhs, env, var_names),
                format_term(rhs, env, var_names)
            ),
            VclContainerOp::ListLen { list } => {
                format!("list_len({})", format_term(list, env, var_names))
            }
            VclContainerOp::ListGet { list, index } => format!(
                "list_get({}, {})",
                format_term(list, env, var_names),
                format_term(index, env, var_names)
            ),
            VclContainerOp::ListContains { list, elem } => format!(
                "list_contains({}, {})",
                format_term(list, env, var_names),
                format_term(elem, env, var_names)
            ),
            VclContainerOp::ListPush { list, elem } => format!(
                "list_push({}, {})",
                format_term(list, env, var_names),
                format_term(elem, env, var_names)
            ),
            VclContainerOp::ListSumInt { list } => {
                format!("list_sum({})", format_term(list, env, var_names))
            }
            VclContainerOp::MapLen { map } => {
                format!("map_len({})", format_term(map, env, var_names))
            }
            VclContainerOp::MapContains { map, key } => format!(
                "map_contains({}, {})",
                format_term(map, env, var_names),
                format_term(key, env, var_names)
            ),
            VclContainerOp::MapGet { map, key } => format!(
                "map_get({}, {})",
                format_term(map, env, var_names),
                format_term(key, env, var_names)
            ),
            VclContainerOp::MapSet { map, key, val } => format!(
                "map_set({}, {}, {})",
                format_term(map, env, var_names),
                format_term(key, env, var_names),
                format_term(val, env, var_names)
            ),
            VclContainerOp::MapRemove { map, key } => format!(
                "map_remove({}, {})",
                format_term(map, env, var_names),
                format_term(key, env, var_names)
            ),
            VclContainerOp::MapKeys { map } => {
                format!("map_keys({})", format_term(map, env, var_names))
            }
            VclContainerOp::MapValues { map } => {
                format!("map_values_list({})", format_term(map, env, var_names))
            }
        },
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            let env_s: Vec<String> = env_args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!(
                "fold_until({}, {}, {}, [{}])",
                format_term(coll, env, var_names),
                format_term(init, env, var_names),
                def_name(*step_def),
                env_s.join(", ")
            )
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            let env_s: Vec<String> = env_args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!(
                "fold({}, {}, {}, [{}])",
                format_term(coll, env, var_names),
                format_term(init, env, var_names),
                def_name(*step_def),
                env_s.join(", ")
            )
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            ..
        } => {
            let env_s: Vec<String> = env_args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!(
                "list_map({}, {}, [{}])",
                format_term(list, env, var_names),
                def_name(*map_def),
                env_s.join(", ")
            )
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            ..
        } => {
            let env_s: Vec<String> = env_args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!(
                "list_filter({}, {}, [{}])",
                format_term(list, env, var_names),
                def_name(*pred_def),
                env_s.join(", ")
            )
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            let env_s: Vec<String> = env_args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!(
                "map_values({}, {}, [{}])",
                format_term(map, env, var_names),
                def_name(*map_def),
                env_s.join(", ")
            )
        }
    }
}

fn format_pattern(
    pat: &VclPattern,
    env: &VclEnv,
    var_names: &mut BTreeMap<VarId, String>,
) -> String {
    match pat {
        VclPattern::Wildcard => "_".to_string(),
        VclPattern::Bind(vid) => var_names
            .entry(*vid)
            .or_insert_with(|| format!("p${}", vid.0))
            .clone(),
        VclPattern::Lit(v) => v.to_string(),
        VclPattern::Tuple(ps) => {
            let s: Vec<String> = ps
                .iter()
                .map(|p| format_pattern(p, env, var_names))
                .collect();
            format!("({})", s.join(", "))
        }
        VclPattern::OptionSome(p) => format!("Some({})", format_pattern(p, env, var_names)),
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
                format!("{label}({})", format_pattern(p, env, var_names))
            } else {
                label
            }
        }
        VclPattern::StepContinue(p) => format!("Continue({})", format_pattern(p, env, var_names)),
        VclPattern::StepReturn(p) => format!("Return({})", format_pattern(p, env, var_names)),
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

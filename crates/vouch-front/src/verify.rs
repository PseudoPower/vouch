//! Validate the call edges introduced by runtime policies after all bodies resolve.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::sema::{
    CallTarget, FnId, FnRole, TypedContainerOp, TypedExpr, TypedExprKind, TypedProgram, TypedStmt,
};
use crate::span::{DiagCode, Diagnostic, SourceMap, Span};

/// Use the closest project directory so that paths such as /work/src/repo/specs/a.vch
/// are classified by the inner specs directory.
fn source_layer(sources: Option<&SourceMap>, span: Span) -> Option<&str> {
    let file = sources?.file(span.file_id)?;
    Path::new(&file.name)
        .parent()?
        .components()
        .rev()
        .filter_map(|part| part.as_os_str().to_str())
        .find(|part| matches!(*part, "specs" | "src" | "verify"))
}

pub(crate) fn check_dependencies(
    program: &TypedProgram,
    references: &BTreeMap<FnId, (Span, Span)>,
    sources: Option<&SourceMap>,
) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    let functions: BTreeMap<_, _> = program.functions.iter().map(|f| (f.id, f)).collect();
    let mut edges = BTreeMap::new();
    for f in &program.functions {
        let mut calls = Vec::new();
        collect_fn_callees(&f.body, &mut calls);
        for req in &f.requires {
            collect_fn_callees(req, &mut calls);
        }
        if let Some(via) = &f.via {
            for arm in &via.arms {
                if let Some(guard) = &arm.guard {
                    collect_fn_callees(guard, &mut calls);
                }
                collect_fn_callees(&arm.body, &mut calls);
            }
        }
        if let Some(p) = &f.verify_policy {
            calls.extend([p.witness_fn, p.fallback_fn]);
        }
        edges.insert(f.id, calls);
    }

    for (&id, &(w_span, fb_span)) in references {
        let candidate = functions[&id];
        let Some(policy) = &candidate.verify_policy else {
            continue;
        };
        let checker = functions[&policy.witness_fn];
        // A total function with requires is total only on its declared domain.
        // The candidate may supply any result, even one violating its contract.
        let inherited_requires = matches!(checker.role, FnRole::Candidate(cid)
            if program.contracts.iter().any(|c| c.id == cid && !c.requires.is_empty()));
        if !checker.requires.is_empty() || inherited_requires {
            errors.push(Diagnostic::new(
                DiagCode::E0216InvalidVerifyAttr,
                format!(
                    "witness '{}' must accept every candidate output without a requires clause",
                    checker.name
                ),
                Some(w_span),
            ));
        }
        let in_specs = source_layer(sources, candidate.span) == Some("specs");
        for (root, span, is_witness) in [
            (policy.witness_fn, w_span, true),
            (policy.fallback_fn, fb_span, false),
        ] {
            let mut work = vec![root];
            let mut seen = BTreeSet::new();
            while let Some(next) = work.pop() {
                if !seen.insert(next) {
                    continue;
                }
                // An ill-typed body may already have emitted a diagnostic and been omitted.
                let Some(f) = functions.get(&next) else {
                    continue;
                };
                if next == id {
                    errors.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!(
                            "cyclic @verify policy on '{}' through '{}'",
                            candidate.name, functions[&root].name
                        ),
                        Some(policy.span),
                    ));
                    break;
                }
                // VCL proves the raw definition. A runtime wrapper may replace its result.
                if is_witness && f.verify_policy.is_some() {
                    errors.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!("witness '{}' depends on wrapped function '{}', whose runtime result can differ from its raw definition", checker.name, f.name),
                        Some(span),
                    ));
                    break;
                }
                if in_specs && matches!(source_layer(sources, f.span), Some("src" | "verify")) {
                    errors.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!(
                            "an @verify policy in specs/ cannot depend on '{}' in src/ or verify/",
                            f.name
                        ),
                        Some(span),
                    ));
                    break;
                }
                work.extend(&edges[&next]);
            }
        }
    }
    errors
}

/// Collect direct function calls, including calls inside callback bodies.
/// Shared with VCL lowering to keep dependency traversal consistent.
pub fn collect_fn_callees(expr: &TypedExpr, out: &mut Vec<FnId>) {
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
                collect_fn_callees(&a.expr, out);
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
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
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

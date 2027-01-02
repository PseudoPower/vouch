//! Validate the call and type-predicate edges introduced by runtime policies and `Checked<T, P>`
//! after all bodies resolve.
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::ast::{EnumId, StructId, ValType};
use crate::sema::{
    CallTarget, FnId, FnRole, TypedContainerOp, TypedEnumDecl, TypedExpr, TypedExprKind,
    TypedPattern, TypedProgram, TypedStmt, TypedStructDecl,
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

/// Build the full function dependency graph for `program`, including direct calls, closure calls,
/// `@verify` witness/fallback edges, and `Checked<T, P>` predicates (transitively through
/// `Struct` and `Enum` declarations).
pub(crate) fn build_program_fn_edges(program: &TypedProgram) -> BTreeMap<FnId, Vec<FnId>> {
    let mut edges = BTreeMap::new();
    for f in &program.functions {
        let mut calls = Vec::new();
        for p in &f.params {
            collect_type_predicates_with_decls(&p.ty, &program.structs, &program.enums, &mut calls);
        }
        collect_type_predicates_with_decls(&f.ret_ty, &program.structs, &program.enums, &mut calls);
        collect_expr_callees_with_decls(&f.body, &program.structs, &program.enums, &mut calls);
        for req in &f.requires {
            collect_expr_callees_with_decls(req, &program.structs, &program.enums, &mut calls);
        }
        if let Some(via) = &f.via {
            for arm in &via.arms {
                collect_pattern_predicates_with_decls(
                    &arm.pattern,
                    &program.structs,
                    &program.enums,
                    &mut calls,
                );
                if let Some(guard) = &arm.guard {
                    collect_expr_callees_with_decls(
                        guard,
                        &program.structs,
                        &program.enums,
                        &mut calls,
                    );
                }
                collect_expr_callees_with_decls(
                    &arm.body,
                    &program.structs,
                    &program.enums,
                    &mut calls,
                );
            }
        }
        if let Some(p) = &f.verify_policy {
            calls.extend([p.witness_fn, p.fallback_fn]);
        }
        edges.insert(f.id, calls);
    }
    edges
}

pub(crate) fn check_dependencies(
    program: &TypedProgram,
    references: &BTreeMap<FnId, (Span, Span)>,
    sources: Option<&SourceMap>,
) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    let functions: BTreeMap<_, _> = program.functions.iter().map(|f| (f.id, f)).collect();
    let edges = build_program_fn_edges(program);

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
                        format!(
                            "witness '{}' depends on wrapped function '{}', whose runtime result can differ from its raw definition",
                            checker.name, f.name
                        ),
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
                if let Some(next_edges) = edges.get(&next) {
                    work.extend(next_edges);
                }
            }
        }
    }
    errors
}

/// Collect `Checked<T, P>` predicate `FnId`s directly reachable inside `ty`
/// (recursing into `Checked`, `Tuple`, `Option`, `List`, and `Map`).
pub fn collect_type_predicates(ty: &ValType, out: &mut Vec<FnId>) {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::I64
        | ValType::U64
        | ValType::U32
        | ValType::U8
        | ValType::Bytes
        | ValType::Struct(_, _)
        | ValType::Enum(_, _) => {}
        ValType::Tuple(ts) => {
            for t in ts {
                collect_type_predicates(t, out);
            }
        }
        ValType::Option(inner) | ValType::List(inner) => {
            collect_type_predicates(inner, out);
        }
        ValType::Map(k, v) => {
            collect_type_predicates(k, out);
            collect_type_predicates(v, out);
        }
        ValType::Checked { inner, pred_id, .. } => {
            out.push(*pred_id);
            collect_type_predicates(inner, out);
        }
    }
}

/// Collect `Checked<T, P>` predicate `FnId`s inside `ty`, transitively traversing
/// `Struct` fields and `Enum` variant payloads.
pub fn collect_type_predicates_with_decls(
    ty: &ValType,
    structs: &[TypedStructDecl],
    enums: &[TypedEnumDecl],
    out: &mut Vec<FnId>,
) {
    let mut visited_structs = BTreeSet::new();
    let mut visited_enums = BTreeSet::new();
    collect_type_predicates_deep_inner(
        ty,
        structs,
        enums,
        &mut visited_structs,
        &mut visited_enums,
        out,
    );
}

fn collect_type_predicates_deep_inner(
    ty: &ValType,
    structs: &[TypedStructDecl],
    enums: &[TypedEnumDecl],
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    out: &mut Vec<FnId>,
) {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::I64
        | ValType::U64
        | ValType::U32
        | ValType::U8
        | ValType::Bytes => {}
        ValType::Tuple(ts) => {
            for t in ts {
                collect_type_predicates_deep_inner(
                    t,
                    structs,
                    enums,
                    visited_structs,
                    visited_enums,
                    out,
                );
            }
        }
        ValType::Option(inner) | ValType::List(inner) => {
            collect_type_predicates_deep_inner(
                inner,
                structs,
                enums,
                visited_structs,
                visited_enums,
                out,
            );
        }
        ValType::Map(k, v) => {
            collect_type_predicates_deep_inner(
                k,
                structs,
                enums,
                visited_structs,
                visited_enums,
                out,
            );
            collect_type_predicates_deep_inner(
                v,
                structs,
                enums,
                visited_structs,
                visited_enums,
                out,
            );
        }
        ValType::Checked { inner, pred_id, .. } => {
            out.push(*pred_id);
            collect_type_predicates_deep_inner(
                inner,
                structs,
                enums,
                visited_structs,
                visited_enums,
                out,
            );
        }
        ValType::Struct(sid, _) => {
            if visited_structs.insert(*sid)
                && let Some(s) = structs.iter().find(|s| s.id == *sid)
            {
                for (_, fty) in &s.fields {
                    collect_type_predicates_deep_inner(
                        fty,
                        structs,
                        enums,
                        visited_structs,
                        visited_enums,
                        out,
                    );
                }
            }
        }
        ValType::Enum(eid, _) => {
            if visited_enums.insert(*eid)
                && let Some(e) = enums.iter().find(|e| e.id == *eid)
            {
                for (_, pty) in &e.variants {
                    if let Some(t) = pty {
                        collect_type_predicates_deep_inner(
                            t,
                            structs,
                            enums,
                            visited_structs,
                            visited_enums,
                            out,
                        );
                    }
                }
            }
        }
    }
}

/// Collect direct function calls and `Checked<T, P>` predicates referenced in `expr`,
/// including inside callback bodies, local bindings, patterns, and type annotations.
/// Shared with VCL lowering to keep dependency traversal consistent.
pub fn collect_fn_callees(expr: &TypedExpr, out: &mut Vec<FnId>) {
    collect_expr_callees_with_decls(expr, &[], &[], out);
}

fn collect_expr_callees_with_decls(
    expr: &TypedExpr,
    structs: &[TypedStructDecl],
    enums: &[TypedEnumDecl],
    out: &mut Vec<FnId>,
) {
    if let Some(ty) = &expr.ty {
        collect_type_predicates_with_decls(ty, structs, enums, out);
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
        TypedExprKind::OptionNone { elem_ty } => {
            collect_type_predicates_with_decls(elem_ty, structs, enums, out);
        }
        TypedExprKind::OptionSome { elem_ty, value } => {
            collect_type_predicates_with_decls(elem_ty, structs, enums, out);
            collect_expr_callees_with_decls(value, structs, enums, out);
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            collect_type_predicates_with_decls(elem_ty, structs, enums, out);
            for x in items {
                collect_expr_callees_with_decls(x, structs, enums, out);
            }
        }
        TypedExprKind::TupleLit(xs) | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_expr_callees_with_decls(x, structs, enums, out);
            }
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_type_predicates_with_decls(key_ty, structs, enums, out);
            collect_type_predicates_with_decls(val_ty, structs, enums, out);
            for (k, v) in entries {
                collect_expr_callees_with_decls(k, structs, enums, out);
                collect_expr_callees_with_decls(v, structs, enums, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_expr_callees_with_decls(inner, structs, enums, out);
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
            collect_type_predicates_with_decls(inner_ty, structs, enums, out);
            collect_expr_callees_with_decls(inner, structs, enums, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_expr_callees_with_decls(p, structs, enums, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_callees_with_decls(lhs, structs, enums, out);
            collect_expr_callees_with_decls(rhs, structs, enums, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_callees_with_decls(cond, structs, enums, out);
            collect_expr_callees_with_decls(then_branch, structs, enums, out);
            if let Some(eb) = else_branch {
                collect_expr_callees_with_decls(eb, structs, enums, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_expr_callees_with_decls(scrutinee, structs, enums, out);
            for a in arms {
                collect_pattern_predicates_with_decls(&a.pattern, structs, enums, out);
                if let Some(g) = &a.guard {
                    collect_expr_callees_with_decls(g, structs, enums, out);
                }
                collect_expr_callees_with_decls(&a.body, structs, enums, out);
            }
        }
        TypedExprKind::Call { target, args, .. } => {
            if let CallTarget::Function(fid) = target {
                out.push(*fid);
            }
            for a in args {
                collect_expr_callees_with_decls(&a.expr, structs, enums, out);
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
            | TypedContainerOp::MapValues(a) => {
                collect_expr_callees_with_decls(a, structs, enums, out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_expr_callees_with_decls(a, structs, enums, out);
                collect_expr_callees_with_decls(b, structs, enums, out);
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
                collect_expr_callees_with_decls(a, structs, enums, out);
                collect_expr_callees_with_decls(b, structs, enums, out);
                collect_expr_callees_with_decls(c, structs, enums, out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_type_predicates_with_decls(&param.ty, structs, enums, out);
                collect_expr_callees_with_decls(list, structs, enums, out);
                collect_expr_callees_with_decls(body, structs, enums, out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_type_predicates_with_decls(&acc_param.ty, structs, enums, out);
                collect_type_predicates_with_decls(&elem_param.ty, structs, enums, out);
                collect_expr_callees_with_decls(list, structs, enums, out);
                collect_expr_callees_with_decls(init, structs, enums, out);
                collect_expr_callees_with_decls(body, structs, enums, out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_type_predicates_with_decls(&key_param.ty, structs, enums, out);
                collect_type_predicates_with_decls(&val_param.ty, structs, enums, out);
                collect_expr_callees_with_decls(map, structs, enums, out);
                collect_expr_callees_with_decls(body, structs, enums, out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            elem_ty,
            coll,
            body,
            ..
        } => {
            collect_type_predicates_with_decls(elem_ty, structs, enums, out);
            collect_pattern_predicates_with_decls(pattern, structs, enums, out);
            collect_expr_callees_with_decls(coll, structs, enums, out);
            collect_expr_callees_with_decls(body, structs, enums, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_stmts_callees_with_decls(stmts, structs, enums, out);
            if let Some(t) = tail {
                collect_expr_callees_with_decls(t, structs, enums, out);
            }
        }
    }
}

fn collect_stmts_callees_with_decls(
    stmts: &[TypedStmt],
    structs: &[TypedStructDecl],
    enums: &[TypedEnumDecl],
    out: &mut Vec<FnId>,
) {
    for s in stmts {
        match s {
            TypedStmt::Let { ty, value, .. } => {
                collect_type_predicates_with_decls(ty, structs, enums, out);
                collect_expr_callees_with_decls(value, structs, enums, out);
            }
            TypedStmt::Assign { value, .. } => {
                collect_expr_callees_with_decls(value, structs, enums, out);
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                ..
            } => {
                collect_type_predicates_with_decls(elem_ty, structs, enums, out);
                collect_pattern_predicates_with_decls(pattern, structs, enums, out);
                collect_expr_callees_with_decls(iter, structs, enums, out);
                collect_stmts_callees_with_decls(body, structs, enums, out);
            }
            TypedStmt::Expr { expr: e, .. } => {
                collect_expr_callees_with_decls(e, structs, enums, out);
            }
        }
    }
}

fn collect_pattern_predicates_with_decls(
    pat: &TypedPattern,
    structs: &[TypedStructDecl],
    enums: &[TypedEnumDecl],
    out: &mut Vec<FnId>,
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
        TypedPattern::Bind { ty, .. } => {
            collect_type_predicates_with_decls(ty, structs, enums, out);
        }
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_predicates_with_decls(p, structs, enums, out);
            }
        }
        TypedPattern::OptionSome(p, _) => {
            collect_pattern_predicates_with_decls(p, structs, enums, out);
        }
        TypedPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_predicates_with_decls(p, structs, enums, out);
            }
        }
    }
}

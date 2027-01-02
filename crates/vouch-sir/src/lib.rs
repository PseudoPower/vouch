#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use vouch_front::ast::{Determinism, EnumId, FnFlavor, ParamMode, StructId, ValType, Visibility};
use vouch_front::check_sources;
use vouch_front::sema::{
    CallEventId, CallTarget, ContractId, DecisionId, FnId, FnRole, LawId, LocalId, TypedCallArg,
    TypedContainerOp, TypedContract, TypedDecisionExpect, TypedEnsures, TypedEnumDecl,
    TypedExprKind, TypedFunction, TypedMatchArm, TypedPattern, TypedProgram, TypedStmt,
    TypedStructDecl, ViaStateDisposition,
};
use vouch_front::span::{DiagCode, Diagnostic, SourceMap, Span};

pub const SIR_VERSION: &str = "sir-s3-v0";

pub use vouch_front::ast::{
    EnumId as SirEnumId, ParamMode as SirParamMode, StructId as SirStructId,
};
pub use vouch_front::sema::{
    CallEventId as SirCallEventId, CallTarget as SirCallTarget, ContractId as SirContractId,
    DecisionId as SirDecisionId, FnId as SirFnId, FnRole as SirFnRole, LawId as SirLawId,
    LocalId as SirLocalId, TypedCallArg as SirCallArg, TypedContainerOp as SirContainerOp,
    TypedDecisionExpect as DecisionExpect, TypedEnumDecl as SirEnumDecl, TypedExpr as SirExpr,
    TypedExprKind as SirExprKind, TypedMatchArm as SirMatchArm, TypedParam as SirParam,
    TypedPattern as SirPattern, TypedStmt as SirStmt, TypedStructDecl as SirStructDecl,
    TypedUseEdge, TypedUseEdge as SirUseEdge, TypedVerifyPolicy as SirVerifyPolicy,
    TypedViaArm as SirViaArm, TypedViaClause as SirViaClause,
    ViaStateDisposition as SirViaStateDisposition,
};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirClause {
    pub expr: SirExpr,
    pub source_text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirEnsures {
    pub binder_id: LocalId,
    pub binder_name: String,
    pub expr: SirExpr,
    pub source_text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirContract {
    pub id: ContractId,
    pub name: String,
    pub version: Option<String>,
    pub determinism: Determinism,
    pub vis: Visibility,
    pub params: Vec<SirParam>,
    pub ret_ty: ValType,
    pub requires: Vec<SirClause>,
    pub ensures: Vec<SirEnsures>,
    pub is_spec_sugar: bool,
    pub spec_body_fn: Option<FnId>,
    pub pointwise_laws: Vec<LawId>,
    pub cross_input_laws: Vec<LawId>,
    pub decisions: Vec<DecisionId>,
    pub semantic_digest: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirFunction {
    pub id: FnId,
    pub name: String,
    pub version: Option<String>,
    pub vis: Visibility,
    pub flavor: FnFlavor,
    pub role: FnRole,
    pub params: Vec<SirParam>,
    pub ret_ty: ValType,
    pub requires: Vec<SirClause>,
    pub body: SirExpr,
    pub via: Option<SirViaClause>,
    pub verify_policy: Option<SirVerifyPolicy>,
    pub semantic_digest: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractCallEvent {
    pub event_id: CallEventId,
    pub args: Vec<SirExpr>,
    pub in_repeated_context: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum NormalizedLawKind {
    Pointwise {
        slot_bindings: Vec<SlotPattern>,
        result_binder: LocalId,
        requires: Vec<SirClause>,
        predicate: Box<SirExpr>,
    },
    SingleCallUninverted,
    CrossInput,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SlotPattern {
    BindParam(LocalId),
    ClosedConst(Box<SirExpr>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirLaw {
    pub id: LawId,
    pub name: String,
    pub target_contract: ContractId,
    pub target_version: Option<String>,
    pub params: Vec<SirParam>,
    pub requires: Vec<SirClause>,
    pub raw_body: SirExpr,
    pub call_events: Vec<ContractCallEvent>,
    pub kind: NormalizedLawKind,
    pub source_text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DecisionCase {
    pub id: DecisionId,
    pub name: String,
    pub target_contract: ContractId,
    pub target_version: Option<String>,
    pub inputs: Vec<SirExpr>,
    pub expect: DecisionExpect,
    pub rationale: Option<String>,
    pub span: Span,
}

impl DecisionCase {
    pub fn exact_expect(&self) -> Option<&SirExpr> {
        self.expect.exact_expect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirModule {
    pub structs: Vec<SirStructDecl>,
    pub enums: Vec<SirEnumDecl>,
    pub contracts: Vec<SirContract>,
    pub functions: Vec<SirFunction>,
    pub laws: Vec<SirLaw>,
    pub decisions: Vec<DecisionCase>,
    #[serde(default)]
    pub use_edges: Vec<TypedUseEdge>,
}

impl SirModule {
    pub fn find_struct(&self, name: &str) -> Option<&SirStructDecl> {
        self.structs.iter().find(|s| s.name == name)
    }

    pub fn struct_decl(&self, id: StructId) -> Option<&SirStructDecl> {
        self.structs.iter().find(|s| s.id == id)
    }

    pub fn find_enum(&self, name: &str) -> Option<&SirEnumDecl> {
        self.enums.iter().find(|e| e.name == name)
    }

    pub fn enum_decl(&self, id: EnumId) -> Option<&SirEnumDecl> {
        self.enums.iter().find(|e| e.id == id)
    }

    pub fn find_contract(&self, name: &str) -> Option<&SirContract> {
        self.contracts.iter().find(|c| c.name == name)
    }

    pub fn contract(&self, id: ContractId) -> Option<&SirContract> {
        self.contracts.iter().find(|c| c.id == id)
    }

    pub fn find_function(&self, name: &str) -> Option<&SirFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    pub fn function(&self, id: FnId) -> Option<&SirFunction> {
        self.functions.iter().find(|f| f.id == id)
    }

    pub fn law(&self, id: LawId) -> Option<&SirLaw> {
        self.laws.iter().find(|l| l.id == id)
    }

    pub fn decision(&self, id: DecisionId) -> Option<&DecisionCase> {
        self.decisions.iter().find(|d| d.id == id)
    }

    pub fn candidates_for(&self, cid: ContractId) -> Vec<&SirFunction> {
        self.functions
            .iter()
            .filter(|f| f.role == FnRole::Candidate(cid))
            .collect()
    }
}

pub fn compile(sources: &[(String, String)]) -> (SourceMap, Result<SirModule, Vec<Diagnostic>>) {
    let (sm, typed_res) = check_sources(sources);
    let typed = match typed_res {
        Ok(p) => p,
        Err(diags) => return (sm, Err(diags)),
    };

    match lower_to_sir(&sm, typed) {
        Ok(sir) => (sm, Ok(sir)),
        Err(diags) => (sm, Err(diags)),
    }
}

pub fn compile_single(
    name: impl Into<String>,
    src: impl Into<String>,
) -> (SourceMap, Result<SirModule, Vec<Diagnostic>>) {
    compile(&[(name.into(), src.into())])
}

fn lower_to_sir(sm: &SourceMap, prog: TypedProgram) -> Result<SirModule, Vec<Diagnostic>> {
    let mut diags = Vec::new();
    let mut max_local_id = find_max_local_id(&prog);

    let struct_map: BTreeMap<StructId, &TypedStructDecl> =
        prog.structs.iter().map(|s| (s.id, s)).collect();
    let enum_map: BTreeMap<EnumId, &TypedEnumDecl> = prog.enums.iter().map(|e| (e.id, e)).collect();
    let fn_map: BTreeMap<FnId, &TypedFunction> = prog.functions.iter().map(|f| (f.id, f)).collect();
    let dctx = DigestCtx {
        structs: &struct_map,
        enums: &enum_map,
        fn_map: &fn_map,
    };
    let mut fn_digests: BTreeMap<FnId, String> = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    for f in &prog.functions {
        compute_fn_digest(f.id, &dctx, &mut fn_digests, &mut visiting);
    }

    let functions: Vec<SirFunction> = prog
        .functions
        .iter()
        .map(|f| SirFunction {
            id: f.id,
            name: f.name.clone(),
            version: f.version.clone(),
            vis: f.vis,
            flavor: f.flavor,
            role: f.role.clone(),
            params: f.params.clone(),
            ret_ty: f.ret_ty.clone(),
            requires: f
                .requires
                .iter()
                .map(|r| make_clause(sm, r.clone()))
                .collect(),
            body: f.body.clone(),
            via: f.via.clone(),
            verify_policy: f.verify_policy.clone(),
            semantic_digest: fn_digests[&f.id].clone(),
            span: f.span,
        })
        .collect();

    let contract_meta: BTreeMap<ContractId, &TypedContract> =
        prog.contracts.iter().map(|c| (c.id, c)).collect();

    let mut laws = Vec::new();
    for l in prog.laws {
        let target_c = contract_meta[&l.target_contract];
        let mut events = Vec::new();
        for req in &l.requires {
            collect_contract_calls(req, l.target_contract, false, &mut events);
        }
        collect_contract_calls(&l.body, l.target_contract, false, &mut events);

        if events.is_empty() {
            diags.push(Diagnostic::new(
                DiagCode::E0208DanglingLaw,
                format!(
                    "law '{}' for '{}' does not call '{}'",
                    l.name, target_c.name, target_c.name
                ),
                Some(l.span),
            ));
            continue;
        }

        if target_c.determinism == Determinism::Nondet {
            if events.len() > 1 {
                diags.push(Diagnostic::new(
                    DiagCode::E0209UnsupportedNondetCalls,
                    format!(
                        "law '{}' invokes `@nondet` contract '{}' {} times; S0 laws on `@nondet` targets allow at most one call event",
                        l.name,
                        target_c.name,
                        events.len()
                    ),
                    Some(events[1].span),
                ));
                continue;
            }
            if events[0].in_repeated_context {
                diags.push(Diagnostic::new(
                    DiagCode::E0209UnsupportedNondetCalls,
                    format!(
                        "law '{}' invokes `@nondet` contract '{}' inside an iteration or quantifier",
                        l.name, target_c.name
                    ),
                    Some(events[0].span),
                ));
                continue;
            }
        }

        let any_repeated = events.iter().any(|ev| ev.in_repeated_context);
        let first_args = &events[0].args;
        let all_same_args = !any_repeated
            && events
                .iter()
                .skip(1)
                .all(|ev| args_structurally_equal(first_args, &ev.args));

        let req_clauses: Vec<SirClause> = l
            .requires
            .iter()
            .map(|r| make_clause(sm, r.clone()))
            .collect();

        let kind = if all_same_args {
            if let Some(slot_bindings) = try_build_slot_patterns(&l.params, first_args) {
                max_local_id += 1;
                let result_binder = LocalId(max_local_id);
                let replaced_reqs: Vec<SirClause> = req_clauses
                    .iter()
                    .map(|rc| SirClause {
                        expr: replace_contract_calls(
                            &rc.expr,
                            l.target_contract,
                            result_binder,
                            &target_c.ret_ty,
                        ),
                        source_text: rc.source_text.clone(),
                        span: rc.span,
                    })
                    .collect();
                let predicate = replace_contract_calls(
                    &l.body,
                    l.target_contract,
                    result_binder,
                    &target_c.ret_ty,
                );
                NormalizedLawKind::Pointwise {
                    slot_bindings,
                    result_binder,
                    requires: replaced_reqs,
                    predicate: Box::new(predicate),
                }
            } else {
                NormalizedLawKind::SingleCallUninverted
            }
        } else {
            NormalizedLawKind::CrossInput
        };

        let source_text = sm
            .snippet_text(l.body.span)
            .unwrap_or(&l.name)
            .trim()
            .to_string();

        laws.push(SirLaw {
            id: l.id,
            name: l.name,
            target_contract: l.target_contract,
            target_version: l.target_version,
            params: l.params,
            requires: req_clauses,
            raw_body: l.body,
            call_events: events,
            kind,
            source_text,
            span: l.span,
        });
    }

    if !diags.is_empty() {
        return Err(diags);
    }

    let decisions: Vec<DecisionCase> = prog
        .decisions
        .into_iter()
        .map(|d| DecisionCase {
            id: d.id,
            name: d.name,
            target_contract: d.target_contract,
            target_version: d.target_version,
            inputs: d.inputs,
            expect: d.expect,
            rationale: d.rationale,
            span: d.span,
        })
        .collect();

    let mut contracts = Vec::new();
    for c in prog.contracts {
        let mut pointwise_laws = Vec::new();
        let mut cross_input_laws = Vec::new();
        for law in laws.iter().filter(|l| l.target_contract == c.id) {
            match &law.kind {
                NormalizedLawKind::Pointwise { .. } => pointwise_laws.push(law.id),
                NormalizedLawKind::SingleCallUninverted | NormalizedLawKind::CrossInput => {
                    cross_input_laws.push(law.id)
                }
            }
        }
        let c_decisions: Vec<DecisionId> = decisions
            .iter()
            .filter(|d| d.target_contract == c.id)
            .map(|d| d.id)
            .collect();

        let requires: Vec<SirClause> = c.requires.into_iter().map(|r| make_clause(sm, r)).collect();
        let ensures: Vec<SirEnsures> = c.ensures.into_iter().map(|e| make_ensures(sm, e)).collect();

        let semantic_digest = compute_contract_digest(
            &c.determinism,
            &c.version,
            &c.params,
            &c.ret_ty,
            &requires,
            &ensures,
            &laws,
            &decisions,
            c.id,
            &dctx,
            &fn_digests,
        );

        contracts.push(SirContract {
            id: c.id,
            name: c.name,
            version: c.version,
            determinism: c.determinism,
            vis: c.vis,
            params: c.params,
            ret_ty: c.ret_ty,
            requires,
            ensures,
            is_spec_sugar: c.is_spec_sugar,
            spec_body_fn: c.spec_body_fn,
            pointwise_laws,
            cross_input_laws,
            decisions: c_decisions,
            semantic_digest,
            span: c.span,
        });
    }

    Ok(SirModule {
        structs: prog.structs,
        enums: prog.enums,
        contracts,
        functions,
        laws,
        decisions,
        use_edges: prog.use_edges,
    })
}

fn make_clause(sm: &SourceMap, expr: SirExpr) -> SirClause {
    let span = expr.span;
    let source_text = sm.snippet_text(span).unwrap_or("").trim().to_string();
    SirClause {
        expr,
        source_text,
        span,
    }
}

fn make_ensures(sm: &SourceMap, ens: TypedEnsures) -> SirEnsures {
    let source_text = sm
        .snippet_text(ens.expr.span)
        .unwrap_or("")
        .trim()
        .to_string();
    SirEnsures {
        binder_id: ens.binder_id,
        binder_name: ens.binder_name,
        expr: ens.expr,
        source_text,
        span: ens.span,
    }
}

fn collect_contract_calls(
    expr: &SirExpr,
    target: ContractId,
    repeated: bool,
    out: &mut Vec<ContractCallEvent>,
) {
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
            for i in items {
                collect_contract_calls(i, target, repeated, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_contract_calls(k, target, repeated, out);
                collect_contract_calls(v, target, repeated, out);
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
            collect_contract_calls(inner, target, repeated, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_contract_calls(p, target, repeated, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_contract_calls(lhs, target, repeated, out);
            collect_contract_calls(rhs, target, repeated, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_contract_calls(cond, target, repeated, out);
            collect_contract_calls(then_branch, target, repeated, out);
            if let Some(eb) = else_branch {
                collect_contract_calls(eb, target, repeated, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_contract_calls(scrutinee, target, repeated, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_contract_calls(g, target, repeated, out);
                }
                collect_contract_calls(&arm.body, target, repeated, out);
            }
        }
        TypedExprKind::Call {
            event_id,
            target: call_t,
            args,
            ..
        } => {
            for a in args {
                collect_contract_calls(&a.expr, target, repeated, out);
            }
            if *call_t == CallTarget::Contract(target) {
                out.push(ContractCallEvent {
                    event_id: *event_id,
                    args: args.iter().map(|a| a.expr.clone()).collect(),
                    in_repeated_context: repeated,
                    span: expr.span,
                });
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
            | TypedContainerOp::MapValues(a) => collect_contract_calls(a, target, repeated, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_contract_calls(a, target, repeated, out);
                collect_contract_calls(b, target, repeated, out);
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
                collect_contract_calls(a, target, repeated, out);
                collect_contract_calls(b, target, repeated, out);
                collect_contract_calls(c, target, repeated, out);
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                collect_contract_calls(list, target, repeated, out);
                collect_contract_calls(body, target, true, out);
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_contract_calls(list, target, repeated, out);
                collect_contract_calls(init, target, repeated, out);
                collect_contract_calls(body, target, true, out);
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                collect_contract_calls(map, target, repeated, out);
                collect_contract_calls(body, target, true, out);
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            collect_contract_calls(coll, target, repeated, out);
            collect_contract_calls(body, target, true, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_contract_calls_stmts(stmts, target, repeated, out);
            if let Some(t) = tail {
                collect_contract_calls(t, target, repeated, out);
            }
        }
    }
}

fn collect_contract_calls_stmts(
    stmts: &[TypedStmt],
    target: ContractId,
    repeated: bool,
    out: &mut Vec<ContractCallEvent>,
) {
    for s in stmts {
        match s {
            TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                collect_contract_calls(value, target, repeated, out);
            }
            TypedStmt::For { iter, body, .. } => {
                collect_contract_calls(iter, target, repeated, out);
                collect_contract_calls_stmts(body, target, true, out);
            }
            TypedStmt::Expr { expr: e, .. } => collect_contract_calls(e, target, repeated, out),
        }
    }
}

fn args_structurally_equal(a: &[SirExpr], b: &[SirExpr]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| expr_structurally_equal(x, y))
}

fn expr_structurally_equal(a: &SirExpr, b: &SirExpr) -> bool {
    match (&a.kind, &b.kind) {
        (TypedExprKind::IntLit(x), TypedExprKind::IntLit(y)) => x == y,
        (TypedExprKind::I64Lit(x), TypedExprKind::I64Lit(y)) => x == y,
        (TypedExprKind::U64Lit(x), TypedExprKind::U64Lit(y)) => x == y,
        (TypedExprKind::U32Lit(x), TypedExprKind::U32Lit(y)) => x == y,
        (TypedExprKind::U8Lit(x), TypedExprKind::U8Lit(y)) => x == y,
        (TypedExprKind::BytesLit(x), TypedExprKind::BytesLit(y)) => x == y,
        (TypedExprKind::BoolLit(x), TypedExprKind::BoolLit(y)) => x == y,
        (
            TypedExprKind::IntCast {
                expr: ex,
                from_ty: fx,
                to_ty: tx,
                checked: cx,
            },
            TypedExprKind::IntCast {
                expr: ey,
                from_ty: fy,
                to_ty: ty,
                checked: cy,
            },
        ) => fx == fy && tx == ty && cx == cy && expr_structurally_equal(ex, ey),
        (TypedExprKind::Local { id: x, .. }, TypedExprKind::Local { id: y, .. }) => x == y,
        (TypedExprKind::OptionNone { elem_ty: x }, TypedExprKind::OptionNone { elem_ty: y }) => {
            x == y
        }
        (
            TypedExprKind::OptionSome { value: x, .. },
            TypedExprKind::OptionSome { value: y, .. },
        ) => expr_structurally_equal(x, y),
        (TypedExprKind::TupleLit(xs), TypedExprKind::TupleLit(ys))
        | (TypedExprKind::ListLit { items: xs, .. }, TypedExprKind::ListLit { items: ys, .. }) => {
            args_structurally_equal(xs, ys)
        }
        (
            TypedExprKind::StructLit { id: ix, fields: fx },
            TypedExprKind::StructLit { id: iy, fields: fy },
        ) => ix == iy && args_structurally_equal(fx, fy),
        (TypedExprKind::MapLit { entries: ex, .. }, TypedExprKind::MapLit { entries: ey, .. }) => {
            ex.len() == ey.len()
                && ex.iter().zip(ey).all(|((kx, vx), (ky, vy))| {
                    expr_structurally_equal(kx, ky) && expr_structurally_equal(vx, vy)
                })
        }
        (
            TypedExprKind::FieldProj {
                base: bx,
                struct_id: sx,
                field_idx: fx,
                ..
            },
            TypedExprKind::FieldProj {
                base: by,
                struct_id: sy,
                field_idx: fy,
                ..
            },
        ) => sx == sy && fx == fy && expr_structurally_equal(bx, by),
        (
            TypedExprKind::TupleProj {
                tuple: tx,
                index: ix,
            },
            TypedExprKind::TupleProj {
                tuple: ty,
                index: iy,
            },
        ) => ix == iy && expr_structurally_equal(tx, ty),
        (
            TypedExprKind::EnumLit {
                id: ex,
                variant_idx: vx,
                payload: px,
            },
            TypedExprKind::EnumLit {
                id: ey,
                variant_idx: vy,
                payload: py,
            },
        ) => {
            ex == ey
                && vx == vy
                && match (px, py) {
                    (Some(a), Some(b)) => expr_structurally_equal(a, b),
                    (None, None) => true,
                    _ => false,
                }
        }
        (TypedExprKind::Unary { op: ox, expr: ex }, TypedExprKind::Unary { op: oy, expr: ey }) => {
            ox == oy && expr_structurally_equal(ex, ey)
        }
        (
            TypedExprKind::Binary {
                op: ox,
                lhs: lx,
                rhs: rx,
            },
            TypedExprKind::Binary {
                op: oy,
                lhs: ly,
                rhs: ry,
            },
        ) => ox == oy && expr_structurally_equal(lx, ly) && expr_structurally_equal(rx, ry),
        (
            TypedExprKind::Call {
                target: tx,
                args: ax,
                ..
            },
            TypedExprKind::Call {
                target: ty,
                args: ay,
                ..
            },
        ) => {
            tx == ty
                && ax.len() == ay.len()
                && ax.iter().zip(ay).all(|(x, y)| {
                    x.is_inout == y.is_inout && expr_structurally_equal(&x.expr, &y.expr)
                })
        }
        (
            TypedExprKind::CheckedCheck {
                inner_ty: tx,
                pred_id: px,
                expr: ex,
                ..
            },
            TypedExprKind::CheckedCheck {
                inner_ty: ty,
                pred_id: py,
                expr: ey,
                ..
            },
        )
        | (
            TypedExprKind::CheckedFromProved {
                inner_ty: tx,
                pred_id: px,
                expr: ex,
                ..
            },
            TypedExprKind::CheckedFromProved {
                inner_ty: ty,
                pred_id: py,
                expr: ey,
                ..
            },
        )
        | (
            TypedExprKind::CheckedValue {
                inner_ty: tx,
                pred_id: px,
                expr: ex,
                ..
            },
            TypedExprKind::CheckedValue {
                inner_ty: ty,
                pred_id: py,
                expr: ey,
                ..
            },
        ) => tx == ty && px == py && expr_structurally_equal(ex, ey),
        _ => false,
    }
}

fn expr_mentions_any_local(expr: &SirExpr, locals: &BTreeSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => false,
        TypedExprKind::Local { id, .. } => locals.contains(id),
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            xs.iter().any(|x| expr_mentions_any_local(x, locals))
        }
        TypedExprKind::MapLit { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_mentions_any_local(k, locals) || expr_mentions_any_local(v, locals)),
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::IntCast { expr: inner, .. }
        | TypedExprKind::Return { value: inner }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. } => expr_mentions_any_local(inner, locals),
        TypedExprKind::EnumLit { payload, .. } => payload
            .as_ref()
            .is_some_and(|p| expr_mentions_any_local(p, locals)),
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_any_local(lhs, locals) || expr_mentions_any_local(rhs, locals)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any_local(cond, locals)
                || expr_mentions_any_local(then_branch, locals)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any_local(e, locals))
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_mentions_any_local(scrutinee, locals)
                || arms.iter().any(|a| {
                    a.guard
                        .as_ref()
                        .is_some_and(|g| expr_mentions_any_local(g, locals))
                        || expr_mentions_any_local(&a.body, locals)
                })
        }
        TypedExprKind::Call { args, .. } => args
            .iter()
            .any(|a| expr_mentions_any_local(&a.expr, locals)),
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
            | TypedContainerOp::MapValues(a) => expr_mentions_any_local(a, locals),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                expr_mentions_any_local(a, locals) || expr_mentions_any_local(b, locals)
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
                expr_mentions_any_local(a, locals)
                    || expr_mentions_any_local(b, locals)
                    || expr_mentions_any_local(c, locals)
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                expr_mentions_any_local(list, locals) || expr_mentions_any_local(body, locals)
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                expr_mentions_any_local(list, locals)
                    || expr_mentions_any_local(init, locals)
                    || expr_mentions_any_local(body, locals)
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                expr_mentions_any_local(map, locals) || expr_mentions_any_local(body, locals)
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            expr_mentions_any_local(coll, locals) || expr_mentions_any_local(body, locals)
        }
        TypedExprKind::Block { stmts, tail } => {
            stmts_mention_any_local(stmts, locals)
                || tail
                    .as_ref()
                    .is_some_and(|t| expr_mentions_any_local(t, locals))
        }
    }
}

fn stmts_mention_any_local(stmts: &[TypedStmt], locals: &BTreeSet<LocalId>) -> bool {
    stmts.iter().any(|s| match s {
        TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
            expr_mentions_any_local(value, locals)
        }
        TypedStmt::For { iter, body, .. } => {
            expr_mentions_any_local(iter, locals) || stmts_mention_any_local(body, locals)
        }
        TypedStmt::Expr { expr: e, .. } => expr_mentions_any_local(e, locals),
    })
}

fn try_build_slot_patterns(
    law_params: &[SirParam],
    call_args: &[SirExpr],
) -> Option<Vec<SlotPattern>> {
    let param_ids: BTreeSet<LocalId> = law_params.iter().map(|p| p.id).collect();
    let mut bound_params = BTreeSet::new();
    let mut slots = Vec::with_capacity(call_args.len());

    for arg in call_args {
        if let TypedExprKind::Local { id, .. } = &arg.kind
            && param_ids.contains(id)
        {
            if !bound_params.insert(*id) {
                return None;
            }
            slots.push(SlotPattern::BindParam(*id));
            continue;
        }
        if !expr_mentions_any_local(arg, &param_ids) {
            slots.push(SlotPattern::ClosedConst(Box::new(arg.clone())));
        } else {
            return None;
        }
    }

    if bound_params.len() == param_ids.len() {
        Some(slots)
    } else {
        None
    }
}

fn replace_contract_calls(
    expr: &SirExpr,
    target: ContractId,
    replacement_local: LocalId,
    ret_ty: &ValType,
) -> SirExpr {
    let rec = |e: &SirExpr| replace_contract_calls(e, target, replacement_local, ret_ty);
    let kind = match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => return expr.clone(),
        TypedExprKind::IntCast {
            expr: inner,
            from_ty,
            to_ty,
            checked,
        } => TypedExprKind::IntCast {
            expr: Box::new(rec(inner)),
            from_ty: from_ty.clone(),
            to_ty: to_ty.clone(),
            checked: *checked,
        },
        TypedExprKind::TupleLit(items) => TypedExprKind::TupleLit(items.iter().map(rec).collect()),
        TypedExprKind::TupleProj { tuple, index } => TypedExprKind::TupleProj {
            tuple: Box::new(rec(tuple)),
            index: *index,
        },
        TypedExprKind::OptionSome { elem_ty, value } => TypedExprKind::OptionSome {
            elem_ty: elem_ty.clone(),
            value: Box::new(rec(value)),
        },
        TypedExprKind::ListLit { elem_ty, items } => TypedExprKind::ListLit {
            elem_ty: elem_ty.clone(),
            items: items.iter().map(rec).collect(),
        },
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => TypedExprKind::MapLit {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            entries: entries.iter().map(|(k, v)| (rec(k), rec(v))).collect(),
        },
        TypedExprKind::StructLit { id, fields } => TypedExprKind::StructLit {
            id: *id,
            fields: fields.iter().map(rec).collect(),
        },
        TypedExprKind::FieldProj {
            base,
            struct_id,
            field_idx,
            field_name,
        } => TypedExprKind::FieldProj {
            base: Box::new(rec(base)),
            struct_id: *struct_id,
            field_idx: *field_idx,
            field_name: field_name.clone(),
        },
        TypedExprKind::EnumLit {
            id,
            variant_idx,
            payload,
        } => TypedExprKind::EnumLit {
            id: *id,
            variant_idx: *variant_idx,
            payload: payload.as_ref().map(|p| Box::new(rec(p))),
        },
        TypedExprKind::Unary { op, expr: inner } => TypedExprKind::Unary {
            op: *op,
            expr: Box::new(rec(inner)),
        },
        TypedExprKind::Binary { op, lhs, rhs } => TypedExprKind::Binary {
            op: *op,
            lhs: Box::new(rec(lhs)),
            rhs: Box::new(rec(rhs)),
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => TypedExprKind::If {
            cond: Box::new(rec(cond)),
            then_branch: Box::new(rec(then_branch)),
            else_branch: else_branch.as_ref().map(|eb| Box::new(rec(eb))),
        },
        TypedExprKind::Match { scrutinee, arms } => TypedExprKind::Match {
            scrutinee: Box::new(rec(scrutinee)),
            arms: arms
                .iter()
                .map(|a| TypedMatchArm {
                    pattern: a.pattern.clone(),
                    guard: a.guard.as_ref().map(rec),
                    body: rec(&a.body),
                    span: a.span,
                })
                .collect(),
        },
        TypedExprKind::Call {
            event_id,
            target: call_t,
            callee_name,
            args,
        } => {
            if *call_t == CallTarget::Contract(target) {
                return SirExpr {
                    kind: TypedExprKind::Local {
                        id: replacement_local,
                        name: "$y".to_string(),
                    },
                    ty: Some(ret_ty.clone()),
                    diverges: false,
                    span: expr.span,
                };
            }
            TypedExprKind::Call {
                event_id: *event_id,
                target: *call_t,
                callee_name: callee_name.clone(),
                args: args
                    .iter()
                    .map(|a| TypedCallArg {
                        is_inout: a.is_inout,
                        expr: rec(&a.expr),
                        span: a.span,
                    })
                    .collect(),
            }
        }
        TypedExprKind::ContainerOp(cop) => {
            let ncop = match cop {
                TypedContainerOp::ListLen(a) => TypedContainerOp::ListLen(Box::new(rec(a))),
                TypedContainerOp::ListIsEmpty(a) => TypedContainerOp::ListIsEmpty(Box::new(rec(a))),
                TypedContainerOp::ListGet { list, index } => TypedContainerOp::ListGet {
                    list: Box::new(rec(list)),
                    index: Box::new(rec(index)),
                },
                TypedContainerOp::ListContains { list, elem } => TypedContainerOp::ListContains {
                    list: Box::new(rec(list)),
                    elem: Box::new(rec(elem)),
                },
                TypedContainerOp::ListPush { list, elem } => TypedContainerOp::ListPush {
                    list: Box::new(rec(list)),
                    elem: Box::new(rec(elem)),
                },
                TypedContainerOp::ListSumInt(a) => TypedContainerOp::ListSumInt(Box::new(rec(a))),
                TypedContainerOp::ListMap { list, param, body } => TypedContainerOp::ListMap {
                    list: Box::new(rec(list)),
                    param: param.clone(),
                    body: Box::new(rec(body)),
                },
                TypedContainerOp::ListFilter { list, param, body } => {
                    TypedContainerOp::ListFilter {
                        list: Box::new(rec(list)),
                        param: param.clone(),
                        body: Box::new(rec(body)),
                    }
                }
                TypedContainerOp::ListFold {
                    list,
                    init,
                    acc_param,
                    elem_param,
                    body,
                } => TypedContainerOp::ListFold {
                    list: Box::new(rec(list)),
                    init: Box::new(rec(init)),
                    acc_param: acc_param.clone(),
                    elem_param: elem_param.clone(),
                    body: Box::new(rec(body)),
                },
                TypedContainerOp::MapLen(a) => TypedContainerOp::MapLen(Box::new(rec(a))),
                TypedContainerOp::MapContains { map, key } => TypedContainerOp::MapContains {
                    map: Box::new(rec(map)),
                    key: Box::new(rec(key)),
                },
                TypedContainerOp::MapGet { map, key } => TypedContainerOp::MapGet {
                    map: Box::new(rec(map)),
                    key: Box::new(rec(key)),
                },
                TypedContainerOp::MapInsert { map, key, val } => TypedContainerOp::MapInsert {
                    map: Box::new(rec(map)),
                    key: Box::new(rec(key)),
                    val: Box::new(rec(val)),
                },
                TypedContainerOp::MapRemove { map, key } => TypedContainerOp::MapRemove {
                    map: Box::new(rec(map)),
                    key: Box::new(rec(key)),
                },
                TypedContainerOp::MapKeys(a) => TypedContainerOp::MapKeys(Box::new(rec(a))),
                TypedContainerOp::MapValues(a) => TypedContainerOp::MapValues(Box::new(rec(a))),
                TypedContainerOp::MapMapValues {
                    map,
                    key_param,
                    val_param,
                    body,
                } => TypedContainerOp::MapMapValues {
                    map: Box::new(rec(map)),
                    key_param: key_param.clone(),
                    val_param: val_param.clone(),
                    body: Box::new(rec(body)),
                },
                TypedContainerOp::BytesLen(a) => TypedContainerOp::BytesLen(Box::new(rec(a))),
                TypedContainerOp::BytesIsEmpty(a) => {
                    TypedContainerOp::BytesIsEmpty(Box::new(rec(a)))
                }
                TypedContainerOp::BytesGet { bytes, index } => TypedContainerOp::BytesGet {
                    bytes: Box::new(rec(bytes)),
                    index: Box::new(rec(index)),
                },
                TypedContainerOp::BytesSlice { bytes, start, end } => {
                    TypedContainerOp::BytesSlice {
                        bytes: Box::new(rec(bytes)),
                        start: Box::new(rec(start)),
                        end: Box::new(rec(end)),
                    }
                }
                TypedContainerOp::BytesToList(a) => TypedContainerOp::BytesToList(Box::new(rec(a))),
                TypedContainerOp::BytesFromList(a) => {
                    TypedContainerOp::BytesFromList(Box::new(rec(a)))
                }
            };
            TypedExprKind::ContainerOp(ncop)
        }
        TypedExprKind::Quantifier {
            kind,
            pattern,
            elem_ty,
            coll,
            body,
        } => TypedExprKind::Quantifier {
            kind: *kind,
            pattern: pattern.clone(),
            elem_ty: elem_ty.clone(),
            coll: Box::new(rec(coll)),
            body: Box::new(rec(body)),
        },
        TypedExprKind::Return { value } => TypedExprKind::Return {
            value: Box::new(rec(value)),
        },
        TypedExprKind::CheckedCheck {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => TypedExprKind::CheckedCheck {
            inner_ty: inner_ty.clone(),
            pred_id: *pred_id,
            pred_name: pred_name.clone(),
            expr: Box::new(rec(inner)),
        },
        TypedExprKind::CheckedFromProved {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => TypedExprKind::CheckedFromProved {
            inner_ty: inner_ty.clone(),
            pred_id: *pred_id,
            pred_name: pred_name.clone(),
            expr: Box::new(rec(inner)),
        },
        TypedExprKind::CheckedValue {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => TypedExprKind::CheckedValue {
            inner_ty: inner_ty.clone(),
            pred_id: *pred_id,
            pred_name: pred_name.clone(),
            expr: Box::new(rec(inner)),
        },
        TypedExprKind::Block { stmts, tail } => TypedExprKind::Block {
            stmts: replace_contract_calls_stmts(stmts, target, replacement_local, ret_ty),
            tail: tail.as_ref().map(|t| Box::new(rec(t))),
        },
    };
    SirExpr {
        kind,
        ty: expr.ty.clone(),
        diverges: expr.diverges,
        span: expr.span,
    }
}

fn replace_contract_calls_stmts(
    stmts: &[TypedStmt],
    target: ContractId,
    replacement_local: LocalId,
    ret_ty: &ValType,
) -> Vec<TypedStmt> {
    let rec = |e: &SirExpr| replace_contract_calls(e, target, replacement_local, ret_ty);
    stmts
        .iter()
        .map(|s| match s {
            TypedStmt::Let {
                id,
                name,
                mutable,
                ty,
                value,
                span,
            } => TypedStmt::Let {
                id: *id,
                name: name.clone(),
                mutable: *mutable,
                ty: ty.clone(),
                value: rec(value),
                span: *span,
            },
            TypedStmt::Assign {
                id,
                name,
                value,
                span,
            } => TypedStmt::Assign {
                id: *id,
                name: name.clone(),
                value: rec(value),
                span: *span,
            },
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                span,
            } => TypedStmt::For {
                pattern: pattern.clone(),
                elem_ty: elem_ty.clone(),
                iter: rec(iter),
                body: replace_contract_calls_stmts(body, target, replacement_local, ret_ty),
                span: *span,
            },
            TypedStmt::Expr { expr: e, span } => TypedStmt::Expr {
                expr: rec(e),
                span: *span,
            },
        })
        .collect()
}

fn find_max_local_id(prog: &TypedProgram) -> u32 {
    let mut m = 0u32;
    for c in &prog.contracts {
        for p in &c.params {
            m = m.max(p.id.0);
        }
        for e in &c.ensures {
            m = m.max(e.binder_id.0);
        }
    }
    for f in &prog.functions {
        for p in &f.params {
            m = m.max(p.id.0);
        }
        if let Some(via) = &f.via {
            m = m.max(via.ret_binder_id.0);
            for &(pid, oid) in &via.old_param_locals {
                m = m.max(pid.0).max(oid.0);
            }
        }
    }
    for l in &prog.laws {
        for p in &l.params {
            m = m.max(p.id.0);
        }
    }
    for d in &prog.decisions {
        if let TypedDecisionExpect::Where { binder_id, .. } = &d.expect {
            m = m.max(binder_id.0);
        }
    }
    m + 5000
}

struct DigestCtx<'a> {
    structs: &'a BTreeMap<StructId, &'a TypedStructDecl>,
    enums: &'a BTreeMap<EnumId, &'a TypedEnumDecl>,
    fn_map: &'a BTreeMap<FnId, &'a TypedFunction>,
}

fn get_or_compute_fn_digest(
    fid: FnId,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
) -> String {
    if let Some(d) = memo.get(&fid) {
        d.clone()
    } else if dctx.fn_map.contains_key(&fid) {
        compute_fn_digest(fid, dctx, memo, visiting)
    } else {
        format!("fn-{}", fid.0)
    }
}

fn hash_val_type(
    ty: &ValType,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting_fns: &mut BTreeSet<FnId>,
    visiting_composites: &mut BTreeSet<(bool, u32)>,
    hasher: &mut Sha256,
) {
    match ty {
        ValType::Bool => hasher.update(b"TBool"),
        ValType::Int => hasher.update(b"TInt"),
        ValType::I64 => hasher.update(b"TI64"),
        ValType::U64 => hasher.update(b"TU64"),
        ValType::U32 => hasher.update(b"TU32"),
        ValType::U8 => hasher.update(b"TU8"),
        ValType::Bytes => hasher.update(b"TBytes"),
        ValType::Tuple(ts) => {
            hasher.update(b"TTup(");
            for t in ts {
                hash_val_type(t, dctx, memo, visiting_fns, visiting_composites, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        ValType::Option(inner) => {
            hasher.update(b"TOpt(");
            hash_val_type(inner, dctx, memo, visiting_fns, visiting_composites, hasher);
            hasher.update(b")");
        }
        ValType::List(inner) => {
            hasher.update(b"TList(");
            hash_val_type(inner, dctx, memo, visiting_fns, visiting_composites, hasher);
            hasher.update(b")");
        }
        ValType::Map(k, v) => {
            hasher.update(b"TMap(");
            hash_val_type(k, dctx, memo, visiting_fns, visiting_composites, hasher);
            hasher.update(b",");
            hash_val_type(v, dctx, memo, visiting_fns, visiting_composites, hasher);
            hasher.update(b")");
        }
        ValType::Struct(sid, name) => {
            hasher.update(b"TStruct(");
            hasher.update(name.as_bytes());
            if visiting_composites.insert((false, sid.0)) {
                if let Some(sdecl) = dctx.structs.get(sid) {
                    hasher.update(b"{");
                    for (fname, fty) in &sdecl.fields {
                        hasher.update(fname.as_bytes());
                        hasher.update(b":");
                        hash_val_type(fty, dctx, memo, visiting_fns, visiting_composites, hasher);
                        hasher.update(b",");
                    }
                    hasher.update(b"}");
                }
                visiting_composites.remove(&(false, sid.0));
            }
            hasher.update(b")");
        }
        ValType::Enum(eid, name) => {
            hasher.update(b"TEnum(");
            hasher.update(name.as_bytes());
            if visiting_composites.insert((true, eid.0)) {
                if let Some(edecl) = dctx.enums.get(eid) {
                    hasher.update(b"{");
                    for (vname, pty) in &edecl.variants {
                        hasher.update(vname.as_bytes());
                        if let Some(t) = pty {
                            hasher.update(b"(");
                            hash_val_type(t, dctx, memo, visiting_fns, visiting_composites, hasher);
                            hasher.update(b")");
                        }
                        hasher.update(b",");
                    }
                    hasher.update(b"}");
                }
                visiting_composites.remove(&(true, eid.0));
            }
            hasher.update(b")");
        }
        ValType::Checked {
            inner,
            pred_id,
            pred_name,
        } => {
            hasher.update(b"TChecked(");
            hash_val_type(inner, dctx, memo, visiting_fns, visiting_composites, hasher);
            hasher.update(b",pred=");
            hasher.update(pred_name.as_bytes());
            hasher.update(b"#");
            let pd = get_or_compute_fn_digest(*pred_id, dctx, memo, visiting_fns);
            hasher.update(pd.as_bytes());
            hasher.update(b")");
        }
    }
}

fn compute_fn_digest(
    fid: FnId,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
) -> String {
    if let Some(d) = memo.get(&fid) {
        return d.clone();
    }
    let f = dctx.fn_map[&fid];
    if !visiting.insert(fid) {
        return format!("cyclic-fn-{}", f.name);
    }

    let mut hasher = Sha256::new();
    hasher.update(SIR_VERSION.as_bytes());
    hasher.update(format!(":fn:{:?}:ver={:?}:", f.flavor, f.version).as_bytes());
    let mut local_map = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        local_map.insert(p.id, idx as u32);
        hasher.update(match p.mode {
            ParamMode::In => b"in:".as_slice(),
            ParamMode::InOut => b"inout:".as_slice(),
        });
        hash_val_type(
            &p.ty,
            dctx,
            memo,
            visiting,
            &mut BTreeSet::new(),
            &mut hasher,
        );
        hasher.update(b",");
    }
    hasher.update(b"->");
    hash_val_type(
        &f.ret_ty,
        dctx,
        memo,
        visiting,
        &mut BTreeSet::new(),
        &mut hasher,
    );
    let mut next_idx = f.params.len() as u32;
    for r in &f.requires {
        hasher.update(b":req:");
        hash_sir_expr(
            r,
            &mut local_map,
            &mut next_idx,
            dctx,
            memo,
            visiting,
            &mut hasher,
        );
    }
    hasher.update(b":body:");
    hash_sir_expr(
        &f.body,
        &mut local_map,
        &mut next_idx,
        dctx,
        memo,
        visiting,
        &mut hasher,
    );
    if let Some(via) = &f.via {
        hasher.update(b":via:");
        hasher.update(format!("ver={:?}:map=", via.contract_version).as_bytes());
        for &pidx in &via.contract_param_map {
            hasher.update(format!("{pidx},").as_bytes());
        }
        let mut via_locals = BTreeMap::new();
        for (idx, p) in f.params.iter().enumerate() {
            via_locals.insert(p.id, idx as u32);
        }
        let mut via_next = f.params.len() as u32;
        let ret_idx = via_next;
        via_next += 1;
        via_locals.insert(via.ret_binder_id, ret_idx);
        hasher.update(b":old=");
        for &(param_id, old_id) in &via.old_param_locals {
            let p_norm = via_locals.get(&param_id).copied().unwrap_or(u32::MAX);
            let o_norm = via_next;
            via_next += 1;
            via_locals.insert(old_id, o_norm);
            hasher.update(p_norm.to_le_bytes());
            hasher.update(b"->");
            hasher.update(o_norm.to_le_bytes());
            hasher.update(b",");
        }
        for arm in &via.arms {
            let mut arm_locals = via_locals.clone();
            let mut arm_next = via_next;
            hasher.update(b"|");
            hash_pattern(
                &arm.pattern,
                &mut arm_locals,
                &mut arm_next,
                dctx,
                memo,
                visiting,
                &mut hasher,
            );
            if let Some(g) = &arm.guard {
                hasher.update(b"?");
                hash_sir_expr(
                    g,
                    &mut arm_locals,
                    &mut arm_next,
                    dctx,
                    memo,
                    visiting,
                    &mut hasher,
                );
            }
            hasher.update(b"=>");
            hash_sir_expr(
                &arm.body,
                &mut arm_locals,
                &mut arm_next,
                dctx,
                memo,
                visiting,
                &mut hasher,
            );
            hasher.update(b":auto=");
            for pid in &arm.auto_preserve_inouts {
                let norm = via_locals.get(pid).copied().unwrap_or(u32::MAX);
                hasher.update(norm.to_le_bytes());
                hasher.update(b",");
            }
            hasher.update(b":disp=");
            for &(pid, disp) in &arm.inout_dispositions {
                let norm = via_locals.get(&pid).copied().unwrap_or(u32::MAX);
                hasher.update(norm.to_le_bytes());
                hasher.update(match disp {
                    ViaStateDisposition::Carried => b":C,",
                    ViaStateDisposition::Omitted => b":O,",
                });
            }
        }
    }
    if let Some(vp) = &f.verify_policy {
        hasher.update(b":verify:");
        hasher.update(vp.contract_id.0.to_le_bytes());
        hasher.update(b":w=");
        if let Some(wf) = dctx.fn_map.get(&vp.witness_fn) {
            hasher.update(wf.name.as_bytes());
            hasher.update(b":");
        }
        let wd = get_or_compute_fn_digest(vp.witness_fn, dctx, memo, visiting);
        hasher.update(wd.as_bytes());
        hasher.update(b":fb=");
        if let Some(ff) = dctx.fn_map.get(&vp.fallback_fn) {
            hasher.update(ff.name.as_bytes());
            hasher.update(b":");
        }
        let fbd = get_or_compute_fn_digest(vp.fallback_fn, dctx, memo, visiting);
        hasher.update(fbd.as_bytes());
    }

    visiting.remove(&fid);
    let digest = hex_encode(&hasher.finalize());
    memo.insert(fid, digest.clone());
    digest
}

#[allow(clippy::too_many_arguments)]
fn compute_contract_digest(
    determinism: &Determinism,
    version: &Option<String>,
    params: &[SirParam],
    ret_ty: &ValType,
    requires: &[SirClause],
    ensures: &[SirEnsures],
    laws: &[SirLaw],
    decisions: &[DecisionCase],
    cid: ContractId,
    dctx: &DigestCtx<'_>,
    fn_digests: &BTreeMap<FnId, String>,
) -> String {
    let mut memo = fn_digests.clone();
    let mut visiting = BTreeSet::new();

    let mut hasher = Sha256::new();
    hasher.update(SIR_VERSION.as_bytes());
    hasher.update(format!(":contract:{determinism:?}:ver={version:?}:").as_bytes());
    let mut base_locals = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        base_locals.insert(p.id, idx as u32);
        hash_val_type(
            &p.ty,
            dctx,
            &mut memo,
            &mut visiting,
            &mut BTreeSet::new(),
            &mut hasher,
        );
        hasher.update(b",");
    }
    hasher.update(b"->");
    hash_val_type(
        ret_ty,
        dctx,
        &mut memo,
        &mut visiting,
        &mut BTreeSet::new(),
        &mut hasher,
    );

    for req in requires {
        let mut lm = base_locals.clone();
        let mut next = params.len() as u32;
        hasher.update(b":req:");
        hash_sir_expr(
            &req.expr,
            &mut lm,
            &mut next,
            dctx,
            &mut memo,
            &mut visiting,
            &mut hasher,
        );
    }

    for ens in ensures {
        let mut lm = base_locals.clone();
        let binder_idx = params.len() as u32;
        lm.insert(ens.binder_id, binder_idx);
        let mut next = binder_idx + 1;
        hasher.update(b":ens:");
        hash_sir_expr(
            &ens.expr,
            &mut lm,
            &mut next,
            dctx,
            &mut memo,
            &mut visiting,
            &mut hasher,
        );
    }

    for law in laws.iter().filter(|l| l.target_contract == cid) {
        let mut lm = BTreeMap::new();
        for (idx, p) in law.params.iter().enumerate() {
            lm.insert(p.id, idx as u32);
            hash_val_type(
                &p.ty,
                dctx,
                &mut memo,
                &mut visiting,
                &mut BTreeSet::new(),
                &mut hasher,
            );
        }
        let mut next = law.params.len() as u32;
        hasher.update(b":law:");
        for r in &law.requires {
            hash_sir_expr(
                &r.expr,
                &mut lm,
                &mut next,
                dctx,
                &mut memo,
                &mut visiting,
                &mut hasher,
            );
        }
        hash_sir_expr(
            &law.raw_body,
            &mut lm,
            &mut next,
            dctx,
            &mut memo,
            &mut visiting,
            &mut hasher,
        );
    }

    for dec in decisions.iter().filter(|d| d.target_contract == cid) {
        let mut lm = BTreeMap::new();
        let mut next = 0u32;
        hasher.update(b":dec:");
        hasher.update(dec.name.as_bytes());
        for inp in &dec.inputs {
            hash_sir_expr(
                inp,
                &mut lm,
                &mut next,
                dctx,
                &mut memo,
                &mut visiting,
                &mut hasher,
            );
        }
        match &dec.expect {
            DecisionExpect::Exact(expr) => {
                hasher.update(b":exact:");
                hash_sir_expr(
                    expr,
                    &mut lm,
                    &mut next,
                    dctx,
                    &mut memo,
                    &mut visiting,
                    &mut hasher,
                );
            }
            DecisionExpect::Where {
                binder_id,
                predicate,
                ..
            } => {
                hasher.update(b":where:");
                let binder_idx = next;
                next += 1;
                lm.insert(*binder_id, binder_idx);
                hash_sir_expr(
                    predicate,
                    &mut lm,
                    &mut next,
                    dctx,
                    &mut memo,
                    &mut visiting,
                    &mut hasher,
                );
            }
        }
    }

    hex_encode(&hasher.finalize())
}

fn hash_pattern(
    pat: &TypedPattern,
    locals: &mut BTreeMap<LocalId, u32>,
    next_idx: &mut u32,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
    hasher: &mut Sha256,
) {
    match pat {
        TypedPattern::Wildcard(_) => hasher.update(b"PW"),
        TypedPattern::Bind { id, ty, .. } => {
            let idx = *next_idx;
            *next_idx += 1;
            locals.insert(*id, idx);
            hasher.update(b"PB(");
            hasher.update(idx.to_le_bytes());
            hasher.update(b":");
            hash_val_type(ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b")");
        }
        TypedPattern::BoolLit(b, _) => hasher.update(if *b { b"PB1" } else { b"PB0" }),
        TypedPattern::IntLit(n, _) => hasher.update(format!("PI({n})").as_bytes()),
        TypedPattern::I64Lit(i, _) => hasher.update(format!("PI64({i})").as_bytes()),
        TypedPattern::U64Lit(u, _) => hasher.update(format!("PU({u})").as_bytes()),
        TypedPattern::U32Lit(u, _) => hasher.update(format!("PU32({u})").as_bytes()),
        TypedPattern::U8Lit(u, _) => hasher.update(format!("PU8({u})").as_bytes()),
        TypedPattern::BytesLit(b, _) => {
            hasher.update(format!("PBytes({}:", b.len()).as_bytes());
            hasher.update(b);
            hasher.update(b")");
        }
        TypedPattern::Tuple(ps, _) => {
            hasher.update(b"PT(");
            for p in ps {
                hash_pattern(p, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        TypedPattern::OptionSome(p, _) => {
            hasher.update(b"PSome(");
            hash_pattern(p, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedPattern::OptionNone(_) => hasher.update(b"PNone"),
        TypedPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
            ..
        } => {
            hasher.update(format!("PE({}:{variant_idx},", enum_id.0).as_bytes());
            if let Some(p) = payload {
                hash_pattern(p, locals, next_idx, dctx, memo, visiting, hasher);
            }
            hasher.update(b")");
        }
    }
}

fn hash_sir_expr(
    expr: &SirExpr,
    locals: &mut BTreeMap<LocalId, u32>,
    next_idx: &mut u32,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
    hasher: &mut Sha256,
) {
    match &expr.kind {
        TypedExprKind::IntLit(n) => hasher.update(format!("I({n})").as_bytes()),
        TypedExprKind::I64Lit(i) => hasher.update(format!("I64({i})").as_bytes()),
        TypedExprKind::U64Lit(u) => hasher.update(format!("U64({u})").as_bytes()),
        TypedExprKind::U32Lit(u) => hasher.update(format!("U32({u})").as_bytes()),
        TypedExprKind::U8Lit(u) => hasher.update(format!("U8({u})").as_bytes()),
        TypedExprKind::BytesLit(b) => {
            hasher.update(format!("Bytes({}:", b.len()).as_bytes());
            hasher.update(b);
            hasher.update(b")");
        }
        TypedExprKind::BoolLit(b) => hasher.update(if *b { b"B(1)" } else { b"B(0)" }),
        TypedExprKind::IntCast {
            expr: inner,
            from_ty,
            to_ty,
            checked,
        } => {
            hasher.update(format!("Cast({checked},").as_bytes());
            hash_val_type(from_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b"->");
            hash_val_type(to_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            hash_sir_expr(inner, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Local { id, .. } => {
            hasher.update(b"L(");
            let idx = locals.get(id).copied().unwrap_or(u32::MAX);
            hasher.update(idx.to_le_bytes());
            hasher.update(b")");
        }
        TypedExprKind::TupleLit(items) => {
            hasher.update(b"Tup(");
            for i in items {
                hash_sir_expr(i, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        TypedExprKind::TupleProj { tuple, index } => {
            hasher.update(format!("TProj({index},").as_bytes());
            hash_sir_expr(tuple, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::OptionSome { elem_ty, value } => {
            hasher.update(b"Some(");
            hash_val_type(elem_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            hash_sir_expr(value, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::OptionNone { elem_ty } => {
            hasher.update(b"None(");
            hash_val_type(elem_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b")");
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            hasher.update(b"List(");
            hash_val_type(elem_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            for i in items {
                hash_sir_expr(i, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            hasher.update(b"Map(");
            hash_val_type(key_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            hash_val_type(val_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            for (k, v) in entries {
                hash_sir_expr(k, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b":");
                hash_sir_expr(v, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        TypedExprKind::StructLit { id, fields } => {
            hasher.update(format!("SLit({},", id.0).as_bytes());
            if let Some(sdecl) = dctx.structs.get(id) {
                hash_val_type(
                    &ValType::Struct(*id, sdecl.name.clone()),
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b",");
            }
            for f in fields {
                hash_sir_expr(f, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        TypedExprKind::FieldProj {
            base,
            struct_id,
            field_idx,
            ..
        } => {
            hasher.update(format!("FProj({}:{field_idx},", struct_id.0).as_bytes());
            hash_sir_expr(base, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::EnumLit {
            id,
            variant_idx,
            payload,
        } => {
            hasher.update(format!("ELit({}:{variant_idx},", id.0).as_bytes());
            if let Some(edecl) = dctx.enums.get(id) {
                hash_val_type(
                    &ValType::Enum(*id, edecl.name.clone()),
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b",");
            }
            if let Some(p) = payload {
                hash_sir_expr(p, locals, next_idx, dctx, memo, visiting, hasher);
            }
            hasher.update(b")");
        }
        TypedExprKind::Unary { op, expr: inner } => {
            hasher.update(format!("Un({op:?},").as_bytes());
            hash_sir_expr(inner, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            hasher.update(format!("Bi({op:?},").as_bytes());
            hash_sir_expr(lhs, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b",");
            hash_sir_expr(rhs, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            hasher.update(b"If(");
            hash_sir_expr(cond, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b",");
            hash_sir_expr(then_branch, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b",");
            if let Some(eb) = else_branch {
                hash_sir_expr(eb, locals, next_idx, dctx, memo, visiting, hasher);
            } else {
                hasher.update(b"None");
            }
            hasher.update(b")");
        }
        TypedExprKind::Match { scrutinee, arms } => {
            hasher.update(b"Match(");
            hash_sir_expr(scrutinee, locals, next_idx, dctx, memo, visiting, hasher);
            for a in arms {
                let mut inner = locals.clone();
                hasher.update(b"|");
                hash_pattern(
                    &a.pattern, &mut inner, next_idx, dctx, memo, visiting, hasher,
                );
                if let Some(g) = &a.guard {
                    hasher.update(b"?");
                    hash_sir_expr(g, &mut inner, next_idx, dctx, memo, visiting, hasher);
                }
                hasher.update(b"=>");
                hash_sir_expr(&a.body, &mut inner, next_idx, dctx, memo, visiting, hasher);
            }
            hasher.update(b")");
        }
        TypedExprKind::Call { target, args, .. } => {
            hasher.update(b"Call(");
            match target {
                CallTarget::Function(fid) => {
                    let d = get_or_compute_fn_digest(*fid, dctx, memo, visiting);
                    hasher.update(d.as_bytes());
                }
                CallTarget::Contract(_) => {
                    hasher.update(b"$self_contract");
                }
            }
            for a in args {
                hasher.update(if a.is_inout {
                    b",inout:".as_slice()
                } else {
                    b",".as_slice()
                });
                hash_sir_expr(&a.expr, locals, next_idx, dctx, memo, visiting, hasher);
            }
            hasher.update(b")");
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a) => {
                hasher.update(b"LLen(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListIsEmpty(a) => {
                hasher.update(b"LEmpty(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListGet { list, index } => {
                hasher.update(b"LGet(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(index, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListContains { list, elem } => {
                hasher.update(b"LHas(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(elem, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListPush { list, elem } => {
                hasher.update(b"LPush(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(elem, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListSumInt(a) => {
                hasher.update(b"LSum(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListMap { list, param, body } => {
                hasher.update(b"LMap(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b":");
                hash_val_type(
                    &param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b":");
                let mut inner = locals.clone();
                let idx = *next_idx;
                *next_idx += 1;
                inner.insert(param.id, idx);
                hash_sir_expr(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListFilter { list, param, body } => {
                hasher.update(b"LFilter(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b":");
                hash_val_type(
                    &param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b":");
                let mut inner = locals.clone();
                let idx = *next_idx;
                *next_idx += 1;
                inner.insert(param.id, idx);
                hash_sir_expr(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                hasher.update(b"LFold(");
                hash_sir_expr(list, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(init, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b":");
                hash_val_type(
                    &acc_param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b",");
                hash_val_type(
                    &elem_param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b":");
                let mut inner = locals.clone();
                let i1 = *next_idx;
                let i2 = i1 + 1;
                *next_idx += 2;
                inner.insert(acc_param.id, i1);
                inner.insert(elem_param.id, i2);
                hash_sir_expr(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapLen(a) => {
                hasher.update(b"MLen(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapContains { map, key } => {
                hasher.update(b"MHas(");
                hash_sir_expr(map, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(key, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapGet { map, key } => {
                hasher.update(b"MGet(");
                hash_sir_expr(map, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(key, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                hasher.update(b"MIns(");
                hash_sir_expr(map, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(key, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(val, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapRemove { map, key } => {
                hasher.update(b"MRem(");
                hash_sir_expr(map, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(key, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapKeys(a) => {
                hasher.update(b"MKeys(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapValues(a) => {
                hasher.update(b"MVals(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                hasher.update(b"MMapV(");
                hash_sir_expr(map, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b":");
                hash_val_type(
                    &key_param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b",");
                hash_val_type(
                    &val_param.ty,
                    dctx,
                    memo,
                    visiting,
                    &mut BTreeSet::new(),
                    hasher,
                );
                hasher.update(b":");
                let mut inner = locals.clone();
                let i1 = *next_idx;
                let i2 = i1 + 1;
                *next_idx += 2;
                inner.insert(key_param.id, i1);
                inner.insert(val_param.id, i2);
                hash_sir_expr(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesLen(a) => {
                hasher.update(b"BLen(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesIsEmpty(a) => {
                hasher.update(b"BEmpty(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesGet { bytes, index } => {
                hasher.update(b"BGet(");
                hash_sir_expr(bytes, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(index, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesSlice { bytes, start, end } => {
                hasher.update(b"BSlice(");
                hash_sir_expr(bytes, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(start, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b",");
                hash_sir_expr(end, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesToList(a) => {
                hasher.update(b"BToList(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            TypedContainerOp::BytesFromList(a) => {
                hasher.update(b"BFromList(");
                hash_sir_expr(a, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
        },
        TypedExprKind::Quantifier {
            kind,
            pattern,
            elem_ty,
            coll,
            body,
        } => {
            hasher.update(format!("Q({kind:?},").as_bytes());
            hash_val_type(elem_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",");
            hash_sir_expr(coll, locals, next_idx, dctx, memo, visiting, hasher);
            let mut inner = locals.clone();
            hash_pattern(pattern, &mut inner, next_idx, dctx, memo, visiting, hasher);
            hash_sir_expr(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Return { value } => {
            hasher.update(b"Ret(");
            hash_sir_expr(value, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::CheckedCheck {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => {
            hasher.update(b"ChkCheck(");
            hash_val_type(inner_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",pred=");
            hasher.update(pred_name.as_bytes());
            hasher.update(b"#");
            let pd = get_or_compute_fn_digest(*pred_id, dctx, memo, visiting);
            hasher.update(pd.as_bytes());
            hasher.update(b",");
            hash_sir_expr(inner, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::CheckedFromProved {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => {
            hasher.update(b"ChkFromProved(");
            hash_val_type(inner_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",pred=");
            hasher.update(pred_name.as_bytes());
            hasher.update(b"#");
            let pd = get_or_compute_fn_digest(*pred_id, dctx, memo, visiting);
            hasher.update(pd.as_bytes());
            hasher.update(b",");
            hash_sir_expr(inner, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::CheckedValue {
            inner_ty,
            pred_id,
            pred_name,
            expr: inner,
        } => {
            hasher.update(b"ChkVal(");
            hash_val_type(inner_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
            hasher.update(b",pred=");
            hasher.update(pred_name.as_bytes());
            hasher.update(b"#");
            let pd = get_or_compute_fn_digest(*pred_id, dctx, memo, visiting);
            hasher.update(pd.as_bytes());
            hasher.update(b",");
            hash_sir_expr(inner, locals, next_idx, dctx, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Block { stmts, tail } => {
            if stmts.is_empty()
                && let Some(t) = tail
            {
                hash_sir_expr(t, locals, next_idx, dctx, memo, visiting, hasher);
                return;
            }
            let mut block_locals = locals.clone();
            hasher.update(b"Blk(");
            hash_sir_stmts(
                stmts,
                &mut block_locals,
                next_idx,
                dctx,
                memo,
                visiting,
                hasher,
            );
            if let Some(t) = tail {
                hasher.update(b"Tail(");
                hash_sir_expr(t, &mut block_locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b")");
            }
            hasher.update(b")");
        }
    }
}

fn hash_sir_stmts(
    stmts: &[TypedStmt],
    locals: &mut BTreeMap<LocalId, u32>,
    next_idx: &mut u32,
    dctx: &DigestCtx<'_>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
    hasher: &mut Sha256,
) {
    for s in stmts {
        match s {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                ..
            } => {
                hasher.update(if *mutable {
                    b"LetM(".as_slice()
                } else {
                    b"Let(".as_slice()
                });
                hash_val_type(ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
                hasher.update(b",");
                hash_sir_expr(value, locals, next_idx, dctx, memo, visiting, hasher);
                let idx = *next_idx;
                *next_idx += 1;
                locals.insert(*id, idx);
                hasher.update(b");");
            }
            TypedStmt::Assign { id, value, .. } => {
                hasher.update(b"Asg(");
                let idx = locals.get(id).copied().unwrap_or(u32::MAX);
                hasher.update(idx.to_le_bytes());
                hash_sir_expr(value, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b");");
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                ..
            } => {
                hasher.update(b"For(");
                hash_val_type(elem_ty, dctx, memo, visiting, &mut BTreeSet::new(), hasher);
                hasher.update(b",");
                hash_sir_expr(iter, locals, next_idx, dctx, memo, visiting, hasher);
                let mut inner = locals.clone();
                hash_pattern(pattern, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hash_sir_stmts(body, &mut inner, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b");");
            }
            TypedStmt::Expr { expr: e, .. } => {
                hasher.update(b"Stmt(");
                hash_sir_expr(e, locals, next_idx, dctx, memo, visiting, hasher);
                hasher.update(b");");
            }
        }
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

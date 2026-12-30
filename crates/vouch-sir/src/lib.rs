use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use vouch_front::ast::{Determinism, FnFlavor, ValType, Visibility};
use vouch_front::check_sources;
use vouch_front::sema::{
    CallEventId, CallTarget, ContractId, DecisionId, FnId, FnRole, LawId, LocalId, TypedContract,
    TypedEnsures, TypedExprKind, TypedFunction, TypedProgram, TypedStmt,
};
use vouch_front::span::{DiagCode, Diagnostic, SourceMap, Span};

pub const SIR_VERSION: &str = "sir-s0-v1";

pub use vouch_front::sema::{
    CallEventId as SirCallEventId, CallTarget as SirCallTarget, ContractId as SirContractId,
    DecisionId as SirDecisionId, FnId as SirFnId, FnRole as SirFnRole, LawId as SirLawId,
    LocalId as SirLocalId, TypedExpr as SirExpr, TypedExprKind as SirExprKind,
    TypedParam as SirParam, TypedStmt as SirStmt,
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
    pub semantic_digest: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ContractCallEvent {
    pub event_id: CallEventId,
    pub args: Vec<SirExpr>,
    pub span: Span,
}

/// Mechanical classification of a `law ... for C` (Architecture v5 §3.2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum NormalizedLawKind {
    /// Single-point law where every law parameter maps directly to a contract input slot
    /// and any remaining contract input slots are closed constant expressions.
    /// Evaluable directly inside S0 `probe` on `(x, y)` without inverse search!
    Pointwise {
        /// For each contract input slot `i`, either binds a `LocalId` from `law.params`
        /// or asserts equality against a closed constant `SirExpr`.
        slot_bindings: Vec<SlotPattern>,
        result_binder: LocalId,
        requires: Vec<SirClause>,
        predicate: SirExpr,
    },
    /// Single call site whose arguments apply a non-invertible transformation (e.g. `abs(x * 2)`),
    /// omitted from S0 `probe` (reported in `omitted_laws`) and evaluated over `law.params` in `check`.
    SingleCallUninverted,
    /// Two or more potentially distinct call argument tuples (`H_C(f)` hyperproperty),
    /// omitted from S0 `probe` (reported in `omitted_laws`) and evaluated over `law.params` in `check`.
    CrossInput,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SlotPattern {
    BindParam(LocalId),
    ClosedConst(SirExpr),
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
    pub expect: SirExpr,
    pub rationale: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SirModule {
    pub contracts: Vec<SirContract>,
    pub functions: Vec<SirFunction>,
    pub laws: Vec<SirLaw>,
    pub decisions: Vec<DecisionCase>,
}

impl SirModule {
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

/// Compile one or more `.vch` source buffers into a typed, normalized `SirModule`.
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

    // 1. Compute semantic digests of functions (alpha-normalized; cyclic functions fall back to structural local hash).
    let fn_map: BTreeMap<FnId, &TypedFunction> = prog.functions.iter().map(|f| (f.id, f)).collect();
    let mut fn_digests: BTreeMap<FnId, String> = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    for f in &prog.functions {
        compute_fn_digest(f.id, &fn_map, &mut fn_digests, &mut visiting);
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
            semantic_digest: fn_digests[&f.id].clone(),
            span: f.span,
        })
        .collect();

    let contract_meta: BTreeMap<ContractId, &TypedContract> =
        prog.contracts.iter().map(|c| (c.id, c)).collect();

    // 2. Normalize and classify Laws (v5 §3.2).
    let mut laws = Vec::new();
    for l in prog.laws {
        let target_c = contract_meta[&l.target_contract];
        let mut events = Vec::new();
        for req in &l.requires {
            collect_contract_calls(req, l.target_contract, &mut events);
        }
        collect_contract_calls(&l.body, l.target_contract, &mut events);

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

        if target_c.determinism == Determinism::Nondet && events.len() > 1 {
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

        // Group call events by structural argument equivalence (for @deterministic targets).
        let first_args = &events[0].args;
        let all_same_args = events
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
                    predicate,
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

    // 3. Lower Decisions.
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

    // 4. Assemble SirContracts and compute alpha-normalized contract digests
    //    (strictly independent of ordinary `implements` candidates!).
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
        contracts,
        functions,
        laws,
        decisions,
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

fn collect_contract_calls(expr: &SirExpr, target: ContractId, out: &mut Vec<ContractCallEvent>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. } => {}
        TypedExprKind::Unary { expr: inner, .. } | TypedExprKind::Return { value: inner } => {
            collect_contract_calls(inner, target, out)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_contract_calls(lhs, target, out);
            collect_contract_calls(rhs, target, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_contract_calls(cond, target, out);
            collect_contract_calls(then_branch, target, out);
            if let Some(eb) = else_branch {
                collect_contract_calls(eb, target, out);
            }
        }
        TypedExprKind::Call {
            event_id,
            target: call_t,
            args,
            ..
        } => {
            for a in args {
                collect_contract_calls(a, target, out);
            }
            if *call_t == CallTarget::Contract(target) {
                out.push(ContractCallEvent {
                    event_id: *event_id,
                    args: args.clone(),
                    span: expr.span,
                });
            }
        }
        TypedExprKind::Block { stmts, tail } => {
            for s in stmts {
                match s {
                    TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                        collect_contract_calls(value, target, out)
                    }
                    TypedStmt::Expr { expr: e, .. } => collect_contract_calls(e, target, out),
                }
            }
            if let Some(t) = tail {
                collect_contract_calls(t, target, out);
            }
        }
    }
}

fn args_structurally_equal(a: &[SirExpr], b: &[SirExpr]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| expr_structurally_equal(x, y))
}

fn expr_structurally_equal(a: &SirExpr, b: &SirExpr) -> bool {
    match (&a.kind, &b.kind) {
        (TypedExprKind::IntLit(x), TypedExprKind::IntLit(y)) => x == y,
        (TypedExprKind::U64Lit(x), TypedExprKind::U64Lit(y)) => x == y,
        (TypedExprKind::BoolLit(x), TypedExprKind::BoolLit(y)) => x == y,
        (TypedExprKind::Local { id: x, .. }, TypedExprKind::Local { id: y, .. }) => x == y,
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
            TypedExprKind::If {
                cond: cx,
                then_branch: tx,
                else_branch: ex,
            },
            TypedExprKind::If {
                cond: cy,
                then_branch: ty,
                else_branch: ey,
            },
        ) => {
            expr_structurally_equal(cx, cy)
                && expr_structurally_equal(tx, ty)
                && match (ex, ey) {
                    (Some(ex), Some(ey)) => expr_structurally_equal(ex, ey),
                    (None, None) => true,
                    _ => false,
                }
        }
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
        ) => tx == ty && args_structurally_equal(ax, ay),
        _ => false,
    }
}

fn expr_mentions_any_local(expr: &SirExpr, locals: &BTreeSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_) | TypedExprKind::U64Lit(_) | TypedExprKind::BoolLit(_) => false,
        TypedExprKind::Local { id, .. } => locals.contains(id),
        TypedExprKind::Unary { expr: inner, .. } | TypedExprKind::Return { value: inner } => {
            expr_mentions_any_local(inner, locals)
        }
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
        TypedExprKind::Call { args, .. } => args.iter().any(|a| expr_mentions_any_local(a, locals)),
        TypedExprKind::Block { stmts, tail } => {
            stmts.iter().any(|s| match s {
                TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                    expr_mentions_any_local(value, locals)
                }
                TypedStmt::Expr { expr: e, .. } => expr_mentions_any_local(e, locals),
            }) || tail
                .as_ref()
                .is_some_and(|t| expr_mentions_any_local(t, locals))
        }
    }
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
                // Same law param used twice, e.g. `f(u, u)` -> still a valid diagonal guard if desired,
                // but keep injective in S0.1/S0.2 for simplicity.
                return None;
            }
            slots.push(SlotPattern::BindParam(*id));
            continue;
        }
        if !expr_mentions_any_local(arg, &param_ids) {
            slots.push(SlotPattern::ClosedConst(arg.clone()));
        } else {
            return None;
        }
    }

    // Every law parameter must be bound by an input slot so there are no free unquantified law vars.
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
    let kind = match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. } => return expr.clone(),
        TypedExprKind::Unary { op, expr: inner } => TypedExprKind::Unary {
            op: *op,
            expr: Box::new(replace_contract_calls(
                inner,
                target,
                replacement_local,
                ret_ty,
            )),
        },
        TypedExprKind::Binary { op, lhs, rhs } => TypedExprKind::Binary {
            op: *op,
            lhs: Box::new(replace_contract_calls(
                lhs,
                target,
                replacement_local,
                ret_ty,
            )),
            rhs: Box::new(replace_contract_calls(
                rhs,
                target,
                replacement_local,
                ret_ty,
            )),
        },
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => TypedExprKind::If {
            cond: Box::new(replace_contract_calls(
                cond,
                target,
                replacement_local,
                ret_ty,
            )),
            then_branch: Box::new(replace_contract_calls(
                then_branch,
                target,
                replacement_local,
                ret_ty,
            )),
            else_branch: else_branch.as_ref().map(|eb| {
                Box::new(replace_contract_calls(
                    eb,
                    target,
                    replacement_local,
                    ret_ty,
                ))
            }),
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
                    .map(|a| replace_contract_calls(a, target, replacement_local, ret_ty))
                    .collect(),
            }
        }
        TypedExprKind::Return { value } => TypedExprKind::Return {
            value: Box::new(replace_contract_calls(
                value,
                target,
                replacement_local,
                ret_ty,
            )),
        },
        TypedExprKind::Block { stmts, tail } => TypedExprKind::Block {
            stmts: stmts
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
                        value: replace_contract_calls(value, target, replacement_local, ret_ty),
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
                        value: replace_contract_calls(value, target, replacement_local, ret_ty),
                        span: *span,
                    },
                    TypedStmt::Expr { expr: e, span } => TypedStmt::Expr {
                        expr: replace_contract_calls(e, target, replacement_local, ret_ty),
                        span: *span,
                    },
                })
                .collect(),
            tail: tail
                .as_ref()
                .map(|t| Box::new(replace_contract_calls(t, target, replacement_local, ret_ty))),
        },
    };
    SirExpr {
        kind,
        ty: expr.ty.clone(),
        diverges: expr.diverges,
        span: expr.span,
    }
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
    }
    for l in &prog.laws {
        for p in &l.params {
            m = m.max(p.id.0);
        }
    }
    m + 1000
}

fn compute_fn_digest(
    fid: FnId,
    fn_map: &BTreeMap<FnId, &TypedFunction>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
) -> String {
    if let Some(d) = memo.get(&fid) {
        return d.clone();
    }
    let f = fn_map[&fid];
    if !visiting.insert(fid) {
        return format!("cyclic-fn-{}", f.name);
    }

    let mut hasher = Sha256::new();
    hasher.update(SIR_VERSION.as_bytes());
    hasher.update(format!(":fn:{:?}:ver={:?}:", f.flavor, f.version).as_bytes());
    let mut local_map = BTreeMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        local_map.insert(p.id, idx as u32);
        hasher.update(p.ty.to_string().as_bytes());
        hasher.update(b",");
    }
    hasher.update(b"->");
    hasher.update(f.ret_ty.to_string().as_bytes());
    let mut next_idx = f.params.len() as u32;
    for r in &f.requires {
        hasher.update(b":req:");
        hash_sir_expr(
            r,
            &mut local_map,
            &mut next_idx,
            fn_map,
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
        fn_map,
        memo,
        visiting,
        &mut hasher,
    );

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
    fn_digests: &BTreeMap<FnId, String>,
) -> String {
    let empty_fn_map = BTreeMap::new();
    let mut memo = fn_digests.clone();
    let mut visiting = BTreeSet::new();

    let mut hasher = Sha256::new();
    hasher.update(SIR_VERSION.as_bytes());
    hasher.update(format!(":contract:{determinism:?}:ver={version:?}:").as_bytes());
    let mut base_locals = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        base_locals.insert(p.id, idx as u32);
        hasher.update(p.ty.to_string().as_bytes());
        hasher.update(b",");
    }
    hasher.update(b"->");
    hasher.update(ret_ty.to_string().as_bytes());

    for req in requires {
        let mut lm = base_locals.clone();
        let mut next = params.len() as u32;
        hasher.update(b":req:");
        hash_sir_expr(
            &req.expr,
            &mut lm,
            &mut next,
            &empty_fn_map,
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
            &empty_fn_map,
            &mut memo,
            &mut visiting,
            &mut hasher,
        );
    }

    for law in laws.iter().filter(|l| l.target_contract == cid) {
        let mut lm = BTreeMap::new();
        for (idx, p) in law.params.iter().enumerate() {
            lm.insert(p.id, idx as u32);
            hasher.update(p.ty.to_string().as_bytes());
        }
        let mut next = law.params.len() as u32;
        hasher.update(b":law:");
        for r in &law.requires {
            hash_sir_expr(
                &r.expr,
                &mut lm,
                &mut next,
                &empty_fn_map,
                &mut memo,
                &mut visiting,
                &mut hasher,
            );
        }
        hash_sir_expr(
            &law.raw_body,
            &mut lm,
            &mut next,
            &empty_fn_map,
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
                &empty_fn_map,
                &mut memo,
                &mut visiting,
                &mut hasher,
            );
        }
        hash_sir_expr(
            &dec.expect,
            &mut lm,
            &mut next,
            &empty_fn_map,
            &mut memo,
            &mut visiting,
            &mut hasher,
        );
    }

    hex_encode(&hasher.finalize())
}

fn hash_sir_expr(
    expr: &SirExpr,
    locals: &mut BTreeMap<LocalId, u32>,
    next_idx: &mut u32,
    fn_map: &BTreeMap<FnId, &TypedFunction>,
    memo: &mut BTreeMap<FnId, String>,
    visiting: &mut BTreeSet<FnId>,
    hasher: &mut Sha256,
) {
    match &expr.kind {
        TypedExprKind::IntLit(n) => {
            hasher.update(b"I(");
            hasher.update(n.to_string().as_bytes());
            hasher.update(b")");
        }
        TypedExprKind::U64Lit(u) => {
            hasher.update(b"U64(");
            hasher.update(u.to_le_bytes());
            hasher.update(b")");
        }
        TypedExprKind::BoolLit(b) => {
            hasher.update(if *b { b"B(1)" } else { b"B(0)" });
        }
        TypedExprKind::Local { id, .. } => {
            hasher.update(b"L(");
            let idx = locals.get(id).copied().unwrap_or(u32::MAX);
            hasher.update(idx.to_le_bytes());
            hasher.update(b")");
        }
        TypedExprKind::Unary { op, expr: inner } => {
            hasher.update(format!("Un({op:?},").as_bytes());
            hash_sir_expr(inner, locals, next_idx, fn_map, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            hasher.update(format!("Bi({op:?},").as_bytes());
            hash_sir_expr(lhs, locals, next_idx, fn_map, memo, visiting, hasher);
            hasher.update(b",");
            hash_sir_expr(rhs, locals, next_idx, fn_map, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            hasher.update(b"If(");
            hash_sir_expr(cond, locals, next_idx, fn_map, memo, visiting, hasher);
            hasher.update(b",");
            hash_sir_expr(
                then_branch,
                locals,
                next_idx,
                fn_map,
                memo,
                visiting,
                hasher,
            );
            hasher.update(b",");
            if let Some(eb) = else_branch {
                hash_sir_expr(eb, locals, next_idx, fn_map, memo, visiting, hasher);
            } else {
                hasher.update(b"None");
            }
            hasher.update(b")");
        }
        TypedExprKind::Call { target, args, .. } => {
            hasher.update(b"Call(");
            match target {
                CallTarget::Function(fid) => {
                    let d = if let Some(d) = memo.get(fid) {
                        d.clone()
                    } else if fn_map.contains_key(fid) {
                        compute_fn_digest(*fid, fn_map, memo, visiting)
                    } else {
                        format!("fn-{}", fid.0)
                    };
                    hasher.update(d.as_bytes());
                }
                CallTarget::Contract(_) => {
                    // Self-contract reference in Law (alpha-invariant to contract rename!)
                    hasher.update(b"$self_contract");
                }
            }
            for a in args {
                hasher.update(b",");
                hash_sir_expr(a, locals, next_idx, fn_map, memo, visiting, hasher);
            }
            hasher.update(b")");
        }
        TypedExprKind::Return { value } => {
            hasher.update(b"Ret(");
            hash_sir_expr(value, locals, next_idx, fn_map, memo, visiting, hasher);
            hasher.update(b")");
        }
        TypedExprKind::Block { stmts, tail } => {
            // Unwrap trivial single-tail block `{ expr }` so `{ x }` and `x` normalize identically!
            if stmts.is_empty()
                && let Some(t) = tail
            {
                hash_sir_expr(t, locals, next_idx, fn_map, memo, visiting, hasher);
                return;
            }
            let mut block_locals = locals.clone();
            hasher.update(b"Blk(");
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
                        hasher.update(ty.to_string().as_bytes());
                        hash_sir_expr(
                            value,
                            &mut block_locals,
                            next_idx,
                            fn_map,
                            memo,
                            visiting,
                            hasher,
                        );
                        let idx = *next_idx;
                        *next_idx += 1;
                        block_locals.insert(*id, idx);
                        hasher.update(b");");
                    }
                    TypedStmt::Assign { id, value, .. } => {
                        hasher.update(b"Asg(");
                        let idx = block_locals.get(id).copied().unwrap_or(u32::MAX);
                        hasher.update(idx.to_le_bytes());
                        hash_sir_expr(
                            value,
                            &mut block_locals,
                            next_idx,
                            fn_map,
                            memo,
                            visiting,
                            hasher,
                        );
                        hasher.update(b");");
                    }
                    TypedStmt::Expr { expr: e, .. } => {
                        hasher.update(b"Stmt(");
                        hash_sir_expr(
                            e,
                            &mut block_locals,
                            next_idx,
                            fn_map,
                            memo,
                            visiting,
                            hasher,
                        );
                        hasher.update(b");");
                    }
                }
            }
            if let Some(t) = tail {
                hasher.update(b"Tail(");
                hash_sir_expr(
                    t,
                    &mut block_locals,
                    next_idx,
                    fn_map,
                    memo,
                    visiting,
                    hasher,
                );
                hasher.update(b")");
            }
            hasher.update(b")");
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

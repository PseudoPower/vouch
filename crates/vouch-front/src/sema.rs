use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use serde::{Deserialize, Serialize};

use crate::ast::*;
use crate::span::{DiagCode, Diagnostic, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ContractId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FnId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct LawId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DecisionId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct LocalId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct CallEventId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CallTarget {
    Function(FnId),
    Contract(ContractId),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedParam {
    pub id: LocalId,
    pub name: String,
    pub ty: ValType,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypedStmt {
    Let {
        id: LocalId,
        name: String,
        mutable: bool,
        ty: ValType,
        value: TypedExpr,
        span: Span,
    },
    Assign {
        id: LocalId,
        name: String,
        value: TypedExpr,
        span: Span,
    },
    Expr {
        expr: TypedExpr,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedExpr {
    pub kind: TypedExprKind,
    pub ty: Option<ValType>, // None only for statement-only `if` without `else`
    pub diverges: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypedExprKind {
    IntLit(BigInt),
    U64Lit(u64),
    BoolLit(bool),
    Local {
        id: LocalId,
        name: String,
    },
    Unary {
        op: UnaryOp,
        expr: Box<TypedExpr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<TypedExpr>,
        rhs: Box<TypedExpr>,
    },
    If {
        cond: Box<TypedExpr>,
        then_branch: Box<TypedExpr>,
        else_branch: Option<Box<TypedExpr>>,
    },
    Call {
        event_id: CallEventId,
        target: CallTarget,
        callee_name: String,
        args: Vec<TypedExpr>,
    },
    Return {
        value: Box<TypedExpr>,
    },
    Block {
        stmts: Vec<TypedStmt>,
        tail: Option<Box<TypedExpr>>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedEnsures {
    pub binder_id: LocalId,
    pub binder_name: String,
    pub expr: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedContract {
    pub id: ContractId,
    pub determinism: Determinism,
    pub vis: Visibility,
    pub name: String,
    pub version: Option<String>,
    pub params: Vec<TypedParam>,
    pub ret_ty: ValType,
    pub requires: Vec<TypedExpr>,
    pub ensures: Vec<TypedEnsures>,
    pub is_spec_sugar: bool,
    pub spec_body_fn: Option<FnId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FnRole {
    SpecBody(ContractId),
    Candidate(ContractId),
    Standalone,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedFunction {
    pub id: FnId,
    pub vis: Visibility,
    pub flavor: FnFlavor,
    pub role: FnRole,
    pub name: String,
    pub version: Option<String>,
    pub params: Vec<TypedParam>,
    pub ret_ty: ValType,
    pub requires: Vec<TypedExpr>,
    pub body: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedLaw {
    pub id: LawId,
    pub name: String,
    pub params: Vec<TypedParam>,
    pub target_contract: ContractId,
    pub target_version: Option<String>,
    pub requires: Vec<TypedExpr>,
    pub body: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedDecision {
    pub id: DecisionId,
    pub name: String,
    pub target_contract: ContractId,
    pub target_version: Option<String>,
    pub inputs: Vec<TypedExpr>,
    pub expect: TypedExpr,
    pub rationale: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct TypedProgram {
    pub contracts: Vec<TypedContract>,
    pub functions: Vec<TypedFunction>,
    pub laws: Vec<TypedLaw>,
    pub decisions: Vec<TypedDecision>,
}

#[derive(Debug, Clone)]
struct ContractSig {
    id: ContractId,
    name: String,
    version: Option<String>,
    param_tys: Vec<ValType>,
    ret_ty: ValType,
    spec_body_fn: Option<FnId>,
}

#[derive(Debug, Clone)]
struct FnSig {
    id: FnId,
    param_tys: Vec<ValType>,
    ret_ty: ValType,
}

#[derive(Debug, Clone)]
struct LocalBinding {
    id: LocalId,
    ty: ValType,
    mutable: bool,
}

#[derive(Debug, Clone, Copy)]
struct CheckCtx<'a> {
    ret_ty: Option<&'a ValType>,
    law_target: Option<ContractId>,
}

pub fn resolve_and_typecheck(files: &[FileAst]) -> Result<TypedProgram, Vec<Diagnostic>> {
    let mut checker = Checker::default();
    checker.collect_signatures(files);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.check_bodies(files);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    Ok(checker.program)
}

#[derive(Default)]
struct Checker {
    next_contract_id: u32,
    next_fn_id: u32,
    next_law_id: u32,
    next_decision_id: u32,
    next_local_id: u32,
    next_call_event_id: u32,

    top_names: BTreeMap<String, Span>,
    contract_sigs: BTreeMap<String, ContractSig>,
    contract_sigs_by_id: BTreeMap<ContractId, ContractSig>,
    fn_sigs: BTreeMap<String, FnSig>,

    diags: Vec<Diagnostic>,
    program: TypedProgram,
}

impl Checker {
    fn alloc_local(&mut self) -> LocalId {
        let id = LocalId(self.next_local_id);
        self.next_local_id += 1;
        id
    }

    fn alloc_call_event(&mut self) -> CallEventId {
        let id = CallEventId(self.next_call_event_id);
        self.next_call_event_id += 1;
        id
    }

    fn resolve_type(&mut self, ty: &TypeAst) -> Option<ValType> {
        match ty.name.as_str() {
            "Int" => Some(ValType::Int),
            "Bool" | "bool" => Some(ValType::Bool),
            "u64" => Some(ValType::U64),
            other => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown type '{other}'"),
                    Some(ty.span),
                ));
                None
            }
        }
    }

    fn register_top_name(&mut self, name: &str, span: Span) -> bool {
        if self.top_names.contains_key(name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("duplicate top-level symbol '{name}'"),
                Some(span),
            ));
            false
        } else {
            self.top_names.insert(name.to_string(), span);
            true
        }
    }

    fn collect_signatures(&mut self, files: &[FileAst]) {
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::Contract(c) => {
                        if !self.register_top_name(&c.name, c.name_span) {
                            continue;
                        }
                        let mut param_tys = Vec::new();
                        for p in &c.params {
                            if let Some(t) = self.resolve_type(&p.ty) {
                                param_tys.push(t);
                            }
                        }
                        let Some(ret_ty) = self.resolve_type(&c.ret_ty) else {
                            continue;
                        };
                        let cid = ContractId(self.next_contract_id);
                        self.next_contract_id += 1;
                        let sig = ContractSig {
                            id: cid,
                            name: c.name.clone(),
                            version: c.version.clone(),
                            param_tys,
                            ret_ty,
                            spec_body_fn: None,
                        };
                        self.contract_sigs.insert(c.name.clone(), sig.clone());
                        self.contract_sigs_by_id.insert(cid, sig);
                    }
                    ItemAst::Spec(s) => {
                        if !self.register_top_name(&s.name, s.name_span) {
                            continue;
                        }
                        let mut param_tys = Vec::new();
                        for p in &s.params {
                            if let Some(t) = self.resolve_type(&p.ty) {
                                param_tys.push(t);
                            }
                        }
                        let Some(ret_ty) = self.resolve_type(&s.ret_ty) else {
                            continue;
                        };
                        let cid = ContractId(self.next_contract_id);
                        self.next_contract_id += 1;
                        let fid = FnId(self.next_fn_id);
                        self.next_fn_id += 1;
                        let body_name = format!("{}$body", s.name);
                        let csig = ContractSig {
                            id: cid,
                            name: s.name.clone(),
                            version: s.version.clone(),
                            param_tys: param_tys.clone(),
                            ret_ty: ret_ty.clone(),
                            spec_body_fn: Some(fid),
                        };
                        let fsig = FnSig {
                            id: fid,
                            param_tys,
                            ret_ty,
                        };
                        self.contract_sigs.insert(s.name.clone(), csig.clone());
                        self.contract_sigs_by_id.insert(cid, csig);
                        self.fn_sigs.insert(body_name, fsig.clone());
                        // Outside `law ... for <spec>`, `<spec>(...)` calls `<spec>$body`.
                        self.fn_sigs.insert(s.name.clone(), fsig);
                    }
                    ItemAst::Function(f) => {
                        if !self.register_top_name(&f.name, f.name_span) {
                            continue;
                        }
                        let mut param_tys = Vec::new();
                        for p in &f.params {
                            if let Some(t) = self.resolve_type(&p.ty) {
                                param_tys.push(t);
                            }
                        }
                        let Some(ret_ty) = self.resolve_type(&f.ret_ty) else {
                            continue;
                        };
                        let fid = FnId(self.next_fn_id);
                        self.next_fn_id += 1;
                        self.fn_sigs.insert(
                            f.name.clone(),
                            FnSig {
                                id: fid,
                                param_tys,
                                ret_ty,
                            },
                        );
                    }
                    ItemAst::Law(l) => {
                        let _ = self.register_top_name(&l.name, l.name_span);
                    }
                    ItemAst::Decision(d) => {
                        let _ = self.register_top_name(&d.name, d.name_span);
                    }
                }
            }
        }
    }

    fn build_params(
        &mut self,
        params: &[ParamAst],
    ) -> (Vec<TypedParam>, BTreeMap<String, LocalBinding>) {
        let mut out = Vec::new();
        let mut scope = BTreeMap::new();
        for p in params {
            let Some(ty) = self.resolve_type(&p.ty) else {
                continue;
            };
            if scope.contains_key(&p.name) {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0201DuplicateSymbol,
                    format!("duplicate parameter '{}'", p.name),
                    Some(p.name_span),
                ));
                continue;
            }
            let id = self.alloc_local();
            scope.insert(
                p.name.clone(),
                LocalBinding {
                    id,
                    ty: ty.clone(),
                    mutable: false,
                },
            );
            out.push(TypedParam {
                id,
                name: p.name.clone(),
                ty,
                span: p.span,
            });
        }
        (out, scope)
    }

    fn check_version_compat(
        &mut self,
        contract: &ContractSig,
        requested: &Option<String>,
        span: Span,
    ) -> bool {
        if let (Some(cver), Some(rver)) = (&contract.version, requested)
            && cver != rver
        {
            self.diags.push(Diagnostic::new(
                DiagCode::E0210VersionMismatch,
                format!(
                    "contract '{}' has version '@{}', but '@{}' was referenced",
                    contract.name, cver, rver
                ),
                Some(span),
            ));
            return false;
        }
        true
    }

    fn check_bodies(&mut self, files: &[FileAst]) {
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::Contract(c) => self.check_contract(c),
                    ItemAst::Spec(s) => self.check_spec(s),
                    ItemAst::Function(f) => self.check_function(f),
                    ItemAst::Law(l) => self.check_law(l),
                    ItemAst::Decision(d) => self.check_decision(d),
                }
            }
        }
    }

    fn check_contract(&mut self, c: &ContractAst) {
        let Some(sig) = self.contract_sigs.get(&c.name).cloned() else {
            return;
        };
        let (params, scope) = self.build_params(&c.params);
        let ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
        };
        let mut requires = Vec::new();
        for req in &c.requires {
            if let Some(treq) = self.check_expr_expect(req, &scope, ctx, &ValType::Bool) {
                requires.push(treq);
            }
        }
        let mut ensures = Vec::new();
        for ens in &c.ensures {
            let binder_id = self.alloc_local();
            let mut ens_scope = scope.clone();
            ens_scope.insert(
                ens.binder.clone(),
                LocalBinding {
                    id: binder_id,
                    ty: sig.ret_ty.clone(),
                    mutable: false,
                },
            );
            if let Some(texpr) = self.check_expr_expect(&ens.expr, &ens_scope, ctx, &ValType::Bool)
            {
                ensures.push(TypedEnsures {
                    binder_id,
                    binder_name: ens.binder.clone(),
                    expr: texpr,
                    span: ens.span,
                });
            }
        }

        self.program.contracts.push(TypedContract {
            id: sig.id,
            determinism: c.determinism,
            vis: c.vis,
            name: c.name.clone(),
            version: c.version.clone(),
            params,
            ret_ty: sig.ret_ty,
            requires,
            ensures,
            is_spec_sugar: false,
            spec_body_fn: None,
            span: c.span,
        });
    }

    fn check_spec(&mut self, s: &SpecAst) {
        let Some(csig) = self.contract_sigs.get(&s.name).cloned() else {
            return;
        };
        let Some(body_fid) = csig.spec_body_fn else {
            return;
        };

        // 1. Build private total fn `<name>$body`.
        let (fn_params, fn_scope) = self.build_params(&s.params);
        let req_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
        };
        let mut fn_requires = Vec::new();
        for req in &s.requires {
            if let Some(treq) = self.check_expr_expect(req, &fn_scope, req_ctx, &ValType::Bool) {
                fn_requires.push(treq);
            }
        }
        let body_ctx = CheckCtx {
            ret_ty: Some(&csig.ret_ty),
            law_target: None,
        };
        let Some(tbody) = self.check_expr_expect(&s.body, &fn_scope, body_ctx, &csig.ret_ty) else {
            return;
        };

        let body_fn_name = format!("{}$body", s.name);
        self.program.functions.push(TypedFunction {
            id: body_fid,
            vis: Visibility::Private,
            flavor: FnFlavor::Total,
            role: FnRole::SpecBody(csig.id),
            name: body_fn_name.clone(),
            version: s.version.clone(),
            params: fn_params,
            ret_ty: csig.ret_ty.clone(),
            requires: fn_requires,
            body: tbody,
            span: s.span,
        });

        // 2. Build desugared `@deterministic contract <name>` with `ensures |result| result == <name>$body(args)`.
        let (c_params, c_scope) = self.build_params(&s.params);
        let mut c_requires = Vec::new();
        for req in &s.requires {
            if let Some(treq) = self.check_expr_expect(req, &c_scope, req_ctx, &ValType::Bool) {
                c_requires.push(treq);
            }
        }
        let result_id = self.alloc_local();
        let call_event_id = self.alloc_call_event();
        let call_args: Vec<TypedExpr> = c_params
            .iter()
            .map(|p| TypedExpr {
                kind: TypedExprKind::Local {
                    id: p.id,
                    name: p.name.clone(),
                },
                ty: Some(p.ty.clone()),
                diverges: false,
                span: p.span,
            })
            .collect();
        let body_call = TypedExpr {
            kind: TypedExprKind::Call {
                event_id: call_event_id,
                target: CallTarget::Function(body_fid),
                callee_name: body_fn_name,
                args: call_args,
            },
            ty: Some(csig.ret_ty.clone()),
            diverges: false,
            span: s.span,
        };
        let result_var = TypedExpr {
            kind: TypedExprKind::Local {
                id: result_id,
                name: "result".to_string(),
            },
            ty: Some(csig.ret_ty.clone()),
            diverges: false,
            span: s.span,
        };
        let eq_expr = TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::Eq,
                lhs: Box::new(result_var),
                rhs: Box::new(body_call),
            },
            ty: Some(ValType::Bool),
            diverges: false,
            span: s.span,
        };

        self.program.contracts.push(TypedContract {
            id: csig.id,
            determinism: Determinism::Deterministic,
            vis: s.vis,
            name: s.name.clone(),
            version: s.version.clone(),
            params: c_params,
            ret_ty: csig.ret_ty,
            requires: c_requires,
            ensures: vec![TypedEnsures {
                binder_id: result_id,
                binder_name: "result".to_string(),
                expr: eq_expr,
                span: s.span,
            }],
            is_spec_sugar: true,
            spec_body_fn: Some(body_fid),
            span: s.span,
        });
    }

    fn check_function(&mut self, f: &FnAst) {
        let Some(fsig) = self.fn_sigs.get(&f.name).cloned() else {
            return;
        };
        let (params, scope) = self.build_params(&f.params);

        let mut role = FnRole::Standalone;
        if let Some(imp) = &f.implements {
            let Some(csig) = self.contract_sigs.get(&imp.contract_name).cloned() else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown contract '{}' in `implements`", imp.contract_name),
                    Some(imp.span),
                ));
                return;
            };
            self.check_version_compat(&csig, &imp.version, imp.span);
            if !f.requires.is_empty() {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0207CandidateExtraRequires,
                    format!(
                        "candidate '{}' implementing '{}' cannot add extra `requires` clauses",
                        f.name, csig.name
                    ),
                    Some(f.requires[0].span()),
                ));
            }
            if fsig.param_tys != csig.param_tys || fsig.ret_ty != csig.ret_ty {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0206SignatureMismatch,
                    format!(
                        "candidate '{}' signature ({:?}) -> {} does not match contract '{}' ({:?}) -> {}",
                        f.name, fsig.param_tys, fsig.ret_ty, csig.name, csig.param_tys, csig.ret_ty
                    ),
                    Some(imp.span),
                ));
            }
            role = FnRole::Candidate(csig.id);
        }

        let req_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
        };
        let mut requires = Vec::new();
        for req in &f.requires {
            if let Some(treq) = self.check_expr_expect(req, &scope, req_ctx, &ValType::Bool) {
                requires.push(treq);
            }
        }

        let body_ctx = CheckCtx {
            ret_ty: Some(&fsig.ret_ty),
            law_target: None,
        };
        let Some(tbody) = self.check_expr_expect(&f.body, &scope, body_ctx, &fsig.ret_ty) else {
            return;
        };

        self.program.functions.push(TypedFunction {
            id: fsig.id,
            vis: f.vis,
            flavor: f.flavor,
            role,
            name: f.name.clone(),
            version: f.version.clone(),
            params,
            ret_ty: fsig.ret_ty,
            requires,
            body: tbody,
            span: f.span,
        });
    }

    fn check_law(&mut self, l: &LawAst) {
        let Some(csig) = self.contract_sigs.get(&l.target_contract).cloned() else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "unknown target contract '{}' in law '{}'",
                    l.target_contract, l.name
                ),
                Some(l.target_span),
            ));
            return;
        };
        self.check_version_compat(&csig, &l.target_version, l.target_span);
        let (params, scope) = self.build_params(&l.params);
        let ctx = CheckCtx {
            ret_ty: None,
            law_target: Some(csig.id),
        };
        let mut requires = Vec::new();
        for req in &l.requires {
            if let Some(treq) = self.check_expr_expect(req, &scope, ctx, &ValType::Bool) {
                requires.push(treq);
            }
        }
        let Some(tbody) = self.check_expr_expect(&l.body, &scope, ctx, &ValType::Bool) else {
            return;
        };

        let id = LawId(self.next_law_id);
        self.next_law_id += 1;
        self.program.laws.push(TypedLaw {
            id,
            name: l.name.clone(),
            params,
            target_contract: csig.id,
            target_version: l.target_version.clone().or_else(|| csig.version.clone()),
            requires,
            body: tbody,
            span: l.span,
        });
    }

    fn check_decision(&mut self, d: &DecisionAst) {
        let Some(csig) = self.contract_sigs.get(&d.target_contract).cloned() else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "unknown target contract '{}' in decision '{}'",
                    d.target_contract, d.name
                ),
                Some(d.target_span),
            ));
            return;
        };
        self.check_version_compat(&csig, &d.target_version, d.target_span);
        if d.inputs.len() != csig.param_tys.len() {
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!(
                    "decision '{}' provides {} inputs, but contract '{}' expects {}",
                    d.name,
                    d.inputs.len(),
                    csig.name,
                    csig.param_tys.len()
                ),
                Some(d.span),
            ));
            return;
        }
        let empty_scope = BTreeMap::new();
        let ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
        };
        let mut typed_inputs = Vec::new();
        for (inp, pty) in d.inputs.iter().zip(&csig.param_tys) {
            if let Some(ti) = self.check_expr_expect(inp, &empty_scope, ctx, pty) {
                typed_inputs.push(ti);
            }
        }
        let Some(texpect) = self.check_expr_expect(&d.expect, &empty_scope, ctx, &csig.ret_ty)
        else {
            return;
        };
        if typed_inputs.len() != csig.param_tys.len() {
            return;
        }

        let id = DecisionId(self.next_decision_id);
        self.next_decision_id += 1;
        self.program.decisions.push(TypedDecision {
            id,
            name: d.name.clone(),
            target_contract: csig.id,
            target_version: d.target_version.clone().or_else(|| csig.version.clone()),
            inputs: typed_inputs,
            expect: texpect,
            rationale: d.rationale.clone(),
            span: d.span,
        });
    }

    fn check_expr_expect(
        &mut self,
        expr: &ExprAst,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: &ValType,
    ) -> Option<TypedExpr> {
        let te = self.check_expr(expr, scope, ctx, Some(expected))?;
        if te.diverges {
            return Some(te);
        }
        match &te.ty {
            Some(actual) if actual == expected => Some(te),
            Some(actual) => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    format!("type mismatch: expected {expected}, got {actual}"),
                    Some(expr.span()),
                ));
                None
            }
            None => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    format!(
                        "expected expression of type {expected}, found statement without value"
                    ),
                    Some(expr.span()),
                ));
                None
            }
        }
    }

    fn check_expr(
        &mut self,
        expr: &ExprAst,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: Option<&ValType>,
    ) -> Option<TypedExpr> {
        match expr {
            ExprAst::IntLit { value, span } => {
                if expected == Some(&ValType::U64) {
                    if value.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("negative integer '{value}' out of `u64` range"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = value.to_u64() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer '{value}' exceeds `u64::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::U64Lit(u),
                        ty: Some(ValType::U64),
                        diverges: false,
                        span: *span,
                    })
                } else {
                    Some(TypedExpr {
                        kind: TypedExprKind::IntLit(value.clone()),
                        ty: Some(ValType::Int),
                        diverges: false,
                        span: *span,
                    })
                }
            }
            ExprAst::U64Lit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::U64Lit(*value),
                ty: Some(ValType::U64),
                diverges: false,
                span: *span,
            }),
            ExprAst::BoolLit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::BoolLit(*value),
                ty: Some(ValType::Bool),
                diverges: false,
                span: *span,
            }),
            ExprAst::Var { name, span } => {
                let Some(b) = scope.get(name) else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown variable '{name}'"),
                        Some(*span),
                    ));
                    return None;
                };
                Some(TypedExpr {
                    kind: TypedExprKind::Local {
                        id: b.id,
                        name: name.clone(),
                    },
                    ty: Some(b.ty.clone()),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::Unary {
                op,
                expr: inner,
                span,
            } => match op {
                UnaryOp::Neg => {
                    if expected == Some(&ValType::U64) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "unary '-' cannot produce `u64`",
                            Some(*span),
                        ));
                        return None;
                    }
                    let ti = self.check_expr_expect(inner, scope, ctx, &ValType::Int)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Unary {
                            op: *op,
                            expr: Box::new(ti),
                        },
                        ty: Some(ValType::Int),
                        diverges: false,
                        span: *span,
                    })
                }
                UnaryOp::Not => {
                    let ti = self.check_expr_expect(inner, scope, ctx, &ValType::Bool)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Unary {
                            op: *op,
                            expr: Box::new(ti),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span: *span,
                    })
                }
            },
            ExprAst::Binary { op, lhs, rhs, span } => match op {
                BinOp::And | BinOp::Or => {
                    let tl = self.check_expr_expect(lhs, scope, ctx, &ValType::Bool)?;
                    let tr = self.check_expr_expect(rhs, scope, ctx, &ValType::Bool)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: *op,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span: *span,
                    })
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    let tl = self.check_expr_expect(lhs, scope, ctx, &ValType::Int)?;
                    let tr = self.check_expr_expect(rhs, scope, ctx, &ValType::Int)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: *op,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                        },
                        ty: Some(ValType::Int),
                        diverges: false,
                        span: *span,
                    })
                }
                BinOp::Eq | BinOp::Ne => {
                    let tl = self.check_expr(lhs, scope, ctx, None)?;
                    let Some(lt) = tl.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "left-hand side of comparison has no value",
                            Some(lhs.span()),
                        ));
                        return None;
                    };
                    let tr = self.check_expr_expect(rhs, scope, ctx, &lt)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: *op,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span: *span,
                    })
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let tl = self.check_expr(lhs, scope, ctx, None)?;
                    let Some(lt) = tl.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "left-hand side of ordering comparison has no value",
                            Some(lhs.span()),
                        ));
                        return None;
                    };
                    if lt != ValType::Int && lt != ValType::U64 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("ordering operator cannot compare values of type {lt}"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let tr = self.check_expr_expect(rhs, scope, ctx, &lt)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: *op,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span: *span,
                    })
                }
            },
            ExprAst::If {
                cond,
                then_branch,
                else_branch,
                span,
            } => {
                let tc = self.check_expr_expect(cond, scope, ctx, &ValType::Bool)?;
                if let Some(eb) = else_branch {
                    let tt = self.check_expr(then_branch, scope, ctx, expected)?;
                    let next_exp = tt.ty.as_ref().or(expected);
                    let te = self.check_expr(eb, scope, ctx, next_exp)?;
                    let (ty, diverges) = match (tt.diverges, te.diverges) {
                        (true, true) => (expected.cloned(), true),
                        (true, false) => (te.ty.clone(), false),
                        (false, true) => (tt.ty.clone(), false),
                        (false, false) => {
                            if tt.ty != te.ty {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0203TypeMismatch,
                                    format!(
                                        "`if` branches have incompatible types {:?} and {:?}",
                                        tt.ty, te.ty
                                    ),
                                    Some(*span),
                                ));
                                return None;
                            }
                            (tt.ty.clone(), false)
                        }
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::If {
                            cond: Box::new(tc),
                            then_branch: Box::new(tt),
                            else_branch: Some(Box::new(te)),
                        },
                        ty,
                        diverges,
                        span: *span,
                    })
                } else {
                    if expected.is_some() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "`if` expression without `else` cannot produce a value",
                            Some(*span),
                        ));
                        return None;
                    }
                    let tt = self.check_expr(then_branch, scope, ctx, None)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::If {
                            cond: Box::new(tc),
                            then_branch: Box::new(tt),
                            else_branch: None,
                        },
                        ty: None,
                        diverges: false,
                        span: *span,
                    })
                }
            }
            ExprAst::Call {
                callee,
                callee_span,
                args,
                span,
            } => {
                let event_id = self.alloc_call_event();

                // Inside `law ... for C`, calling `C(...)` binds to `CallTarget::Contract(C)`.
                if let Some(law_cid) = ctx.law_target
                    && let Some(csig) = self.contract_sigs_by_id.get(&law_cid).cloned()
                    && &csig.name == callee
                {
                    if args.len() != csig.param_tys.len() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!(
                                "contract '{}' expects {} arguments, got {}",
                                callee,
                                csig.param_tys.len(),
                                args.len()
                            ),
                            Some(*span),
                        ));
                        return None;
                    }
                    let mut targs = Vec::new();
                    for (a, pty) in args.iter().zip(&csig.param_tys) {
                        targs.push(self.check_expr_expect(a, scope, ctx, pty)?);
                    }
                    return Some(TypedExpr {
                        kind: TypedExprKind::Call {
                            event_id,
                            target: CallTarget::Contract(csig.id),
                            callee_name: callee.clone(),
                            args: targs,
                        },
                        ty: Some(csig.ret_ty),
                        diverges: false,
                        span: *span,
                    });
                }

                if let Some(fsig) = self.fn_sigs.get(callee).cloned() {
                    if args.len() != fsig.param_tys.len() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!(
                                "function '{}' expects {} arguments, got {}",
                                callee,
                                fsig.param_tys.len(),
                                args.len()
                            ),
                            Some(*span),
                        ));
                        return None;
                    }
                    let mut targs = Vec::new();
                    for (a, pty) in args.iter().zip(&fsig.param_tys) {
                        targs.push(self.check_expr_expect(a, scope, ctx, pty)?);
                    }
                    Some(TypedExpr {
                        kind: TypedExprKind::Call {
                            event_id,
                            target: CallTarget::Function(fsig.id),
                            callee_name: callee.clone(),
                            args: targs,
                        },
                        ty: Some(fsig.ret_ty),
                        diverges: false,
                        span: *span,
                    })
                } else if self.contract_sigs.contains_key(callee) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0205AbstractContractCall,
                        format!(
                            "abstract contract '{callee}' has no executable body and can only be called inside a `law ... for {callee}`"
                        ),
                        Some(*callee_span),
                    ));
                    None
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown function '{callee}'"),
                        Some(*callee_span),
                    ));
                    None
                }
            }
            ExprAst::Return { value, span } => {
                let Some(ret_ty) = ctx.ret_ty else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        "`return` is only valid inside a function or `spec` body",
                        Some(*span),
                    ));
                    return None;
                };
                let tv = self.check_expr_expect(value, scope, ctx, ret_ty)?;
                Some(TypedExpr {
                    kind: TypedExprKind::Return {
                        value: Box::new(tv),
                    },
                    ty: Some(ret_ty.clone()),
                    diverges: true,
                    span: *span,
                })
            }
            ExprAst::Block { stmts, tail, span } => {
                let mut local_scope = scope.clone();
                let mut tstmts = Vec::new();
                let mut block_diverges = false;

                for s in stmts {
                    match s {
                        StmtAst::Let {
                            mutable,
                            name,
                            ty,
                            value,
                            span: sspan,
                            ..
                        } => {
                            let ann_ty = match ty {
                                Some(t) => Some(self.resolve_type(t)?),
                                None => None,
                            };
                            let tv = if let Some(expected_ty) = &ann_ty {
                                self.check_expr_expect(value, &local_scope, ctx, expected_ty)?
                            } else {
                                self.check_expr(value, &local_scope, ctx, None)?
                            };
                            let resolved_ty = match (ann_ty, tv.ty.clone()) {
                                (Some(t), _) => t,
                                (None, Some(t)) => t,
                                (None, None) => {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0203TypeMismatch,
                                        format!(
                                            "let binding '{name}' initializer has no value type"
                                        ),
                                        Some(value.span()),
                                    ));
                                    return None;
                                }
                            };
                            if tv.diverges {
                                block_diverges = true;
                            }
                            let id = self.alloc_local();
                            local_scope.insert(
                                name.clone(),
                                LocalBinding {
                                    id,
                                    ty: resolved_ty.clone(),
                                    mutable: *mutable,
                                },
                            );
                            tstmts.push(TypedStmt::Let {
                                id,
                                name: name.clone(),
                                mutable: *mutable,
                                ty: resolved_ty,
                                value: tv,
                                span: *sspan,
                            });
                        }
                        StmtAst::Assign {
                            name,
                            name_span,
                            value,
                            span: sspan,
                        } => {
                            let Some(binding) = local_scope.get(name).cloned() else {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0202UnknownSymbol,
                                    format!("unknown variable '{name}' in assignment"),
                                    Some(*name_span),
                                ));
                                return None;
                            };
                            if !binding.mutable {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0211ImmutableAssignment,
                                    format!("cannot assign to immutable variable '{name}'"),
                                    Some(*name_span),
                                ));
                                return None;
                            }
                            let tv =
                                self.check_expr_expect(value, &local_scope, ctx, &binding.ty)?;
                            if tv.diverges {
                                block_diverges = true;
                            }
                            tstmts.push(TypedStmt::Assign {
                                id: binding.id,
                                name: name.clone(),
                                value: tv,
                                span: *sspan,
                            });
                        }
                        StmtAst::Expr {
                            expr: e,
                            span: sspan,
                        } => {
                            let te = self.check_expr(e, &local_scope, ctx, None)?;
                            if te.diverges {
                                block_diverges = true;
                            }
                            tstmts.push(TypedStmt::Expr {
                                expr: te,
                                span: *sspan,
                            });
                        }
                    }
                }

                if let Some(t) = tail {
                    let tt = self.check_expr(t, &local_scope, ctx, expected)?;
                    let ty = tt.ty.clone();
                    let diverges = block_diverges || tt.diverges;
                    Some(TypedExpr {
                        kind: TypedExprKind::Block {
                            stmts: tstmts,
                            tail: Some(Box::new(tt)),
                        },
                        ty,
                        diverges,
                        span: *span,
                    })
                } else {
                    Some(TypedExpr {
                        kind: TypedExprKind::Block {
                            stmts: tstmts,
                            tail: None,
                        },
                        ty: if block_diverges {
                            expected.cloned()
                        } else {
                            None
                        },
                        diverges: block_diverges,
                        span: *span,
                    })
                }
            }
        }
    }
}

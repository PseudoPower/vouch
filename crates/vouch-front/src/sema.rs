use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use serde::{Deserialize, Serialize};

use crate::ast::*;
use crate::span::{DiagCode, Diagnostic, SourceMap, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ContractId(pub u32);

pub use crate::ast::FnId;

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
pub struct TypedStructDecl {
    pub id: StructId,
    pub vis: Visibility,
    pub name: String,
    pub fields: Vec<(String, ValType)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedEnumDecl {
    pub id: EnumId,
    pub vis: Visibility,
    pub name: String,
    pub variants: Vec<(String, Option<ValType>)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedParam {
    pub id: LocalId,
    pub mode: ParamMode,
    pub name: String,
    pub ty: ValType,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedCallArg {
    pub is_inout: bool,
    pub expr: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ViaStateDisposition {
    Carried,
    Omitted,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedViaArm {
    pub pattern: TypedPattern,
    pub guard: Option<TypedExpr>,
    pub body: TypedExpr,
    /// InOut params NOT carried in `body`; compiler enforces `param == old(param)`.
    pub auto_preserve_inouts: Vec<LocalId>,
    /// Disposition for each inout parameter of the function (in param order).
    pub inout_dispositions: Vec<(LocalId, ViaStateDisposition)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedViaClause {
    pub contract_id: ContractId,
    pub contract_version: Option<String>,
    /// Mapping from each contract param index to candidate param index (validated bijective).
    pub contract_param_map: Vec<usize>,
    pub ret_binder_id: LocalId,
    pub ret_binder_name: String,
    /// Dedicated `LocalId` for `old(param)` for each `inout` param of the function: `(param_local_id, old_local_id)`.
    pub old_param_locals: Vec<(LocalId, LocalId)>,
    pub arms: Vec<TypedViaArm>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypedPattern {
    Wildcard(Span),
    Bind {
        id: LocalId,
        name: String,
        ty: ValType,
        span: Span,
    },
    BoolLit(bool, Span),
    IntLit(BigInt, Span),
    U64Lit(u64, Span),
    Tuple(Vec<TypedPattern>, Span),
    OptionSome(Box<TypedPattern>, Span),
    OptionNone(Span),
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        payload: Option<Box<TypedPattern>>,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedMatchArm {
    pub pattern: TypedPattern,
    pub guard: Option<TypedExpr>,
    pub body: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypedContainerOp {
    ListLen(Box<TypedExpr>),
    ListIsEmpty(Box<TypedExpr>),
    ListGet {
        list: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
    ListContains {
        list: Box<TypedExpr>,
        elem: Box<TypedExpr>,
    },
    ListPush {
        list: Box<TypedExpr>,
        elem: Box<TypedExpr>,
    },
    ListSumInt(Box<TypedExpr>),
    ListMap {
        list: Box<TypedExpr>,
        param: TypedParam,
        body: Box<TypedExpr>,
    },
    ListFilter {
        list: Box<TypedExpr>,
        param: TypedParam,
        body: Box<TypedExpr>,
    },
    ListFold {
        list: Box<TypedExpr>,
        init: Box<TypedExpr>,
        acc_param: TypedParam,
        elem_param: TypedParam,
        body: Box<TypedExpr>,
    },
    MapLen(Box<TypedExpr>),
    MapContains {
        map: Box<TypedExpr>,
        key: Box<TypedExpr>,
    },
    MapGet {
        map: Box<TypedExpr>,
        key: Box<TypedExpr>,
    },
    MapInsert {
        map: Box<TypedExpr>,
        key: Box<TypedExpr>,
        val: Box<TypedExpr>,
    },
    MapRemove {
        map: Box<TypedExpr>,
        key: Box<TypedExpr>,
    },
    MapKeys(Box<TypedExpr>),
    MapValues(Box<TypedExpr>),
    MapMapValues {
        map: Box<TypedExpr>,
        key_param: TypedParam,
        val_param: TypedParam,
        body: Box<TypedExpr>,
    },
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
    For {
        pattern: TypedPattern,
        elem_ty: ValType,
        iter: TypedExpr,
        body: Vec<TypedStmt>,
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
    pub ty: Option<ValType>,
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
    TupleLit(Vec<TypedExpr>),
    TupleProj {
        tuple: Box<TypedExpr>,
        index: usize,
    },
    OptionSome {
        elem_ty: ValType,
        value: Box<TypedExpr>,
    },
    OptionNone {
        elem_ty: ValType,
    },
    ListLit {
        elem_ty: ValType,
        items: Vec<TypedExpr>,
    },
    MapLit {
        key_ty: ValType,
        val_ty: ValType,
        entries: Vec<(TypedExpr, TypedExpr)>,
    },
    StructLit {
        id: StructId,
        fields: Vec<TypedExpr>,
    },
    FieldProj {
        base: Box<TypedExpr>,
        struct_id: StructId,
        field_idx: usize,
        field_name: String,
    },
    EnumLit {
        id: EnumId,
        variant_idx: usize,
        payload: Option<Box<TypedExpr>>,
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
    Match {
        scrutinee: Box<TypedExpr>,
        arms: Vec<TypedMatchArm>,
    },
    Call {
        event_id: CallEventId,
        target: CallTarget,
        callee_name: String,
        args: Vec<TypedCallArg>,
    },
    ContainerOp(TypedContainerOp),
    Quantifier {
        kind: QuantifierKind,
        pattern: TypedPattern,
        elem_ty: ValType,
        coll: Box<TypedExpr>,
        body: Box<TypedExpr>,
    },
    Return {
        value: Box<TypedExpr>,
    },
    Block {
        stmts: Vec<TypedStmt>,
        tail: Option<Box<TypedExpr>>,
    },
    CheckedCheck {
        inner_ty: ValType,
        pred_id: FnId,
        pred_name: String,
        expr: Box<TypedExpr>,
    },
    CheckedFromProved {
        inner_ty: ValType,
        pred_id: FnId,
        pred_name: String,
        expr: Box<TypedExpr>,
    },
    CheckedValue {
        inner_ty: ValType,
        pred_id: FnId,
        pred_name: String,
        expr: Box<TypedExpr>,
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
pub struct TypedVerifyPolicy {
    pub witness_fn: FnId,
    pub fallback_fn: FnId,
    pub contract_id: ContractId,
    pub span: Span,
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
    pub via: Option<TypedViaClause>,
    pub verify_policy: Option<TypedVerifyPolicy>,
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
pub enum TypedDecisionExpect {
    Exact(TypedExpr),
    Where {
        binder_id: LocalId,
        binder_name: String,
        predicate: TypedExpr,
        span: Span,
    },
}

impl TypedDecisionExpect {
    pub fn exact_expect(&self) -> Option<&TypedExpr> {
        match self {
            TypedDecisionExpect::Exact(expr) => Some(expr),
            TypedDecisionExpect::Where { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedDecision {
    pub id: DecisionId,
    pub name: String,
    pub target_contract: ContractId,
    pub target_version: Option<String>,
    pub inputs: Vec<TypedExpr>,
    pub expect: TypedDecisionExpect,
    pub rationale: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedProgram {
    pub structs: Vec<TypedStructDecl>,
    pub enums: Vec<TypedEnumDecl>,
    pub contracts: Vec<TypedContract>,
    pub functions: Vec<TypedFunction>,
    pub laws: Vec<TypedLaw>,
    pub decisions: Vec<TypedDecision>,
}

#[derive(Debug, Clone)]
struct PreContractInfo {
    id: ContractId,
    has_requires: bool,
}

#[derive(Debug, Clone)]
struct PreFnInfo {
    id: FnId,
    flavor: FnFlavor,
    params: Vec<ParamAst>,
    ret_ty: TypeAst,
    has_requires: bool,
    implements_contract: Option<String>,
    has_verify_attr: bool,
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
    flavor: FnFlavor,
    param_modes: Vec<ParamMode>,
    param_tys: Vec<ValType>,
    ret_ty: ValType,
}

#[derive(Debug, Clone)]
struct LocalBinding {
    id: LocalId,
    ty: ValType,
    mutable: bool,
    closure_depth: u32,
}

#[derive(Debug, Clone, Copy)]
enum OldContext<'a> {
    Disallowed,
    ViaGuard(&'a BTreeMap<String, (LocalId, ValType)>),
    ViaBody,
}

#[derive(Debug, Clone, Copy)]
struct CheckCtx<'a> {
    ret_ty: Option<&'a ValType>,
    law_target: Option<ContractId>,
    closure_depth: u32,
    old_ctx: OldContext<'a>,
}

pub fn resolve_and_typecheck(files: &[FileAst]) -> Result<TypedProgram, Vec<Diagnostic>> {
    resolve_with_sources(files, None)
}

pub(crate) fn resolve_with_sources(
    files: &[FileAst],
    sources: Option<&SourceMap>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    let mut checker = Checker::default();
    checker.collect_types(files);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.collect_signatures(files);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.check_bodies(files);
    checker.check_checked_predicate_cycles();
    checker.check_verify_policies(files, sources);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    Ok(checker.program)
}

#[derive(Default)]
struct Checker {
    next_struct_id: u32,
    next_enum_id: u32,
    next_contract_id: u32,
    next_fn_id: u32,
    next_law_id: u32,
    next_decision_id: u32,
    next_local_id: u32,
    next_call_event_id: u32,

    type_names: BTreeMap<String, Span>,
    raw_aliases: BTreeMap<String, TypeAst>,
    resolved_aliases: BTreeMap<String, ValType>,
    struct_ids: BTreeMap<String, StructId>,
    struct_decls: BTreeMap<StructId, TypedStructDecl>,
    enum_ids: BTreeMap<String, EnumId>,
    enum_decls: BTreeMap<EnumId, TypedEnumDecl>,
    /// Unqualified variant name -> `[(EnumId, variant_idx)]`
    variant_index: BTreeMap<String, Vec<(EnumId, usize)>>,

    pre_contracts: BTreeMap<String, PreContractInfo>,
    pre_fns: BTreeMap<String, PreFnInfo>,
    other_top_kinds: BTreeMap<String, &'static str>,
    checked_pred_uses: Vec<(FnId, String, Span)>,
    reported_cyclic_spans: BTreeSet<Span>,
    reported_cyclic_preds: BTreeSet<FnId>,

    top_names: BTreeMap<String, Span>,
    contract_sigs: BTreeMap<String, ContractSig>,
    contract_sigs_by_id: BTreeMap<ContractId, ContractSig>,
    fn_sigs: BTreeMap<String, FnSig>,
    fn_target_versions: BTreeMap<FnId, Option<String>>,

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

    fn is_builtin_type_name(name: &str) -> bool {
        matches!(
            name,
            "Int" | "Bool" | "bool" | "u64" | "List" | "Map" | "Option" | "Checked"
        )
    }

    fn register_type_name(&mut self, name: &str, span: Span) -> bool {
        if Self::is_builtin_type_name(name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("cannot shadow built-in type '{name}'"),
                Some(span),
            ));
            return false;
        }
        if self.type_names.contains_key(name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("duplicate type declaration '{name}'"),
                Some(span),
            ));
            false
        } else {
            self.type_names.insert(name.to_string(), span);
            true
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

    fn collect_types(&mut self, files: &[FileAst]) {
        // Pass 1a: assign StructIds, EnumIds, and record raw TypeAliases.
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::TypeAlias(ta) if self.register_type_name(&ta.name, ta.name_span) => {
                        self.raw_aliases.insert(ta.name.clone(), ta.target.clone());
                    }
                    ItemAst::Struct(s) if self.register_type_name(&s.name, s.name_span) => {
                        let id = StructId(self.next_struct_id);
                        self.next_struct_id += 1;
                        self.struct_ids.insert(s.name.clone(), id);
                    }
                    ItemAst::Enum(e) if self.register_type_name(&e.name, e.name_span) => {
                        let id = EnumId(self.next_enum_id);
                        self.next_enum_id += 1;
                        self.enum_ids.insert(e.name.clone(), id);
                    }
                    _ => {}
                }
            }
        }

        // Pass 1a.2: pre-allocate deterministic ContractIds and FnIds for all top-level items
        // so `Checked<T, P>` in type aliases, structs, and enums can resolve forward-declared `P`.
        self.pre_register_items(files);

        // Pass 1b: resolve all type aliases with cycle detection.
        let alias_names: Vec<String> = self.raw_aliases.keys().cloned().collect();
        for name in alias_names {
            let mut visiting = BTreeSet::new();
            let mut visiting_preds = BTreeSet::new();
            let _ = self.resolve_alias(&name, &mut visiting, &mut visiting_preds);
        }

        // Pass 1c: resolve struct fields and enum variants.
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::Struct(s) => {
                        let Some(&sid) = self.struct_ids.get(&s.name) else {
                            continue;
                        };
                        let mut seen = BTreeSet::new();
                        let mut fields = Vec::with_capacity(s.fields.len());
                        for f in &s.fields {
                            if !seen.insert(f.name.clone()) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0201DuplicateSymbol,
                                    format!("duplicate field '{}' in struct '{}'", f.name, s.name),
                                    Some(f.name_span),
                                ));
                                continue;
                            }
                            if let Some(fty) = self.resolve_type(&f.ty) {
                                fields.push((f.name.clone(), fty));
                            }
                        }
                        let decl = TypedStructDecl {
                            id: sid,
                            vis: s.vis,
                            name: s.name.clone(),
                            fields,
                            span: s.span,
                        };
                        self.struct_decls.insert(sid, decl.clone());
                        self.program.structs.push(decl);
                    }
                    ItemAst::Enum(e) => {
                        let Some(&eid) = self.enum_ids.get(&e.name) else {
                            continue;
                        };
                        let mut seen = BTreeSet::new();
                        let mut variants = Vec::with_capacity(e.variants.len());
                        for (vidx, v) in e.variants.iter().enumerate() {
                            if !seen.insert(v.name.clone()) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0201DuplicateSymbol,
                                    format!("duplicate variant '{}' in enum '{}'", v.name, e.name),
                                    Some(v.name_span),
                                ));
                                continue;
                            }
                            let pty = match &v.payload {
                                Some(pt) => Some(match self.resolve_type(pt) {
                                    Some(t) => t,
                                    None => continue,
                                }),
                                None => None,
                            };
                            self.variant_index
                                .entry(v.name.clone())
                                .or_default()
                                .push((eid, vidx));
                            variants.push((v.name.clone(), pty));
                        }
                        let decl = TypedEnumDecl {
                            id: eid,
                            vis: e.vis,
                            name: e.name.clone(),
                            variants,
                            span: e.span,
                        };
                        self.enum_decls.insert(eid, decl.clone());
                        self.program.enums.push(decl);
                    }
                    _ => {}
                }
            }
        }
    }

    fn pre_register_items(&mut self, files: &[FileAst]) {
        let mut seen_top = BTreeSet::new();
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::TypeAlias(_) | ItemAst::Struct(_) | ItemAst::Enum(_) => {}
                    ItemAst::Contract(c) => {
                        if seen_top.insert(c.name.clone()) {
                            let cid = ContractId(self.next_contract_id);
                            self.next_contract_id += 1;
                            self.pre_contracts.insert(
                                c.name.clone(),
                                PreContractInfo {
                                    id: cid,
                                    has_requires: !c.requires.is_empty(),
                                },
                            );
                        }
                    }
                    ItemAst::Spec(s) => {
                        if seen_top.insert(s.name.clone()) {
                            let cid = ContractId(self.next_contract_id);
                            self.next_contract_id += 1;
                            let fid = FnId(self.next_fn_id);
                            self.next_fn_id += 1;
                            self.pre_contracts.insert(
                                s.name.clone(),
                                PreContractInfo {
                                    id: cid,
                                    has_requires: !s.requires.is_empty(),
                                },
                            );
                            self.pre_fns.insert(
                                s.name.clone(),
                                PreFnInfo {
                                    id: fid,
                                    flavor: FnFlavor::Total,
                                    params: s.params.clone(),
                                    ret_ty: s.ret_ty.clone(),
                                    has_requires: !s.requires.is_empty(),
                                    implements_contract: None,
                                    has_verify_attr: false,
                                },
                            );
                        }
                    }
                    ItemAst::Function(f) => {
                        if seen_top.insert(f.name.clone()) {
                            let fid = FnId(self.next_fn_id);
                            self.next_fn_id += 1;
                            self.pre_fns.insert(
                                f.name.clone(),
                                PreFnInfo {
                                    id: fid,
                                    flavor: f.flavor,
                                    params: f.params.clone(),
                                    ret_ty: f.ret_ty.clone(),
                                    has_requires: !f.requires.is_empty(),
                                    implements_contract: f
                                        .implements
                                        .as_ref()
                                        .map(|imp| imp.contract_name.clone()),
                                    has_verify_attr: f.verify.is_some(),
                                },
                            );
                        }
                    }
                    ItemAst::Law(l) => {
                        if seen_top.insert(l.name.clone()) {
                            self.other_top_kinds.insert(l.name.clone(), "law");
                        }
                    }
                    ItemAst::Decision(d) => {
                        if seen_top.insert(d.name.clone()) {
                            self.other_top_kinds.insert(d.name.clone(), "decision");
                        }
                    }
                }
            }
        }
    }

    fn resolve_alias(
        &mut self,
        name: &str,
        visiting: &mut BTreeSet<String>,
        visiting_preds: &mut BTreeSet<FnId>,
    ) -> Option<ValType> {
        if let Some(t) = self.resolved_aliases.get(name) {
            return Some(t.clone());
        }
        let target = self.raw_aliases.get(name)?.clone();
        if !visiting.insert(name.to_string()) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("cyclic type alias '{name}'"),
                Some(target.span()),
            ));
            return None;
        }
        let resolved = self.resolve_type_inner(&target, visiting, visiting_preds)?;
        visiting.remove(name);
        self.resolved_aliases
            .insert(name.to_string(), resolved.clone());
        Some(resolved)
    }

    fn resolve_type(&mut self, ty: &TypeAst) -> Option<ValType> {
        let mut visiting = BTreeSet::new();
        let mut visiting_preds = BTreeSet::new();
        self.resolve_type_inner(ty, &mut visiting, &mut visiting_preds)
    }

    fn resolve_type_inner(
        &mut self,
        ty: &TypeAst,
        visiting: &mut BTreeSet<String>,
        visiting_preds: &mut BTreeSet<FnId>,
    ) -> Option<ValType> {
        match ty {
            TypeAst::Tuple { elems, .. } => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(self.resolve_type_inner(e, visiting, visiting_preds)?);
                }
                Some(ValType::Tuple(ts))
            }
            TypeAst::Named { name, args, span } => match name.as_str() {
                "Int" => {
                    self.check_no_type_args(name, args, *span)?;
                    Some(ValType::Int)
                }
                "Bool" | "bool" => {
                    self.check_no_type_args(name, args, *span)?;
                    Some(ValType::Bool)
                }
                "u64" => {
                    self.check_no_type_args(name, args, *span)?;
                    Some(ValType::U64)
                }
                "List" => {
                    if args.len() != 1 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`List<T>` expects 1 type argument, got {}", args.len()),
                            Some(*span),
                        ));
                        return None;
                    }
                    let inner = self.resolve_type_inner(&args[0], visiting, visiting_preds)?;
                    Some(ValType::List(Box::new(inner)))
                }
                "Option" => {
                    if args.len() != 1 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`Option<T>` expects 1 type argument, got {}", args.len()),
                            Some(*span),
                        ));
                        return None;
                    }
                    let inner = self.resolve_type_inner(&args[0], visiting, visiting_preds)?;
                    Some(ValType::Option(Box::new(inner)))
                }
                "Map" => {
                    if args.len() != 2 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`Map<K, V>` expects 2 type arguments, got {}", args.len()),
                            Some(*span),
                        ));
                        return None;
                    }
                    let k = self.resolve_type_inner(&args[0], visiting, visiting_preds)?;
                    if !matches!(k, ValType::U64 | ValType::Int | ValType::Bool) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("invalid Map key type '{k}'; S0/K0 requires ordered scalar keys (`u64`, `Int`, `Bool`)"),
                            Some(args[0].span()),
                        ));
                        return None;
                    }
                    let v = self.resolve_type_inner(&args[1], visiting, visiting_preds)?;
                    Some(ValType::Map(Box::new(k), Box::new(v)))
                }
                "Checked" => {
                    if args.len() != 2 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!(
                                "`Checked<T, P>` expects 2 type arguments, got {}",
                                args.len()
                            ),
                            Some(*span),
                        ));
                        return None;
                    }
                    let inner = self.resolve_type_inner(&args[0], visiting, visiting_preds)?;
                    let TypeAst::Named {
                        name: pred_name,
                        args: p_args,
                        span: pred_span,
                    } = &args[1]
                    else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            "second argument of `Checked<T, P>` must be a predicate function name, found tuple type",
                            Some(args[1].span()),
                        ));
                        return None;
                    };
                    if !p_args.is_empty() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` cannot take generic type arguments"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    let Some(pre_fn) = self.pre_fns.get(pred_name).cloned() else {
                        if self.pre_contracts.contains_key(pred_name) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0217InvalidCheckedType,
                                format!(
                                    "predicate '{pred_name}' in `Checked<T, P>` cannot be an abstract contract; expected a `total fn`"
                                ),
                                Some(*pred_span),
                            ));
                        } else if Self::is_builtin_type_name(pred_name)
                            || self.type_names.contains_key(pred_name)
                        {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0217InvalidCheckedType,
                                format!(
                                    "'{pred_name}' is a type, not a `total fn` predicate for `Checked<T, P>`"
                                ),
                                Some(*pred_span),
                            ));
                        } else if let Some(kind) = self.other_top_kinds.get(pred_name) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0217InvalidCheckedType,
                                format!(
                                    "'{pred_name}' is a {kind}, not a `total fn` predicate for `Checked<T, P>`"
                                ),
                                Some(*pred_span),
                            ));
                        } else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                format!(
                                    "unknown predicate function '{pred_name}' in `Checked<T, P>`"
                                ),
                                Some(*pred_span),
                            ));
                        }
                        return None;
                    };

                    if !visiting_preds.insert(pre_fn.id) {
                        self.reported_cyclic_preds.insert(pre_fn.id);
                        if self.reported_cyclic_spans.insert(*pred_span) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0217InvalidCheckedType,
                                format!(
                                    "cyclic `Checked` predicate '{pred_name}': predicate signature depends on `Checked<_, {pred_name}>`"
                                ),
                                Some(*pred_span),
                            ));
                        }
                        return None;
                    }

                    if pre_fn.flavor != FnFlavor::Total {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` must be a `total fn` (found {:?})",
                                pre_fn.flavor
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if pre_fn.has_verify_attr {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` cannot have a `@verify` policy"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if pre_fn.has_requires {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` cannot have a `requires` clause"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if let Some(cname) = &pre_fn.implements_contract
                        && let Some(cinfo) = self.pre_contracts.get(cname)
                        && cinfo.has_requires
                    {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` implements contract '{cname}' which has a `requires` clause"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if pre_fn.params.len() != 1 {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` must take exactly 1 parameter, found {}",
                                pre_fn.params.len()
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if pre_fn.params[0].mode != ParamMode::In {
                        visiting_preds.remove(&pre_fn.id);
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` cannot take an `inout` parameter"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }

                    let mut pred_alias_visiting = BTreeSet::new();
                    let Some(param_ty) = self.resolve_type_inner(
                        &pre_fn.params[0].ty,
                        &mut pred_alias_visiting,
                        visiting_preds,
                    ) else {
                        visiting_preds.remove(&pre_fn.id);
                        return None;
                    };
                    let mut ret_alias_visiting = BTreeSet::new();
                    let Some(ret_ty) = self.resolve_type_inner(
                        &pre_fn.ret_ty,
                        &mut ret_alias_visiting,
                        visiting_preds,
                    ) else {
                        visiting_preds.remove(&pre_fn.id);
                        return None;
                    };
                    visiting_preds.remove(&pre_fn.id);

                    if param_ty != inner {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' parameter has type `{param_ty}`, expected `{inner}` in `Checked<{inner}, {pred_name}>`"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }
                    if ret_ty != ValType::Bool {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "predicate '{pred_name}' in `Checked<T, P>` must return `Bool`, found `{ret_ty}`"
                            ),
                            Some(*pred_span),
                        ));
                        return None;
                    }

                    self.checked_pred_uses
                        .push((pre_fn.id, pred_name.clone(), *pred_span));
                    Some(ValType::Checked {
                        inner: Box::new(inner),
                        pred_id: pre_fn.id,
                        pred_name: pred_name.clone(),
                    })
                }
                other => {
                    if self.raw_aliases.contains_key(other) {
                        self.check_no_type_args(other, args, *span)?;
                        return self.resolve_alias(other, visiting, visiting_preds);
                    }
                    if let Some(&sid) = self.struct_ids.get(other) {
                        self.check_no_type_args(other, args, *span)?;
                        return Some(ValType::Struct(sid, other.to_string()));
                    }
                    if let Some(&eid) = self.enum_ids.get(other) {
                        self.check_no_type_args(other, args, *span)?;
                        return Some(ValType::Enum(eid, other.to_string()));
                    }
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown type '{other}'"),
                        Some(*span),
                    ));
                    None
                }
            },
        }
    }

    fn check_no_type_args(&mut self, name: &str, args: &[TypeAst], span: Span) -> Option<()> {
        if !args.is_empty() {
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!("type '{name}' does not take generic type arguments"),
                Some(span),
            ));
            None
        } else {
            Some(())
        }
    }

    fn collect_signatures(&mut self, files: &[FileAst]) {
        for file in files {
            for item in &file.items {
                match item {
                    ItemAst::TypeAlias(_) | ItemAst::Struct(_) | ItemAst::Enum(_) => {}
                    ItemAst::Contract(c) => {
                        if !self.register_top_name(&c.name, c.name_span) {
                            continue;
                        }
                        self.reject_inout_params(&c.params, "contract");
                        let Some(param_tys) = self.resolve_param_types(&c.params) else {
                            continue;
                        };
                        let Some(ret_ty) = self.resolve_type(&c.ret_ty) else {
                            continue;
                        };
                        let cid = self.pre_contracts[&c.name].id;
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
                        self.reject_inout_params(&s.params, "spec");
                        let Some(param_tys) = self.resolve_param_types(&s.params) else {
                            continue;
                        };
                        let Some(ret_ty) = self.resolve_type(&s.ret_ty) else {
                            continue;
                        };
                        let cid = self.pre_contracts[&s.name].id;
                        let fid = self.pre_fns[&s.name].id;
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
                            flavor: FnFlavor::Total,
                            param_modes: vec![ParamMode::In; param_tys.len()],
                            param_tys,
                            ret_ty,
                        };
                        self.contract_sigs.insert(s.name.clone(), csig.clone());
                        self.contract_sigs_by_id.insert(cid, csig);
                        self.fn_sigs.insert(body_name, fsig.clone());
                        self.fn_sigs.insert(s.name.clone(), fsig);
                    }
                    ItemAst::Function(f) => {
                        if !self.register_top_name(&f.name, f.name_span) {
                            continue;
                        }
                        let Some(param_tys) = self.resolve_param_types(&f.params) else {
                            continue;
                        };
                        let Some(ret_ty) = self.resolve_type(&f.ret_ty) else {
                            continue;
                        };
                        let param_modes = f.params.iter().map(|p| p.mode).collect();
                        let fid = self.pre_fns[&f.name].id;
                        self.fn_sigs.insert(
                            f.name.clone(),
                            FnSig {
                                id: fid,
                                flavor: f.flavor,
                                param_modes,
                                param_tys,
                                ret_ty,
                            },
                        );
                    }
                    ItemAst::Law(l) => {
                        let _ = self.register_top_name(&l.name, l.name_span);
                        self.reject_inout_params(&l.params, "law");
                    }
                    ItemAst::Decision(d) => {
                        let _ = self.register_top_name(&d.name, d.name_span);
                    }
                }
            }
        }
        self.check_signature_predicate_cycles();
    }

    fn check_signature_predicate_cycles(&mut self) {
        if self.checked_pred_uses.is_empty() {
            return;
        }
        let mut sig_edges: BTreeMap<FnId, Vec<FnId>> = BTreeMap::new();
        for fsig in self.fn_sigs.values() {
            let entry = sig_edges.entry(fsig.id).or_default();
            for pty in &fsig.param_tys {
                crate::verify::collect_type_predicates_with_decls(
                    pty,
                    &self.program.structs,
                    &self.program.enums,
                    entry,
                );
            }
            crate::verify::collect_type_predicates_with_decls(
                &fsig.ret_ty,
                &self.program.structs,
                &self.program.enums,
                entry,
            );
        }
        for (pred_id, pred_name, pred_span) in self.checked_pred_uses.clone() {
            if self.reported_cyclic_preds.contains(&pred_id) {
                continue;
            }
            if has_cycle_from(pred_id, &sig_edges) {
                self.reported_cyclic_preds.insert(pred_id);
                if self.reported_cyclic_spans.insert(pred_span) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "cyclic `Checked` predicate '{pred_name}': predicate signature depends transitively on `Checked<_, {pred_name}>`"
                        ),
                        Some(pred_span),
                    ));
                }
            }
        }
    }

    fn check_checked_predicate_cycles(&mut self) {
        if self.checked_pred_uses.is_empty() {
            return;
        }
        let edges = crate::verify::build_program_fn_edges(&self.program);
        for (pred_id, pred_name, pred_span) in self.checked_pred_uses.clone() {
            if self.reported_cyclic_preds.contains(&pred_id) {
                continue;
            }
            if has_cycle_from(pred_id, &edges) {
                self.reported_cyclic_preds.insert(pred_id);
                if self.reported_cyclic_spans.insert(pred_span) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "cyclic `Checked` predicate '{pred_name}': predicate depends transitively on itself"
                        ),
                        Some(pred_span),
                    ));
                }
            }
        }
    }

    fn reject_inout_params(&mut self, params: &[ParamAst], item_kind: &str) {
        for p in params {
            if p.mode == ParamMode::InOut {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0214InvalidInOut,
                    format!(
                        "`inout` parameter '{}' is not allowed on `{item_kind}`; only `fn` declarations may use `inout`",
                        p.name
                    ),
                    Some(p.span),
                ));
            }
        }
    }

    fn resolve_param_types(&mut self, params: &[ParamAst]) -> Option<Vec<ValType>> {
        let mut out = Vec::with_capacity(params.len());
        let mut ok = true;
        for p in params {
            if let Some(t) = self.resolve_type(&p.ty) {
                out.push(t);
            } else {
                ok = false;
            }
        }
        ok.then_some(out)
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
                    mutable: p.mode == ParamMode::InOut,
                    closure_depth: 0,
                },
            );
            out.push(TypedParam {
                id,
                mode: p.mode,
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
                    ItemAst::TypeAlias(_) | ItemAst::Struct(_) | ItemAst::Enum(_) => {}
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
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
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
                    closure_depth: 0,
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

        let (fn_params, fn_scope) = self.build_params(&s.params);
        let req_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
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
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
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
            via: None,
            verify_policy: None,
            span: s.span,
        });

        let (c_params, c_scope) = self.build_params(&s.params);
        let mut c_requires = Vec::new();
        for req in &s.requires {
            if let Some(treq) = self.check_expr_expect(req, &c_scope, req_ctx, &ValType::Bool) {
                c_requires.push(treq);
            }
        }
        let result_id = self.alloc_local();
        let call_event_id = self.alloc_call_event();
        let call_args: Vec<TypedCallArg> = c_params
            .iter()
            .map(|p| TypedCallArg {
                is_inout: false,
                expr: TypedExpr {
                    kind: TypedExprKind::Local {
                        id: p.id,
                        name: p.name.clone(),
                    },
                    ty: Some(p.ty.clone()),
                    diverges: false,
                    span: p.span,
                },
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
        let has_inout = params.iter().any(|p| p.mode == ParamMode::InOut);

        let mut role = FnRole::Standalone;
        let mut via: Option<TypedViaClause> = None;
        if let Some(imp) = &f.implements {
            let Some(csig) = self.contract_sigs.get(&imp.contract_name).cloned() else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown contract '{}' in `implements`", imp.contract_name),
                    Some(imp.contract_span),
                ));
                return;
            };
            self.check_version_compat(&csig, &imp.version, imp.span);
            self.fn_target_versions.insert(
                fsig.id,
                imp.version.clone().or_else(|| csig.version.clone()),
            );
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
            match &imp.via {
                None => {
                    if imp.contract_args.is_some() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            format!(
                                "candidate '{}' specifies contract argument bindings for '{}' without a `via |ret| {{ ... }}` clause",
                                f.name, csig.name
                            ),
                            Some(imp.span),
                        ));
                    } else if has_inout {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            format!(
                                "candidate '{}' has `inout` parameter(s) and must provide `implements {}(...) via |ret| {{ ... }}`",
                                f.name, csig.name
                            ),
                            Some(imp.span),
                        ));
                    } else if fsig.param_tys != csig.param_tys || fsig.ret_ty != csig.ret_ty {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            format!(
                                "candidate '{}' signature does not match contract '{}'; add a `via |ret| {{ ... }}` clause",
                                f.name, csig.name
                            ),
                            Some(imp.span),
                        ));
                    }
                }
                Some(via_ast) => {
                    via = self.check_via_clause(f, &params, &fsig, &csig, imp, via_ast);
                }
            }
            role = FnRole::Candidate(csig.id);
        }

        let req_scope: BTreeMap<String, LocalBinding> = scope
            .iter()
            .map(|(k, b)| {
                (
                    k.clone(),
                    LocalBinding {
                        mutable: false,
                        ..b.clone()
                    },
                )
            })
            .collect();
        let req_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
        };
        let mut requires = Vec::new();
        for req in &f.requires {
            if let Some(treq) = self.check_expr_expect(req, &req_scope, req_ctx, &ValType::Bool) {
                requires.push(treq);
            }
        }

        let body_ctx = CheckCtx {
            ret_ty: Some(&fsig.ret_ty),
            law_target: None,
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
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
            via,
            verify_policy: None,
            span: f.span,
        });
    }

    fn check_verify_policies(&mut self, files: &[FileAst], sources: Option<&SourceMap>) {
        let mut references = BTreeMap::new();
        let fn_idx_by_id: BTreeMap<FnId, usize> = self
            .program
            .functions
            .iter()
            .enumerate()
            .map(|(idx, f)| (f.id, idx))
            .collect();

        for file in files {
            for item in &file.items {
                let ItemAst::Function(f) = item else {
                    continue;
                };
                let Some(verify_ast) = &f.verify else {
                    continue;
                };

                let mut witness_entry: Option<(&str, Span)> = None;
                let mut fallback_entry: Option<(&str, Span)> = None;
                let mut attr_ok = true;

                for entry in &verify_ast.entries {
                    match entry.key.as_str() {
                        "witness" => {
                            if witness_entry.is_some() {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0216InvalidVerifyAttr,
                                    "duplicate `witness` key in `@verify` attribute",
                                    Some(entry.span),
                                ));
                                attr_ok = false;
                            } else {
                                witness_entry = Some((entry.value.as_str(), entry.value_span));
                            }
                        }
                        "fallback" => {
                            if fallback_entry.is_some() {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0216InvalidVerifyAttr,
                                    "duplicate `fallback` key in `@verify` attribute",
                                    Some(entry.span),
                                ));
                                attr_ok = false;
                            } else {
                                fallback_entry = Some((entry.value.as_str(), entry.value_span));
                            }
                        }
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "unknown key '{other}' in `@verify` attribute; expected only `witness` and `fallback`"
                                ),
                                Some(entry.span),
                            ));
                            attr_ok = false;
                        }
                    }
                }
                if witness_entry.is_none() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is missing required `witness = <fn>` entry",
                        Some(verify_ast.span),
                    ));
                    attr_ok = false;
                }
                if fallback_entry.is_none() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        "`@verify` attribute is missing required `fallback = <fn>` entry",
                        Some(verify_ast.span),
                    ));
                    attr_ok = false;
                }

                let Some(cand_fid) = self.fn_sigs.get(&f.name).map(|s| s.id) else {
                    continue;
                };
                let Some(cand_idx) = fn_idx_by_id.get(&cand_fid).copied() else {
                    if f.implements.is_none() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0216InvalidVerifyAttr,
                            format!(
                                "`@verify` on '{}' is only allowed on candidate functions implementing a contract",
                                f.name
                            ),
                            Some(verify_ast.span),
                        ));
                    }
                    continue;
                };

                let cand = &self.program.functions[cand_idx];
                let FnRole::Candidate(cid) = cand.role else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!(
                            "`@verify` on '{}' is only allowed on candidate functions implementing a contract",
                            cand.name
                        ),
                        Some(verify_ast.span),
                    ));
                    continue;
                };

                if !attr_ok {
                    continue;
                }

                let (witness_name, witness_span) = witness_entry.unwrap();
                let (fallback_name, fallback_span) = fallback_entry.unwrap();
                let csig = self.contract_sigs_by_id[&cid].clone();

                let mut witness_ok = true;
                let witness_fid = match self.fn_sigs.get(witness_name).cloned() {
                    None => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0216InvalidVerifyAttr,
                            format!(
                                "`@verify` witness '{witness_name}' does not resolve to an existing function"
                            ),
                            Some(witness_span),
                        ));
                        witness_ok = false;
                        None
                    }
                    Some(wsig) => {
                        if wsig.flavor != FnFlavor::Total {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` witness '{witness_name}' must be a `total fn` (found {:?})",
                                    wsig.flavor
                                ),
                                Some(witness_span),
                            ));
                            witness_ok = false;
                        }
                        if wsig.param_modes.contains(&ParamMode::InOut) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` witness '{witness_name}' cannot have `inout` parameters"
                                ),
                                Some(witness_span),
                            ));
                            witness_ok = false;
                        }
                        if wsig.ret_ty != ValType::Bool {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` witness '{witness_name}' must return `Bool`, found `{}`",
                                    wsig.ret_ty
                                ),
                                Some(witness_span),
                            ));
                            witness_ok = false;
                        }
                        let mut expected_witness_params = csig.param_tys.clone();
                        expected_witness_params.push(csig.ret_ty.clone());
                        if wsig.param_tys != expected_witness_params {
                            let actual_str: Vec<String> =
                                wsig.param_tys.iter().map(ToString::to_string).collect();
                            let expected_str: Vec<String> = expected_witness_params
                                .iter()
                                .map(ToString::to_string)
                                .collect();
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` witness '{witness_name}' has parameter types ({}), expected ({}) matching contract '{}' inputs and return type",
                                    actual_str.join(", "),
                                    expected_str.join(", "),
                                    csig.name
                                ),
                                Some(witness_span),
                            ));
                            witness_ok = false;
                        }
                        if !fn_idx_by_id.contains_key(&wsig.id) {
                            witness_ok = false;
                        }
                        Some(wsig.id)
                    }
                };

                let mut fb_ok = true;
                let fallback_fid = match self.fn_sigs.get(fallback_name).cloned() {
                    None => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0216InvalidVerifyAttr,
                            format!(
                                "`@verify` fallback '{fallback_name}' does not resolve to an existing function"
                            ),
                            Some(fallback_span),
                        ));
                        fb_ok = false;
                        None
                    }
                    Some(fbsig) => {
                        if fbsig.flavor != FnFlavor::Total {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` fallback '{fallback_name}' must be a `total fn` (found {:?})",
                                    fbsig.flavor
                                ),
                                Some(fallback_span),
                            ));
                            fb_ok = false;
                        }
                        if fbsig.id == cand_fid {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0216InvalidVerifyAttr,
                                format!(
                                    "`@verify` fallback on '{}' cannot reference itself (direct fallback cycle)",
                                    f.name
                                ),
                                Some(fallback_span),
                            ));
                            fb_ok = false;
                        }
                        if let Some(fb_idx) = fn_idx_by_id.get(&fbsig.id).copied() {
                            let cand = &self.program.functions[cand_idx];
                            let fb = &self.program.functions[fb_idx];

                            if fb.role != FnRole::Candidate(cid) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0216InvalidVerifyAttr,
                                    format!(
                                        "`@verify` fallback '{fallback_name}' must implement the same contract '{}'",
                                        csig.name
                                    ),
                                    Some(fallback_span),
                                ));
                                fb_ok = false;
                            } else {
                                let cand_ver =
                                    self.fn_target_versions.get(&cand_fid).cloned().flatten();
                                let fb_ver = self.fn_target_versions.get(&fb.id).cloned().flatten();
                                if cand_ver != fb_ver {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0216InvalidVerifyAttr,
                                        format!(
                                            "`@verify` fallback '{fallback_name}' targets contract '{}' version {:?}, but candidate '{}' targets {:?}",
                                            csig.name, fb_ver, cand.name, cand_ver
                                        ),
                                        Some(fallback_span),
                                    ));
                                    fb_ok = false;
                                }
                            }

                            let cand_sig: Vec<(ParamMode, &ValType)> =
                                cand.params.iter().map(|p| (p.mode, &p.ty)).collect();
                            let fb_sig: Vec<(ParamMode, &ValType)> =
                                fb.params.iter().map(|p| (p.mode, &p.ty)).collect();
                            if fb_sig != cand_sig || fb.ret_ty != cand.ret_ty {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0216InvalidVerifyAttr,
                                    format!(
                                        "`@verify` fallback '{fallback_name}' signature does not match candidate '{}' (parameter count, modes, types, and return type must match exactly)",
                                        cand.name
                                    ),
                                    Some(fallback_span),
                                ));
                                fb_ok = false;
                            }

                            let cand_had_via_ast =
                                f.implements.as_ref().is_some_and(|imp| imp.via.is_some());
                            if !(cand_had_via_ast && cand.via.is_none()) {
                                match (&cand.via, &fb.via) {
                                    (Some(cv), Some(fv)) => {
                                        if cv.contract_param_map != fv.contract_param_map {
                                            self.diags.push(Diagnostic::new(
                                                DiagCode::E0216InvalidVerifyAttr,
                                                format!(
                                                    "`@verify` fallback '{fallback_name}' maps `via` contract parameters in a different order than candidate '{}'",
                                                    cand.name
                                                ),
                                                Some(fallback_span),
                                            ));
                                            fb_ok = false;
                                        }
                                    }
                                    (Some(_), None) => {
                                        self.diags.push(Diagnostic::new(
                                            DiagCode::E0216InvalidVerifyAttr,
                                            format!(
                                                "`@verify` candidate '{}' uses `via`, so fallback '{fallback_name}' must also use `via` for contract '{}'",
                                                cand.name, csig.name
                                            ),
                                            Some(fallback_span),
                                        ));
                                        fb_ok = false;
                                    }
                                    (None, Some(_)) => {
                                        self.diags.push(Diagnostic::new(
                                            DiagCode::E0216InvalidVerifyAttr,
                                            format!(
                                                "`@verify` candidate '{}' does not use `via`, so fallback '{fallback_name}' must not use `via`",
                                                cand.name
                                            ),
                                            Some(fallback_span),
                                        ));
                                        fb_ok = false;
                                    }
                                    (None, None) => {}
                                }
                            }
                        } else {
                            fb_ok = false;
                        }
                        Some(fbsig.id)
                    }
                };

                if witness_ok
                    && fb_ok
                    && let (Some(witness_fn), Some(fallback_fn)) = (witness_fid, fallback_fid)
                {
                    references.insert(cand_fid, (witness_span, fallback_span));
                    self.program.functions[cand_idx].verify_policy = Some(TypedVerifyPolicy {
                        witness_fn,
                        fallback_fn,
                        contract_id: cid,
                        span: verify_ast.span,
                    });
                }
            }
        }

        if !references.is_empty() {
            self.diags.extend(crate::verify::check_dependencies(
                &self.program,
                &references,
                sources,
            ));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_via_clause(
        &mut self,
        f: &FnAst,
        params: &[TypedParam],
        fsig: &FnSig,
        csig: &ContractSig,
        imp: &ImplementsAst,
        via_ast: &ViaClauseAst,
    ) -> Option<TypedViaClause> {
        let mut ok = true;
        let has_inout = params.iter().any(|p| p.mode == ParamMode::InOut);

        // 1. Validate bijective input bindings `implements C(c_args...)`.
        let mut contract_param_map = Vec::with_capacity(csig.param_tys.len());
        match &imp.contract_args {
            None => {
                if has_inout {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        format!(
                            "candidate '{}' has `inout` parameter(s) and must explicitly bind them via `old(...)` in `implements {}(...)`",
                            f.name, csig.name
                        ),
                        Some(imp.span),
                    ));
                    ok = false;
                } else if fsig.param_tys != csig.param_tys {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        format!(
                            "candidate '{}' parameters do not match contract '{}'; provide explicit bijective bindings in `implements {}(...)`",
                            f.name, csig.name, csig.name
                        ),
                        Some(imp.span),
                    ));
                    ok = false;
                } else {
                    contract_param_map.extend(0..params.len());
                }
            }
            Some(c_args) => {
                if c_args.len() != csig.param_tys.len() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        format!(
                            "`implements {}` supplies {} argument(s), but contract '{}' expects {}",
                            csig.name,
                            c_args.len(),
                            csig.name,
                            csig.param_tys.len()
                        ),
                        Some(imp.span),
                    ));
                    ok = false;
                }
                if params.len() != csig.param_tys.len() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        format!(
                            "candidate '{}' has {} parameter(s), which cannot bijectively map to contract '{}' ({} parameter(s))",
                            f.name,
                            params.len(),
                            csig.name,
                            csig.param_tys.len()
                        ),
                        Some(imp.span),
                    ));
                    ok = false;
                }

                let param_by_name: BTreeMap<&str, (usize, &TypedParam)> = params
                    .iter()
                    .enumerate()
                    .map(|(idx, p)| (p.name.as_str(), (idx, p)))
                    .collect();
                let mut used_params = BTreeSet::new();

                for (c_idx, (arg_expr, expected_ty)) in
                    c_args.iter().zip(&csig.param_tys).enumerate()
                {
                    match arg_expr {
                        ExprAst::Var { name, span } => {
                            let Some(&(p_idx, p)) = param_by_name.get(name.as_str()) else {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "unknown candidate parameter '{name}' in `implements {}`",
                                        csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            };
                            if p.mode == ParamMode::InOut {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "`inout` parameter '{name}' must be bound as `old({name})` in `implements {}`",
                                        csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            if !used_params.insert(p_idx) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "parameter '{name}' is bound more than once in `implements {}`",
                                        csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            if p.ty != *expected_ty {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "parameter '{name}' has type {}, expected {} for parameter #{} of contract '{}'",
                                        p.ty, expected_ty, c_idx, csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            contract_param_map.push(p_idx);
                        }
                        ExprAst::Old { expr: inner, span } => {
                            let ExprAst::Var {
                                name,
                                span: inner_span,
                            } = inner.as_ref()
                            else {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    "`old(...)` in `implements` must wrap an `inout` parameter name directly",
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            };
                            let Some(&(p_idx, p)) = param_by_name.get(name.as_str()) else {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "unknown candidate parameter '{name}' inside `old(...)` in `implements {}`",
                                        csig.name
                                    ),
                                    Some(*inner_span),
                                ));
                                ok = false;
                                continue;
                            };
                            if p.mode != ParamMode::InOut {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "`old({name})` is only allowed for `inout` parameters; bind read-only parameter '{name}' directly as `{name}`"
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            if !used_params.insert(p_idx) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "`inout` parameter '{name}' is bound more than once in `implements {}`",
                                        csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            if p.ty != *expected_ty {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0215InvalidViaClause,
                                    format!(
                                        "`old({name})` has type {}, expected {} for parameter #{} of contract '{}'",
                                        p.ty, expected_ty, c_idx, csig.name
                                    ),
                                    Some(*span),
                                ));
                                ok = false;
                                continue;
                            }
                            contract_param_map.push(p_idx);
                        }
                        other => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0215InvalidViaClause,
                                format!(
                                    "contract argument #{} in `implements {}` must be a direct parameter binding (`x` or `old(s)`), not an arbitrary expression",
                                    c_idx, csig.name
                                ),
                                Some(other.span()),
                            ));
                            ok = false;
                        }
                    }
                }

                if ok {
                    for (p_idx, p) in params.iter().enumerate() {
                        if !used_params.contains(&p_idx) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0215InvalidViaClause,
                                format!(
                                    "candidate parameter '{}' is not bound in `implements {}`",
                                    p.name, csig.name
                                ),
                                Some(imp.span),
                            ));
                            ok = false;
                        }
                    }
                }
            }
        }

        // 2. Allocate `ret` binder and `old(param)` locals for every `inout` parameter.
        let ret_binder_id = self.alloc_local();
        let mut old_param_locals = Vec::new();
        let mut old_lookup: BTreeMap<String, (LocalId, ValType)> = BTreeMap::new();
        let mut inout_params: Vec<(LocalId, String)> = Vec::new();
        let mut via_base_scope = BTreeMap::new();

        for p in params {
            via_base_scope.insert(
                p.name.clone(),
                LocalBinding {
                    id: p.id,
                    ty: p.ty.clone(),
                    mutable: false,
                    closure_depth: 0,
                },
            );
            if p.mode == ParamMode::InOut {
                let old_id = self.alloc_local();
                old_param_locals.push((p.id, old_id));
                old_lookup.insert(p.name.clone(), (old_id, p.ty.clone()));
                inout_params.push((p.id, p.name.clone()));
            }
        }

        if via_ast.ret_binder != "_" {
            if via_base_scope.contains_key(&via_ast.ret_binder) {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0215InvalidViaClause,
                    format!(
                        "`via` binder '{}' cannot shadow candidate parameter '{}'",
                        via_ast.ret_binder, via_ast.ret_binder
                    ),
                    Some(via_ast.ret_binder_span),
                ));
                ok = false;
            } else {
                via_base_scope.insert(
                    via_ast.ret_binder.clone(),
                    LocalBinding {
                        id: ret_binder_id,
                        ty: fsig.ret_ty.clone(),
                        mutable: false,
                        closure_depth: 0,
                    },
                );
            }
        }

        // 3. Typecheck each `via` arm and classify `inout` dispositions.
        let guard_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            old_ctx: OldContext::ViaGuard(&old_lookup),
        };
        let body_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            old_ctx: OldContext::ViaBody,
        };

        let mut typed_arms = Vec::with_capacity(via_ast.arms.len());
        let mut arm_patterns: Vec<(TypedPattern, Span)> = Vec::with_capacity(via_ast.arms.len());
        for arm in &via_ast.arms {
            let mut arm_scope = via_base_scope.clone();
            let mut seen = BTreeSet::new();
            let Some(tpat) =
                self.check_pattern(&arm.pattern, &fsig.ret_ty, 0, &mut seen, &mut arm_scope)
            else {
                ok = false;
                continue;
            };
            arm_patterns.push((tpat.clone(), arm.span));
            let tguard = match &arm.guard {
                Some(g) => match self.check_expr_expect(g, &arm_scope, guard_ctx, &ValType::Bool) {
                    Some(tg) => Some(tg),
                    None => {
                        ok = false;
                        continue;
                    }
                },
                None => None,
            };
            let Some(tbody) = self.check_expr_expect(&arm.body, &arm_scope, body_ctx, &csig.ret_ty)
            else {
                ok = false;
                continue;
            };

            let mut auto_preserve_inouts = Vec::new();
            let mut inout_dispositions = Vec::with_capacity(inout_params.len());
            for (inout_id, inout_name) in &inout_params {
                match analyze_via_body_inout_usage(&tbody, *inout_id) {
                    InOutUsage::Absent => {
                        auto_preserve_inouts.push(*inout_id);
                        inout_dispositions.push((*inout_id, ViaStateDisposition::Omitted));
                    }
                    InOutUsage::InjectiveCarried => {
                        inout_dispositions.push((*inout_id, ViaStateDisposition::Carried));
                    }
                    InOutUsage::Lossy(use_span) => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            format!(
                                "`inout` parameter '{inout_name}' cannot be transformed or summarized in a `via` arm body; carry `{inout_name}` directly in a pure constructor or omit it for automatic preservation"
                            ),
                            Some(use_span),
                        ));
                        ok = false;
                    }
                }
            }

            typed_arms.push(TypedViaArm {
                pattern: tpat,
                guard: tguard,
                body: tbody,
                auto_preserve_inouts,
                inout_dispositions,
                span: arm.span,
            });
        }

        // 4. Exhaustiveness, no catch-all wildcard on Enum/Bool/Option, and no duplicate/overlapping arms.
        if arm_patterns.len() == via_ast.arms.len()
            && !self.check_via_exhaustiveness_and_overlap(&fsig.ret_ty, &arm_patterns, via_ast.span)
        {
            ok = false;
        }

        if ok {
            Some(TypedViaClause {
                contract_id: csig.id,
                contract_version: imp.version.clone().or_else(|| csig.version.clone()),
                contract_param_map,
                ret_binder_id,
                ret_binder_name: via_ast.ret_binder.clone(),
                old_param_locals,
                arms: typed_arms,
                span: via_ast.span,
            })
        } else {
            None
        }
    }

    fn check_via_exhaustiveness_and_overlap(
        &mut self,
        ret_ty: &ValType,
        arms: &[(TypedPattern, Span)],
        via_span: Span,
    ) -> bool {
        if arms.is_empty() {
            self.diags.push(Diagnostic::new(
                DiagCode::E0215InvalidViaClause,
                "`via` clause must have at least one arm",
                Some(via_span),
            ));
            return false;
        }

        let mut ok = true;

        // Forbid top-level wildcard or variable catch-all when return type is Enum, Bool, or Option.
        if matches!(
            ret_ty,
            ValType::Enum(_, _) | ValType::Bool | ValType::Option(_)
        ) {
            for (pat, arm_span) in arms {
                if matches!(pat, TypedPattern::Wildcard(_) | TypedPattern::Bind { .. }) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        format!(
                            "top-level catch-all pattern (`_` or variable) is forbidden in `via` clause for `{ret_ty}`; match each variant explicitly"
                        ),
                        Some(*arm_span),
                    ));
                    ok = false;
                }
            }
        }

        // Check duplicate/overlapping (subsumed) arms.
        for (idx, (pat, arm_span)) in arms.iter().enumerate() {
            if arms[..idx]
                .iter()
                .any(|(prev, _)| self.pattern_subsumed(prev, pat))
            {
                let detail = match pat {
                    TypedPattern::EnumVariant {
                        enum_id,
                        variant_idx,
                        ..
                    } => {
                        let edecl = &self.enum_decls[enum_id];
                        let vname = &edecl.variants[*variant_idx].0;
                        format!(
                            "duplicate or overlapping `via` arm for variant '{}::{vname}'",
                            edecl.name
                        )
                    }
                    TypedPattern::BoolLit(b, _) => format!("duplicate `via` arm for `{b}`"),
                    TypedPattern::OptionNone(_) => "duplicate `via` arm for `None`".to_string(),
                    _ => "duplicate or unreachable `via` arm".to_string(),
                };
                self.diags.push(Diagnostic::new(
                    DiagCode::E0215InvalidViaClause,
                    detail,
                    Some(*arm_span),
                ));
                ok = false;
            }
        }

        // Check exhaustive pattern coverage (ignoring guards, since guards contribute to AdapterOk).
        let rows: Vec<Vec<TypedPattern>> = arms.iter().map(|(p, _)| vec![p.clone()]).collect();
        if !self.matrix_exhaustive(std::slice::from_ref(ret_ty), &rows) {
            let msg = if let ValType::Enum(eid, ename) = ret_ty {
                let edecl = &self.enum_decls[eid];
                let missing: Vec<&str> = edecl
                    .variants
                    .iter()
                    .enumerate()
                    .filter(|(vidx, (_, pty))| {
                        let sub_rows: Vec<Vec<TypedPattern>> = arms
                            .iter()
                            .filter_map(|(p, _)| match p {
                                TypedPattern::EnumVariant {
                                    enum_id,
                                    variant_idx,
                                    payload,
                                    ..
                                } if enum_id == eid && variant_idx == vidx => match payload {
                                    Some(sub) => Some(vec![(**sub).clone()]),
                                    None => Some(vec![]),
                                },
                                _ => None,
                            })
                            .collect();
                        match pty {
                            None => sub_rows.is_empty(),
                            Some(inner) => {
                                !self.matrix_exhaustive(std::slice::from_ref(inner), &sub_rows)
                            }
                        }
                    })
                    .map(|(_, (vname, _))| vname.as_str())
                    .collect();
                if missing.is_empty() {
                    format!("`via` clause is not exhaustive for enum '{ename}'")
                } else {
                    format!(
                        "`via` clause for enum '{ename}' does not cover variant(s): {}",
                        missing.join(", ")
                    )
                }
            } else {
                format!("`via` clause is not exhaustive for return type '{ret_ty}'")
            };
            self.diags.push(Diagnostic::new(
                DiagCode::E0215InvalidViaClause,
                msg,
                Some(via_span),
            ));
            ok = false;
        }

        ok
    }

    fn pattern_subsumed(&self, earlier: &TypedPattern, later: &TypedPattern) -> bool {
        if self.is_irrefutable(earlier) {
            return true;
        }
        match (earlier, later) {
            (TypedPattern::BoolLit(a, _), TypedPattern::BoolLit(b, _)) => a == b,
            (TypedPattern::IntLit(a, _), TypedPattern::IntLit(b, _)) => a == b,
            (TypedPattern::U64Lit(a, _), TypedPattern::U64Lit(b, _)) => a == b,
            (TypedPattern::OptionNone(_), TypedPattern::OptionNone(_)) => true,
            (TypedPattern::OptionSome(a, _), TypedPattern::OptionSome(b, _)) => {
                self.pattern_subsumed(a, b)
            }
            (
                TypedPattern::EnumVariant {
                    enum_id: e1,
                    variant_idx: v1,
                    payload: p1,
                    ..
                },
                TypedPattern::EnumVariant {
                    enum_id: e2,
                    variant_idx: v2,
                    payload: p2,
                    ..
                },
            ) => {
                e1 == e2
                    && v1 == v2
                    && match (p1, p2) {
                        (None, None) => true,
                        (Some(a), Some(b)) => self.pattern_subsumed(a, b),
                        _ => false,
                    }
            }
            (TypedPattern::Tuple(a, _), TypedPattern::Tuple(b, _)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.pattern_subsumed(x, y))
            }
            _ => false,
        }
    }

    fn matrix_exhaustive(&self, tys: &[ValType], rows: &[Vec<TypedPattern>]) -> bool {
        if rows.is_empty() {
            return false;
        }
        if tys.is_empty() {
            return true;
        }
        let head_ty = &tys[0];
        let tail_tys = &tys[1..];
        let dummy_span = Span::new(crate::span::FileId(0), 0, 0);

        if rows.iter().all(|r| self.is_irrefutable(&r[0])) {
            let next_rows: Vec<Vec<TypedPattern>> = rows.iter().map(|r| r[1..].to_vec()).collect();
            return self.matrix_exhaustive(tail_tys, &next_rows);
        }

        match head_ty {
            ValType::Bool => [true, false].into_iter().all(|b| {
                let next_rows: Vec<Vec<TypedPattern>> = rows
                    .iter()
                    .filter_map(|r| match &r[0] {
                        TypedPattern::BoolLit(v, _) if *v == b => Some(r[1..].to_vec()),
                        p if self.is_irrefutable(p) => Some(r[1..].to_vec()),
                        _ => None,
                    })
                    .collect();
                self.matrix_exhaustive(tail_tys, &next_rows)
            }),
            ValType::Option(inner) => {
                let none_rows: Vec<Vec<TypedPattern>> = rows
                    .iter()
                    .filter_map(|r| match &r[0] {
                        TypedPattern::OptionNone(_) => Some(r[1..].to_vec()),
                        p if self.is_irrefutable(p) => Some(r[1..].to_vec()),
                        _ => None,
                    })
                    .collect();
                if !self.matrix_exhaustive(tail_tys, &none_rows) {
                    return false;
                }
                let some_rows: Vec<Vec<TypedPattern>> = rows
                    .iter()
                    .filter_map(|r| match &r[0] {
                        TypedPattern::OptionSome(sub, _) => {
                            let mut nr = Vec::with_capacity(r.len());
                            nr.push((**sub).clone());
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        p if self.is_irrefutable(p) => {
                            let mut nr = Vec::with_capacity(r.len());
                            nr.push(TypedPattern::Wildcard(dummy_span));
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        _ => None,
                    })
                    .collect();
                let mut some_tys = Vec::with_capacity(tys.len());
                some_tys.push((**inner).clone());
                some_tys.extend_from_slice(tail_tys);
                self.matrix_exhaustive(&some_tys, &some_rows)
            }
            ValType::Enum(eid, _) => {
                let edecl = &self.enum_decls[eid];
                edecl
                    .variants
                    .iter()
                    .enumerate()
                    .all(|(vidx, (_, pty))| match pty {
                        None => {
                            let next_rows: Vec<Vec<TypedPattern>> = rows
                                .iter()
                                .filter_map(|r| match &r[0] {
                                    TypedPattern::EnumVariant {
                                        enum_id,
                                        variant_idx,
                                        payload: None,
                                        ..
                                    } if enum_id == eid && *variant_idx == vidx => {
                                        Some(r[1..].to_vec())
                                    }
                                    p if self.is_irrefutable(p) => Some(r[1..].to_vec()),
                                    _ => None,
                                })
                                .collect();
                            self.matrix_exhaustive(tail_tys, &next_rows)
                        }
                        Some(inner) => {
                            let next_rows: Vec<Vec<TypedPattern>> = rows
                                .iter()
                                .filter_map(|r| match &r[0] {
                                    TypedPattern::EnumVariant {
                                        enum_id,
                                        variant_idx,
                                        payload: Some(sub),
                                        ..
                                    } if enum_id == eid && *variant_idx == vidx => {
                                        let mut nr = Vec::with_capacity(r.len());
                                        nr.push((**sub).clone());
                                        nr.extend_from_slice(&r[1..]);
                                        Some(nr)
                                    }
                                    p if self.is_irrefutable(p) => {
                                        let mut nr = Vec::with_capacity(r.len());
                                        nr.push(TypedPattern::Wildcard(dummy_span));
                                        nr.extend_from_slice(&r[1..]);
                                        Some(nr)
                                    }
                                    _ => None,
                                })
                                .collect();
                            let mut next_tys = Vec::with_capacity(tys.len());
                            next_tys.push(inner.clone());
                            next_tys.extend_from_slice(tail_tys);
                            self.matrix_exhaustive(&next_tys, &next_rows)
                        }
                    })
            }
            ValType::Tuple(elem_tys) => {
                let next_rows: Vec<Vec<TypedPattern>> = rows
                    .iter()
                    .filter_map(|r| match &r[0] {
                        TypedPattern::Tuple(sub, _) if sub.len() == elem_tys.len() => {
                            let mut nr = Vec::with_capacity(sub.len() + r.len() - 1);
                            nr.extend(sub.iter().cloned());
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        p if self.is_irrefutable(p) => {
                            let mut nr = Vec::with_capacity(elem_tys.len() + r.len() - 1);
                            for _ in 0..elem_tys.len() {
                                nr.push(TypedPattern::Wildcard(dummy_span));
                            }
                            nr.extend_from_slice(&r[1..]);
                            Some(nr)
                        }
                        _ => None,
                    })
                    .collect();
                let mut next_tys = Vec::with_capacity(elem_tys.len() + tail_tys.len());
                next_tys.extend(elem_tys.iter().cloned());
                next_tys.extend_from_slice(tail_tys);
                self.matrix_exhaustive(&next_tys, &next_rows)
            }
            _ => {
                let next_rows: Vec<Vec<TypedPattern>> = rows
                    .iter()
                    .filter(|r| self.is_irrefutable(&r[0]))
                    .map(|r| r[1..].to_vec())
                    .collect();
                self.matrix_exhaustive(tail_tys, &next_rows)
            }
        }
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
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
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
            closure_depth: 0,
            old_ctx: OldContext::Disallowed,
        };
        let mut typed_inputs = Vec::new();
        for (inp, pty) in d.inputs.iter().zip(&csig.param_tys) {
            if let Some(ti) = self.check_expr_expect(inp, &empty_scope, ctx, pty) {
                typed_inputs.push(ti);
            }
        }
        let texpect = match &d.expect {
            DecisionExpectAst::Exact(expr) => {
                let Some(te) = self.check_expr_expect(expr, &empty_scope, ctx, &csig.ret_ty) else {
                    return;
                };
                TypedDecisionExpect::Exact(te)
            }
            DecisionExpectAst::Where {
                binder,
                predicate,
                span,
                ..
            } => {
                let binder_id = self.alloc_local();
                let mut where_scope = BTreeMap::new();
                if binder != "_" {
                    where_scope.insert(
                        binder.clone(),
                        LocalBinding {
                            id: binder_id,
                            ty: csig.ret_ty.clone(),
                            mutable: false,
                            closure_depth: 0,
                        },
                    );
                }
                let Some(tpred) =
                    self.check_expr_expect(predicate, &where_scope, ctx, &ValType::Bool)
                else {
                    return;
                };
                if let Some(inout_span) = find_inout_call_in_expr(&tpred) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0214InvalidInOut,
                        "`inout` calls are not allowed inside `decision` `expect_where` predicate",
                        Some(inout_span),
                    ));
                    return;
                }
                TypedDecisionExpect::Where {
                    binder_id,
                    binder_name: binder.clone(),
                    predicate: tpred,
                    span: *span,
                }
            }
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

    fn resolve_enum_variant(
        &mut self,
        qualifier: Option<&str>,
        vname: &str,
        expected: Option<&ValType>,
        span: Span,
    ) -> Option<(EnumId, usize, Option<ValType>)> {
        if let Some(q) = qualifier {
            let Some(&eid) = self.enum_ids.get(q) else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown enum '{q}'"),
                    Some(span),
                ));
                return None;
            };
            let edecl = &self.enum_decls[&eid];
            let Some((idx, (_, pty))) = edecl
                .variants
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == vname)
            else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("enum '{q}' has no variant '{vname}'"),
                    Some(span),
                ));
                return None;
            };
            return Some((eid, idx, pty.clone()));
        }

        let candidates = self.variant_index.get(vname)?.clone();
        if let Some(ValType::Enum(exp_eid, _)) = expected
            && let Some(&(_, idx)) = candidates.iter().find(|(eid, _)| eid == exp_eid)
        {
            let pty = self.enum_decls[exp_eid].variants[idx].1.clone();
            return Some((*exp_eid, idx, pty));
        }
        if candidates.len() == 1 {
            let (eid, idx) = candidates[0];
            let pty = self.enum_decls[&eid].variants[idx].1.clone();
            Some((eid, idx, pty))
        } else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("ambiguous unqualified enum variant '{vname}'; qualify as `Enum::{vname}`"),
                Some(span),
            ));
            None
        }
    }

    fn check_pattern(
        &mut self,
        pat: &PatternAst,
        expected_ty: &ValType,
        closure_depth: u32,
        seen_names: &mut BTreeSet<String>,
        scope_out: &mut BTreeMap<String, LocalBinding>,
    ) -> Option<TypedPattern> {
        match pat {
            PatternAst::Wildcard(span) => Some(TypedPattern::Wildcard(*span)),
            PatternAst::BoolLit(b, span) => {
                if *expected_ty != ValType::Bool {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("boolean pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::BoolLit(*b, *span))
            }
            PatternAst::IntLit(n, span) => match expected_ty {
                ValType::Int => Some(TypedPattern::IntLit(n.clone(), *span)),
                ValType::U64 => {
                    if n.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "negative integer pattern cannot match `u64`",
                            Some(*span),
                        ));
                        return None;
                    }
                    let u = n.to_u64()?;
                    Some(TypedPattern::U64Lit(u, *span))
                }
                _ => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("integer pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    None
                }
            },
            PatternAst::U64Lit(u, span) => {
                if *expected_ty != ValType::U64 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`u64` pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::U64Lit(*u, *span))
            }
            PatternAst::Tuple(subpats, span) => {
                let ValType::Tuple(elem_tys) = expected_ty else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("tuple pattern cannot match non-tuple type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                };
                if subpats.len() != elem_tys.len() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0204ArityMismatch,
                        format!(
                            "tuple pattern has {} elements, expected {}",
                            subpats.len(),
                            elem_tys.len()
                        ),
                        Some(*span),
                    ));
                    return None;
                }
                let mut tsubs = Vec::with_capacity(subpats.len());
                for (sp, et) in subpats.iter().zip(elem_tys) {
                    tsubs.push(self.check_pattern(sp, et, closure_depth, seen_names, scope_out)?);
                }
                Some(TypedPattern::Tuple(tsubs, *span))
            }
            PatternAst::Path {
                qualifier,
                name,
                payload,
                span,
            } => {
                // 1. Built-in `Option::Some` / `Option::None`
                if (qualifier.as_deref() == Some("Option") || qualifier.is_none())
                    && (name == "Some" || name == "None")
                {
                    let ValType::Option(inner_ty) = expected_ty else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("`{name}` pattern requires `Option<_>`, got {expected_ty}"),
                            Some(*span),
                        ));
                        return None;
                    };
                    if name == "None" {
                        if payload.is_some() {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0204ArityMismatch,
                                "`None` takes no payload",
                                Some(*span),
                            ));
                            return None;
                        }
                        return Some(TypedPattern::OptionNone(*span));
                    } else {
                        let Some(sub) = payload else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0204ArityMismatch,
                                "`Some(...)` requires a payload pattern",
                                Some(*span),
                            ));
                            return None;
                        };
                        let tsub = self.check_pattern(
                            sub,
                            inner_ty,
                            closure_depth,
                            seen_names,
                            scope_out,
                        )?;
                        return Some(TypedPattern::OptionSome(Box::new(tsub), *span));
                    }
                }

                // 2. Enum variant pattern (qualified, payload-carrying, or matching an Enum scrutinee's unit variant!)
                if qualifier.is_some()
                    || payload.is_some()
                    || (matches!(expected_ty, ValType::Enum(eid, _) if self.enum_decls[eid].variants.iter().any(|(vn, _)| vn == name)))
                {
                    let (eid, vidx, exp_pty) = self.resolve_enum_variant(
                        qualifier.as_deref(),
                        name,
                        Some(expected_ty),
                        *span,
                    )?;
                    let ename = self.enum_decls[&eid].name.clone();
                    if *expected_ty != ValType::Enum(eid, ename.clone()) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!(
                                "variant '{}::{name}' has type {ename}, expected {expected_ty}",
                                ename
                            ),
                            Some(*span),
                        ));
                        return None;
                    }
                    match (exp_pty, payload) {
                        (None, None) => {
                            return Some(TypedPattern::EnumVariant {
                                enum_id: eid,
                                variant_idx: vidx,
                                payload: None,
                                span: *span,
                            });
                        }
                        (Some(pty), Some(sub)) => {
                            let tsub = self.check_pattern(
                                sub,
                                &pty,
                                closure_depth,
                                seen_names,
                                scope_out,
                            )?;
                            return Some(TypedPattern::EnumVariant {
                                enum_id: eid,
                                variant_idx: vidx,
                                payload: Some(Box::new(tsub)),
                                span: *span,
                            });
                        }
                        (exp, act) => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0204ArityMismatch,
                                format!(
                                    "variant '{}::{name}' expects {} payload(s), got {}",
                                    ename,
                                    usize::from(exp.is_some()),
                                    usize::from(act.is_some())
                                ),
                                Some(*span),
                            ));
                            return None;
                        }
                    }
                }

                // 3. Otherwise, variable binder pattern `x`!
                if !seen_names.insert(name.clone()) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0201DuplicateSymbol,
                        format!("duplicate variable '{name}' in pattern"),
                        Some(*span),
                    ));
                    return None;
                }
                let id = self.alloc_local();
                scope_out.insert(
                    name.clone(),
                    LocalBinding {
                        id,
                        ty: expected_ty.clone(),
                        mutable: false,
                        closure_depth,
                    },
                );
                Some(TypedPattern::Bind {
                    id,
                    name: name.clone(),
                    ty: expected_ty.clone(),
                    span: *span,
                })
            }
        }
    }

    fn is_irrefutable(&self, pat: &TypedPattern) -> bool {
        match pat {
            TypedPattern::Wildcard(_) | TypedPattern::Bind { .. } => true,
            TypedPattern::Tuple(ps, _) => ps.iter().all(|p| self.is_irrefutable(p)),
            _ => false,
        }
    }

    fn is_match_exhaustive(&self, scrut_ty: &ValType, arms: &[TypedMatchArm]) -> bool {
        if arms
            .iter()
            .any(|a| a.guard.is_none() && self.is_irrefutable(&a.pattern))
        {
            return true;
        }
        match scrut_ty {
            ValType::Bool => {
                let t = arms.iter().any(|a| {
                    a.guard.is_none() && matches!(a.pattern, TypedPattern::BoolLit(true, _))
                });
                let f = arms.iter().any(|a| {
                    a.guard.is_none() && matches!(a.pattern, TypedPattern::BoolLit(false, _))
                });
                t && f
            }
            ValType::Option(_) => {
                let has_none = arms
                    .iter()
                    .any(|a| a.guard.is_none() && matches!(a.pattern, TypedPattern::OptionNone(_)));
                let has_some = arms.iter().any(|a| {
                    a.guard.is_none()
                        && matches!(&a.pattern, TypedPattern::OptionSome(p, _) if self.is_irrefutable(p))
                });
                has_none && has_some
            }
            ValType::Enum(eid, _) => {
                let edecl = &self.enum_decls[eid];
                (0..edecl.variants.len()).all(|vidx| {
                    let has_payload = edecl.variants[vidx].1.is_some();
                    arms.iter().any(|a| {
                        a.guard.is_none()
                            && match (&a.pattern, has_payload) {
                                (
                                    TypedPattern::EnumVariant {
                                        enum_id,
                                        variant_idx,
                                        payload: None,
                                        ..
                                    },
                                    false,
                                ) => enum_id == eid && *variant_idx == vidx,
                                (
                                    TypedPattern::EnumVariant {
                                        enum_id,
                                        variant_idx,
                                        payload: Some(sub),
                                        ..
                                    },
                                    true,
                                ) => {
                                    enum_id == eid
                                        && *variant_idx == vidx
                                        && self.is_irrefutable(sub)
                                }
                                _ => false,
                            }
                    })
                })
            }
            _ => false,
        }
    }

    fn collection_iter_elem_ty(&mut self, cty: &ValType, span: Span) -> Option<ValType> {
        match cty {
            ValType::List(t) => Some((**t).clone()),
            ValType::Map(k, v) => Some(ValType::Tuple(vec![(**k).clone(), (**v).clone()])),
            other => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    format!(
                        "cannot iterate over type '{other}'; expected `List<T>` or `Map<K, V>`"
                    ),
                    Some(span),
                ));
                None
            }
        }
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
                if let Some(b) = scope.get(name) {
                    return Some(TypedExpr {
                        kind: TypedExprKind::Local {
                            id: b.id,
                            name: name.clone(),
                        },
                        ty: Some(b.ty.clone()),
                        diverges: false,
                        span: *span,
                    });
                }
                if name == "None" {
                    let Some(ValType::Option(inner)) = expected else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "cannot infer element type of bare `None`; add type annotation",
                            Some(*span),
                        ));
                        return None;
                    };
                    return Some(TypedExpr {
                        kind: TypedExprKind::OptionNone {
                            elem_ty: (**inner).clone(),
                        },
                        ty: Some(ValType::Option(inner.clone())),
                        diverges: false,
                        span: *span,
                    });
                }
                if self.variant_index.contains_key(name) {
                    let (eid, vidx, pty) =
                        self.resolve_enum_variant(None, name, expected, *span)?;
                    if pty.is_some() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("enum variant '{name}' requires payload arguments"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let ename = self.enum_decls[&eid].name.clone();
                    return Some(TypedExpr {
                        kind: TypedExprKind::EnumLit {
                            id: eid,
                            variant_idx: vidx,
                            payload: None,
                        },
                        ty: Some(ValType::Enum(eid, ename)),
                        diverges: false,
                        span: *span,
                    });
                }
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown variable '{name}'"),
                    Some(*span),
                ));
                None
            }
            ExprAst::Old { expr: inner, span } => match ctx.old_ctx {
                OldContext::ViaGuard(old_map) => {
                    let ExprAst::Var {
                        name,
                        span: inner_span,
                    } = inner.as_ref()
                    else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            "`old(...)` may only wrap an `inout` parameter identifier",
                            Some(*span),
                        ));
                        return None;
                    };
                    let Some((old_id, ty)) = old_map.get(name) else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0215InvalidViaClause,
                            format!(
                                "`old({name})` is only valid for `inout` parameters of this function"
                            ),
                            Some(*inner_span),
                        ));
                        return None;
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::Local {
                            id: *old_id,
                            name: format!("old({name})"),
                        },
                        ty: Some(ty.clone()),
                        diverges: false,
                        span: *span,
                    })
                }
                OldContext::ViaBody => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        "`old(...)` is not allowed in a `via` arm body; carry the post-call `inout` state directly or omit it for automatic preservation",
                        Some(*span),
                    ));
                    None
                }
                OldContext::Disallowed => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0215InvalidViaClause,
                        "`old(...)` is only allowed in `implements` bindings and `via` arm guards",
                        Some(*span),
                    ));
                    None
                }
            },
            ExprAst::PathUnit {
                qualifier,
                name,
                span,
            } => {
                if qualifier == "Checked"
                    || matches!(
                        self.resolved_aliases.get(qualifier),
                        Some(ValType::Checked { .. })
                    )
                {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "`{qualifier}::{name}` is not a unit value; use `{qualifier}::check(x)` or `{qualifier}::from_proved(x)`"
                        ),
                        Some(*span),
                    ));
                    return None;
                }
                if qualifier == "Option" && name == "None" {
                    let Some(ValType::Option(inner)) = expected else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "cannot infer element type of `Option::None`",
                            Some(*span),
                        ));
                        return None;
                    };
                    return Some(TypedExpr {
                        kind: TypedExprKind::OptionNone {
                            elem_ty: (**inner).clone(),
                        },
                        ty: Some(ValType::Option(inner.clone())),
                        diverges: false,
                        span: *span,
                    });
                }
                let (eid, vidx, pty) =
                    self.resolve_enum_variant(Some(qualifier), name, expected, *span)?;
                if pty.is_some() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0204ArityMismatch,
                        format!("variant '{qualifier}::{name}' requires a payload argument"),
                        Some(*span),
                    ));
                    return None;
                }
                let ename = self.enum_decls[&eid].name.clone();
                Some(TypedExpr {
                    kind: TypedExprKind::EnumLit {
                        id: eid,
                        variant_idx: vidx,
                        payload: None,
                    },
                    ty: Some(ValType::Enum(eid, ename)),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::PathCall {
                qualifier,
                type_args,
                name,
                name_span,
                args,
                span,
            } => self.check_path_call(
                qualifier.as_deref(),
                type_args,
                name,
                *name_span,
                args,
                *span,
                scope,
                ctx,
                expected,
            ),
            ExprAst::Tuple { items, span } => {
                let exp_tys: Option<&[ValType]> = match expected {
                    Some(ValType::Tuple(ts)) if ts.len() == items.len() => Some(ts.as_slice()),
                    _ => None,
                };
                let mut titems = Vec::with_capacity(items.len());
                let mut elem_tys = Vec::with_capacity(items.len());
                for (idx, it) in items.iter().enumerate() {
                    let hint = exp_tys.map(|ts| &ts[idx]);
                    let te = self.check_expr(it, scope, ctx, hint)?;
                    let Some(t) = te.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "tuple element has no value",
                            Some(it.span()),
                        ));
                        return None;
                    };
                    elem_tys.push(t);
                    titems.push(te);
                }
                Some(TypedExpr {
                    kind: TypedExprKind::TupleLit(titems),
                    ty: Some(ValType::Tuple(elem_tys)),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::TupleIndex { base, index, span } => {
                let tb = self.check_expr(base, scope, ctx, None)?;
                let Some(ValType::Tuple(ts)) = tb.ty.clone() else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("tuple projection '.{index}' requires a tuple value"),
                        Some(*span),
                    ));
                    return None;
                };
                if *index >= ts.len() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!(
                            "tuple index .{index} out of bounds for tuple of length {}",
                            ts.len()
                        ),
                        Some(*span),
                    ));
                    return None;
                }
                let ety = ts[*index].clone();
                Some(TypedExpr {
                    kind: TypedExprKind::TupleProj {
                        tuple: Box::new(tb),
                        index: *index,
                    },
                    ty: Some(ety),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::ListLit { items, span } => {
                let hint_elem = match expected {
                    Some(ValType::List(t)) => Some(t.as_ref()),
                    _ => None,
                };
                if items.is_empty() {
                    let Some(ety) = hint_elem else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "cannot infer element type of empty list `[]`; add type annotation",
                            Some(*span),
                        ));
                        return None;
                    };
                    return Some(TypedExpr {
                        kind: TypedExprKind::ListLit {
                            elem_ty: ety.clone(),
                            items: vec![],
                        },
                        ty: Some(ValType::List(Box::new(ety.clone()))),
                        diverges: false,
                        span: *span,
                    });
                }
                let first = self.check_expr(&items[0], scope, ctx, hint_elem)?;
                let Some(elem_ty) = first.ty.clone() else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        "list element has no value",
                        Some(items[0].span()),
                    ));
                    return None;
                };
                let mut titems = Vec::with_capacity(items.len());
                titems.push(first);
                for it in &items[1..] {
                    titems.push(self.check_expr_expect(it, scope, ctx, &elem_ty)?);
                }
                Some(TypedExpr {
                    kind: TypedExprKind::ListLit {
                        elem_ty: elem_ty.clone(),
                        items: titems,
                    },
                    ty: Some(ValType::List(Box::new(elem_ty))),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::BraceInit {
                type_name,
                type_span,
                entries,
                span,
            } => self.check_brace_init(type_name, *type_span, entries, *span, scope, ctx, expected),
            ExprAst::Field {
                base,
                field,
                field_span,
                span,
            } => {
                let tb = self.check_expr(base, scope, ctx, None)?;
                let Some(ValType::Struct(sid, sname)) = tb.ty.clone() else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("field access '.{field}' requires a struct value"),
                        Some(*field_span),
                    ));
                    return None;
                };
                let sdecl = &self.struct_decls[&sid];
                let Some((fidx, (_, fty))) = sdecl
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, (n, _))| n == field)
                else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("struct '{sname}' has no field '{field}'"),
                        Some(*field_span),
                    ));
                    return None;
                };
                let fty = fty.clone();
                Some(TypedExpr {
                    kind: TypedExprKind::FieldProj {
                        base: Box::new(tb),
                        struct_id: sid,
                        field_idx: fidx,
                        field_name: field.clone(),
                    },
                    ty: Some(fty),
                    diverges: false,
                    span: *span,
                })
            }
            ExprAst::MethodCall {
                receiver,
                method,
                method_span,
                args,
                span,
            } => self.check_method_call(receiver, method, *method_span, args, *span, scope, ctx),
            ExprAst::Closure { span, .. } => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0103UnsupportedSyntax,
                    "closures are only allowed directly inside collection combinators (`fold`, `map`, `filter`, `map_values`)",
                    Some(*span),
                ));
                None
            }
            ExprAst::Quantifier {
                kind,
                pattern,
                coll,
                body,
                span,
            } => {
                let tcoll = self.check_expr(coll, scope, ctx, None)?;
                let cty = tcoll.ty.clone()?;
                let elem_ty = self.collection_iter_elem_ty(&cty, coll.span())?;
                let mut q_scope = scope.clone();
                let mut seen = BTreeSet::new();
                let inner_depth = ctx.closure_depth + 1;
                let tpat =
                    self.check_pattern(pattern, &elem_ty, inner_depth, &mut seen, &mut q_scope)?;
                if !self.is_irrefutable(&tpat) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "quantifier binder pattern must be irrefutable (variable, `_`, or tuple)",
                        Some(pattern.span()),
                    ));
                    return None;
                }
                let inner_ctx = CheckCtx {
                    ret_ty: None,
                    law_target: ctx.law_target,
                    closure_depth: inner_depth,
                    old_ctx: ctx.old_ctx,
                };
                let tbody = self.check_expr_expect(body, &q_scope, inner_ctx, &ValType::Bool)?;
                Some(TypedExpr {
                    kind: TypedExprKind::Quantifier {
                        kind: *kind,
                        pattern: tpat,
                        elem_ty,
                        coll: Box::new(tcoll),
                        body: Box::new(tbody),
                    },
                    ty: Some(ValType::Bool),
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
                    let hint = match expected {
                        Some(ValType::U64) => Some(&ValType::U64),
                        Some(ValType::Int) => Some(&ValType::Int),
                        _ => None,
                    };
                    let tl = self.check_expr(lhs, scope, ctx, hint)?;
                    let Some(lt) = tl.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "arithmetic operand must produce a value",
                            Some(lhs.span()),
                        ));
                        return None;
                    };
                    if lt != ValType::Int && lt != ValType::U64 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("arithmetic requires `Int` or `u64` operands, got {lt}"),
                            Some(lhs.span()),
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
                        ty: Some(lt),
                        diverges: false,
                        span: *span,
                    })
                }
                BinOp::Concat => {
                    let tl = self.check_expr(lhs, scope, ctx, expected)?;
                    let Some(lt @ ValType::List(_)) = tl.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "`++` requires `List<T>` operands",
                            Some(lhs.span()),
                        ));
                        return None;
                    };
                    let tr = self.check_expr_expect(rhs, scope, ctx, &lt)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::Concat,
                            lhs: Box::new(tl),
                            rhs: Box::new(tr),
                        },
                        ty: Some(lt),
                        diverges: false,
                        span: *span,
                    })
                }
                BinOp::Eq | BinOp::Ne => {
                    let tl = self.check_expr(lhs, scope, ctx, None);
                    if let Some(tl) = tl
                        && let Some(lt) = tl.ty.clone()
                    {
                        let tr = self.check_expr_expect(rhs, scope, ctx, &lt)?;
                        return Some(TypedExpr {
                            kind: TypedExprKind::Binary {
                                op: *op,
                                lhs: Box::new(tl),
                                rhs: Box::new(tr),
                            },
                            ty: Some(ValType::Bool),
                            diverges: false,
                            span: *span,
                        });
                    }
                    None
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
            ExprAst::Match {
                scrutinee,
                arms,
                span,
            } => {
                let ts = self.check_expr(scrutinee, scope, ctx, None)?;
                let Some(scrut_ty) = ts.ty.clone() else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        "`match` scrutinee has no value",
                        Some(scrutinee.span()),
                    ));
                    return None;
                };
                let mut tarms = Vec::with_capacity(arms.len());
                let mut arm_ty: Option<ValType> = expected.cloned();
                let mut all_diverge = !arms.is_empty();
                let mut saw_void_arm = false;

                for arm in arms {
                    let mut arm_scope = scope.clone();
                    let mut seen = BTreeSet::new();
                    let tpat = self.check_pattern(
                        &arm.pattern,
                        &scrut_ty,
                        ctx.closure_depth,
                        &mut seen,
                        &mut arm_scope,
                    )?;
                    let tguard = match &arm.guard {
                        Some(g) => {
                            Some(self.check_expr_expect(g, &arm_scope, ctx, &ValType::Bool)?)
                        }
                        None => None,
                    };
                    let tbody = self.check_expr(&arm.body, &arm_scope, ctx, arm_ty.as_ref())?;
                    if !tbody.diverges {
                        all_diverge = false;
                        match (&arm_ty, &tbody.ty) {
                            (Some(exp_t), Some(act_t)) if exp_t != act_t => {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0203TypeMismatch,
                                    format!(
                                        "match arm type mismatch: expected {exp_t}, got {act_t}"
                                    ),
                                    Some(arm.body.span()),
                                ));
                                return None;
                            }
                            (None, Some(act_t)) => {
                                if saw_void_arm {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0203TypeMismatch,
                                        format!("match arm produces {act_t}, expected no value"),
                                        Some(arm.body.span()),
                                    ));
                                    return None;
                                }
                                arm_ty = Some(act_t.clone());
                            }
                            (Some(exp_t), None) => {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0203TypeMismatch,
                                    format!("match arm produces no value, expected {exp_t}"),
                                    Some(arm.body.span()),
                                ));
                                return None;
                            }
                            (None, None) => {
                                saw_void_arm = true;
                            }
                            _ => {}
                        }
                    }
                    tarms.push(TypedMatchArm {
                        pattern: tpat,
                        guard: tguard,
                        body: tbody,
                        span: arm.span,
                    });
                }

                if !self.is_match_exhaustive(&scrut_ty, &tarms) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0212NonExhaustiveMatch,
                        format!("non-exhaustive `match` on type '{scrut_ty}'"),
                        Some(*span),
                    ));
                    return None;
                }

                Some(TypedExpr {
                    kind: TypedExprKind::Match {
                        scrutinee: Box::new(ts),
                        arms: tarms,
                    },
                    ty: arm_ty,
                    diverges: all_diverge,
                    span: *span,
                })
            }
            ExprAst::Return { value, span } => {
                if ctx.closure_depth > 0 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "`return` is not allowed inside a closure or quantifier",
                        Some(*span),
                    ));
                    return None;
                }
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
                let (tstmts, block_diverges, local_scope) = self.check_stmts(stmts, scope, ctx)?;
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

    fn check_stmts(
        &mut self,
        stmts: &[StmtAst],
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
    ) -> Option<(Vec<TypedStmt>, bool, BTreeMap<String, LocalBinding>)> {
        let mut local_scope = scope.clone();
        let mut tstmts = Vec::with_capacity(stmts.len());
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
                                format!("let binding '{name}' initializer has no value type"),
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
                            closure_depth: ctx.closure_depth,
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
                    if binding.closure_depth < ctx.closure_depth {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0211ImmutableAssignment,
                            format!("closure cannot mutate outer variable '{name}'"),
                            Some(*name_span),
                        ));
                        return None;
                    }
                    let tv = self.check_expr_expect(value, &local_scope, ctx, &binding.ty)?;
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
                StmtAst::For {
                    pattern,
                    iter,
                    body,
                    span: sspan,
                } => {
                    let titer = self.check_expr(iter, &local_scope, ctx, None)?;
                    let cty = titer.ty.clone()?;
                    let elem_ty = self.collection_iter_elem_ty(&cty, iter.span())?;
                    let mut loop_scope = local_scope.clone();
                    let mut seen = BTreeSet::new();
                    let tpat = self.check_pattern(
                        pattern,
                        &elem_ty,
                        ctx.closure_depth,
                        &mut seen,
                        &mut loop_scope,
                    )?;
                    if !self.is_irrefutable(&tpat) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0103UnsupportedSyntax,
                            "`for` loop pattern must be irrefutable",
                            Some(pattern.span()),
                        ));
                        return None;
                    }
                    let (tbody_stmts, _, _) = self.check_stmts(body, &loop_scope, ctx)?;
                    tstmts.push(TypedStmt::For {
                        pattern: tpat,
                        elem_ty,
                        iter: titer,
                        body: tbody_stmts,
                        span: *sspan,
                    });
                }
                StmtAst::Expr {
                    expr: e,
                    span: sspan,
                } => {
                    // Desugar MVS in-place mutations (`m.set(k, v);`, `m.remove(k);`, `xs.push(v);`)
                    // on a mutable local (`let mut` or `inout`) into `TypedStmt::Assign`,
                    // unless the receiver is a `Checked<T, P>` value (which forbids direct mutation).
                    let recv_is_checked = if let ExprAst::MethodCall {
                        receiver, method, ..
                    } = e
                        && matches!(method.as_str(), "set" | "remove" | "push")
                    {
                        if let ExprAst::Var { name: rname, .. } = receiver.as_ref() {
                            local_scope
                                .get(rname)
                                .is_some_and(|b| matches!(b.ty, ValType::Checked { .. }))
                        } else {
                            let saved_len = self.diags.len();
                            let saved_local = self.next_local_id;
                            let saved_event = self.next_call_event_id;
                            let probe = self.check_expr(receiver, &local_scope, ctx, None);
                            self.diags.truncate(saved_len);
                            self.next_local_id = saved_local;
                            self.next_call_event_id = saved_event;
                            probe
                                .and_then(|te| te.ty)
                                .is_some_and(|t| matches!(t, ValType::Checked { .. }))
                        }
                    } else {
                        false
                    };
                    if !recv_is_checked
                        && let ExprAst::MethodCall {
                            receiver,
                            method,
                            args,
                            span: mspan,
                            ..
                        } = e
                        && matches!(method.as_str(), "set" | "remove" | "push")
                    {
                        let op_label = match method.as_str() {
                            "set" => "Map::set",
                            "remove" => "Map::remove",
                            "push" => "List::push",
                            _ => unreachable!(),
                        };
                        let ExprAst::Var {
                            name: rname,
                            span: rspan,
                        } = receiver.as_ref()
                        else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0211ImmutableAssignment,
                                format!(
                                    "`{op_label}` in statement position requires a mutable variable receiver (`let mut` or `inout`)"
                                ),
                                Some(receiver.span()),
                            ));
                            return None;
                        };
                        let Some(binding) = local_scope.get(rname).cloned() else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                format!("unknown variable '{rname}'"),
                                Some(*rspan),
                            ));
                            return None;
                        };
                        if !binding.mutable || binding.closure_depth < ctx.closure_depth {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0211ImmutableAssignment,
                                format!(
                                    "`{op_label}` requires mutable variable '{rname}' (`let mut` or `inout`) at the current scope"
                                ),
                                Some(*rspan),
                            ));
                            return None;
                        }
                        let recv_expr = TypedExpr {
                            kind: TypedExprKind::Local {
                                id: binding.id,
                                name: rname.clone(),
                            },
                            ty: Some(binding.ty.clone()),
                            diverges: false,
                            span: *rspan,
                        };
                        let updated = match method.as_str() {
                            "set" => {
                                let ValType::Map(kty, vty) = &binding.ty else {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0203TypeMismatch,
                                        format!(
                                            "`set` is only defined on `Map<K, V>`, got {}",
                                            binding.ty
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                };
                                if args.len() != 2 {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0204ArityMismatch,
                                        format!(
                                            "`Map::set` expects 2 arguments (key, value), got {}",
                                            args.len()
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                }
                                let tkey =
                                    self.check_expr_expect(&args[0], &local_scope, ctx, kty)?;
                                let tval =
                                    self.check_expr_expect(&args[1], &local_scope, ctx, vty)?;
                                TypedExpr {
                                    kind: TypedExprKind::ContainerOp(TypedContainerOp::MapInsert {
                                        map: Box::new(recv_expr),
                                        key: Box::new(tkey),
                                        val: Box::new(tval),
                                    }),
                                    ty: Some(binding.ty.clone()),
                                    diverges: false,
                                    span: *mspan,
                                }
                            }
                            "remove" => {
                                let ValType::Map(kty, _) = &binding.ty else {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0203TypeMismatch,
                                        format!(
                                            "`remove` is only defined on `Map<K, V>`, got {}",
                                            binding.ty
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                };
                                if args.len() != 1 {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0204ArityMismatch,
                                        format!(
                                            "`Map::remove` expects 1 argument (key), got {}",
                                            args.len()
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                }
                                let tkey =
                                    self.check_expr_expect(&args[0], &local_scope, ctx, kty)?;
                                TypedExpr {
                                    kind: TypedExprKind::ContainerOp(TypedContainerOp::MapRemove {
                                        map: Box::new(recv_expr),
                                        key: Box::new(tkey),
                                    }),
                                    ty: Some(binding.ty.clone()),
                                    diverges: false,
                                    span: *mspan,
                                }
                            }
                            "push" => {
                                let ValType::List(elem_ty) = &binding.ty else {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0203TypeMismatch,
                                        format!(
                                            "`push` is only defined on `List<T>`, got {}",
                                            binding.ty
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                };
                                if args.len() != 1 {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0204ArityMismatch,
                                        format!(
                                            "`List::push` expects 1 argument (element), got {}",
                                            args.len()
                                        ),
                                        Some(*mspan),
                                    ));
                                    return None;
                                }
                                let telem =
                                    self.check_expr_expect(&args[0], &local_scope, ctx, elem_ty)?;
                                TypedExpr {
                                    kind: TypedExprKind::ContainerOp(TypedContainerOp::ListPush {
                                        list: Box::new(recv_expr),
                                        elem: Box::new(telem),
                                    }),
                                    ty: Some(binding.ty.clone()),
                                    diverges: false,
                                    span: *mspan,
                                }
                            }
                            _ => unreachable!(),
                        };
                        tstmts.push(TypedStmt::Assign {
                            id: binding.id,
                            name: rname.clone(),
                            value: updated,
                            span: *sspan,
                        });
                        continue;
                    }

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

        Some((tstmts, block_diverges, local_scope))
    }

    #[allow(clippy::too_many_arguments)]
    fn check_path_call(
        &mut self,
        qualifier: Option<&str>,
        type_args: &[TypeAst],
        name: &str,
        name_span: Span,
        args: &[CallArgAst],
        span: Span,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: Option<&ValType>,
    ) -> Option<TypedExpr> {
        let reject_inout_args = |diags: &mut Vec<Diagnostic>, kind_label: &str| -> bool {
            let mut ok = true;
            for a in args {
                if a.is_inout {
                    diags.push(Diagnostic::new(
                        DiagCode::E0214InvalidInOut,
                        format!("`inout` argument is not allowed in {kind_label} '{name}'"),
                        Some(a.span),
                    ));
                    ok = false;
                }
            }
            ok
        };

        // 0. Built-in `Checked::<T, P>::check(x)` / `Checked::check(x)` / `<CheckedAlias>::check(x)`
        //    and `Checked::<T, P>::from_proved(x)` / `Checked::from_proved(x)` / `<CheckedAlias>::from_proved(x)`
        if qualifier == Some("Checked") {
            if name != "check" && name != "from_proved" {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0217InvalidCheckedType,
                    format!(
                        "unknown associated function `Checked::{name}`; expected `Checked::check` or `Checked::from_proved`"
                    ),
                    Some(name_span),
                ));
                return None;
            }
            let (inner_ty, pred_id, pred_name) = if !type_args.is_empty() {
                let synth = TypeAst::Named {
                    name: "Checked".to_string(),
                    args: type_args.to_vec(),
                    span,
                };
                let ValType::Checked {
                    inner,
                    pred_id,
                    pred_name,
                } = self.resolve_type(&synth)?
                else {
                    unreachable!()
                };
                (*inner, pred_id, pred_name)
            } else if name == "check" {
                let Some(ValType::Option(opt_inner)) = expected else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        "cannot infer `Checked<T, P>` target type for `Checked::check(...)`; specify `Checked::<T, P>::check(...)` or add a type annotation",
                        Some(span),
                    ));
                    return None;
                };
                let ValType::Checked {
                    inner,
                    pred_id,
                    pred_name,
                } = opt_inner.as_ref()
                else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "`Checked::check(...)` requires expected type `Option<Checked<T, P>>`, found `Option<{opt_inner}>`"
                        ),
                        Some(span),
                    ));
                    return None;
                };
                ((**inner).clone(), *pred_id, pred_name.clone())
            } else {
                let Some(ValType::Checked {
                    inner,
                    pred_id,
                    pred_name,
                }) = expected
                else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        "cannot infer `Checked<T, P>` target type for `Checked::from_proved(...)`; specify `Checked::<T, P>::from_proved(...)` or add a type annotation",
                        Some(span),
                    ));
                    return None;
                };
                ((**inner).clone(), *pred_id, pred_name.clone())
            };

            if !reject_inout_args(&mut self.diags, "Checked constructor") {
                return None;
            }
            if args.len() != 1 {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("`Checked::{name}` expects 1 argument, got {}", args.len()),
                    Some(span),
                ));
                return None;
            }
            let targ = self.check_expr_expect(&args[0].expr, scope, ctx, &inner_ty)?;
            let checked_ty = ValType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred_id,
                pred_name: pred_name.clone(),
            };
            return if name == "check" {
                Some(TypedExpr {
                    kind: TypedExprKind::CheckedCheck {
                        inner_ty,
                        pred_id,
                        pred_name,
                        expr: Box::new(targ),
                    },
                    ty: Some(ValType::Option(Box::new(checked_ty))),
                    diverges: false,
                    span,
                })
            } else {
                Some(TypedExpr {
                    kind: TypedExprKind::CheckedFromProved {
                        inner_ty,
                        pred_id,
                        pred_name,
                        expr: Box::new(targ),
                    },
                    ty: Some(checked_ty),
                    diverges: false,
                    span,
                })
            };
        }

        if let Some(q) = qualifier
            && let Some(ValType::Checked {
                inner,
                pred_id,
                pred_name,
            }) = self.resolved_aliases.get(q).cloned()
        {
            if !type_args.is_empty() {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0217InvalidCheckedType,
                    format!(
                        "type alias '{q}' already binds `Checked` type arguments and cannot take turbofish `::<...>`"
                    ),
                    Some(span),
                ));
                return None;
            }
            if name != "check" && name != "from_proved" {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0217InvalidCheckedType,
                    format!(
                        "unknown associated function `{q}::{name}`; expected `{q}::check` or `{q}::from_proved`"
                    ),
                    Some(name_span),
                ));
                return None;
            }
            if !reject_inout_args(&mut self.diags, "Checked constructor") {
                return None;
            }
            if args.len() != 1 {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("`{q}::{name}` expects 1 argument, got {}", args.len()),
                    Some(span),
                ));
                return None;
            }
            let inner_ty = *inner;
            let targ = self.check_expr_expect(&args[0].expr, scope, ctx, &inner_ty)?;
            let checked_ty = ValType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred_id,
                pred_name: pred_name.clone(),
            };
            return if name == "check" {
                Some(TypedExpr {
                    kind: TypedExprKind::CheckedCheck {
                        inner_ty,
                        pred_id,
                        pred_name,
                        expr: Box::new(targ),
                    },
                    ty: Some(ValType::Option(Box::new(checked_ty))),
                    diverges: false,
                    span,
                })
            } else {
                Some(TypedExpr {
                    kind: TypedExprKind::CheckedFromProved {
                        inner_ty,
                        pred_id,
                        pred_name,
                        expr: Box::new(targ),
                    },
                    ty: Some(checked_ty),
                    diverges: false,
                    span,
                })
            };
        }

        if !type_args.is_empty() {
            let q_disp = qualifier.unwrap_or(name);
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!("'{q_disp}::{name}' does not accept turbofish type arguments"),
                Some(span),
            ));
            return None;
        }

        // 1. Built-in `Some(v)` / `Option::Some(v)`
        if (qualifier == Some("Option") || qualifier.is_none()) && name == "Some" {
            if !reject_inout_args(&mut self.diags, "constructor") {
                return None;
            }
            if args.len() != 1 {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("`Some` expects 1 argument, got {}", args.len()),
                    Some(span),
                ));
                return None;
            }
            let hint = match expected {
                Some(ValType::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            let tv = self.check_expr(&args[0].expr, scope, ctx, hint)?;
            let elem_ty = tv.ty.clone()?;
            return Some(TypedExpr {
                kind: TypedExprKind::OptionSome {
                    elem_ty: elem_ty.clone(),
                    value: Box::new(tv),
                },
                ty: Some(ValType::Option(Box::new(elem_ty))),
                diverges: false,
                span,
            });
        }

        // 2. Qualified or unqualified Enum payload constructor
        if qualifier.is_some()
            || (!self.fn_sigs.contains_key(name)
                && !self.contract_sigs.contains_key(name)
                && self.variant_index.contains_key(name))
        {
            if !reject_inout_args(&mut self.diags, "variant constructor") {
                return None;
            }
            let (eid, vidx, pty) =
                self.resolve_enum_variant(qualifier, name, expected, name_span)?;
            let Some(pty) = pty else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("unit variant '{name}' does not take arguments"),
                    Some(span),
                ));
                return None;
            };
            let payload_expr = if args.len() == 1 {
                self.check_expr_expect(&args[0].expr, scope, ctx, &pty)?
            } else if let ValType::Tuple(ts) = &pty
                && ts.len() == args.len()
            {
                let mut titems = Vec::with_capacity(args.len());
                for (a, et) in args.iter().zip(ts) {
                    titems.push(self.check_expr_expect(&a.expr, scope, ctx, et)?);
                }
                TypedExpr {
                    kind: TypedExprKind::TupleLit(titems),
                    ty: Some(pty.clone()),
                    diverges: false,
                    span,
                }
            } else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("variant '{name}' payload count mismatch"),
                    Some(span),
                ));
                return None;
            };
            let ename = self.enum_decls[&eid].name.clone();
            return Some(TypedExpr {
                kind: TypedExprKind::EnumLit {
                    id: eid,
                    variant_idx: vidx,
                    payload: Some(Box::new(payload_expr)),
                },
                ty: Some(ValType::Enum(eid, ename)),
                diverges: false,
                span,
            });
        }

        // 3. Target contract call inside `law ... for C`
        let event_id = self.alloc_call_event();
        if let Some(law_cid) = ctx.law_target
            && let Some(csig) = self.contract_sigs_by_id.get(&law_cid).cloned()
            && csig.name == name
        {
            if !reject_inout_args(&mut self.diags, "contract call") {
                return None;
            }
            if args.len() != csig.param_tys.len() {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!(
                        "contract '{}' expects {} arguments, got {}",
                        name,
                        csig.param_tys.len(),
                        args.len()
                    ),
                    Some(span),
                ));
                return None;
            }
            let mut targs = Vec::with_capacity(args.len());
            for (a, pty) in args.iter().zip(&csig.param_tys) {
                let te = self.check_expr_expect(&a.expr, scope, ctx, pty)?;
                targs.push(TypedCallArg {
                    is_inout: false,
                    expr: te,
                    span: a.span,
                });
            }
            return Some(TypedExpr {
                kind: TypedExprKind::Call {
                    event_id,
                    target: CallTarget::Contract(csig.id),
                    callee_name: name.to_string(),
                    args: targs,
                },
                ty: Some(csig.ret_ty),
                diverges: false,
                span,
            });
        }

        // 4. Function call (with `inout` mode & exclusivity/no-aliasing checks)
        if let Some(fsig) = self.fn_sigs.get(name).cloned() {
            if args.len() != fsig.param_tys.len() {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!(
                        "function '{}' expects {} arguments, got {}",
                        name,
                        fsig.param_tys.len(),
                        args.len()
                    ),
                    Some(span),
                ));
                return None;
            }

            let mut targs = Vec::with_capacity(args.len());
            let mut inout_ids = BTreeSet::new();
            let mut had_error = false;

            for (idx, ((a, &mode), pty)) in args
                .iter()
                .zip(&fsig.param_modes)
                .zip(&fsig.param_tys)
                .enumerate()
            {
                match (mode, a.is_inout) {
                    (ParamMode::InOut, false) => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0214InvalidInOut,
                            format!(
                                "argument #{} to '{}' must be passed with `inout`",
                                idx, name
                            ),
                            Some(a.span),
                        ));
                        had_error = true;
                    }
                    (ParamMode::In, true) => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0214InvalidInOut,
                            format!(
                                "argument #{} to '{}' is read-only and does not accept `inout`",
                                idx, name
                            ),
                            Some(a.span),
                        ));
                        had_error = true;
                    }
                    (ParamMode::InOut, true) => {
                        let ExprAst::Var {
                            name: vname,
                            span: vspan,
                        } = &a.expr
                        else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0214InvalidInOut,
                                "`inout` argument must be a mutable local variable identifier",
                                Some(a.expr.span()),
                            ));
                            had_error = true;
                            continue;
                        };
                        let Some(binding) = scope.get(vname).cloned() else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                format!("unknown variable '{vname}' in `inout` argument"),
                                Some(*vspan),
                            ));
                            had_error = true;
                            continue;
                        };
                        if !binding.mutable {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0214InvalidInOut,
                                format!(
                                    "cannot pass immutable variable '{vname}' as `inout` to '{name}'"
                                ),
                                Some(*vspan),
                            ));
                            had_error = true;
                            continue;
                        }
                        if binding.closure_depth < ctx.closure_depth {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0214InvalidInOut,
                                format!(
                                    "closure or quantifier cannot pass outer variable '{vname}' as `inout`"
                                ),
                                Some(*vspan),
                            ));
                            had_error = true;
                            continue;
                        }
                        if binding.ty != *pty {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0203TypeMismatch,
                                format!(
                                    "type mismatch for `inout` argument '{vname}': expected {pty}, got {}",
                                    binding.ty
                                ),
                                Some(a.span),
                            ));
                            had_error = true;
                            continue;
                        }
                        if !inout_ids.insert(binding.id) {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0213InOutAliasing,
                                format!(
                                    "aliasing violation: variable '{vname}' is passed more than once as `inout` in call to '{name}'"
                                ),
                                Some(a.span),
                            ));
                            had_error = true;
                            continue;
                        }
                        targs.push(TypedCallArg {
                            is_inout: true,
                            expr: TypedExpr {
                                kind: TypedExprKind::Local {
                                    id: binding.id,
                                    name: vname.clone(),
                                },
                                ty: Some(binding.ty),
                                diverges: false,
                                span: *vspan,
                            },
                            span: a.span,
                        });
                    }
                    (ParamMode::In, false) => {
                        if let Some(te) = self.check_expr_expect(&a.expr, scope, ctx, pty) {
                            targs.push(TypedCallArg {
                                is_inout: false,
                                expr: te,
                                span: a.span,
                            });
                        } else {
                            had_error = true;
                        }
                    }
                }
            }

            if !inout_ids.is_empty() {
                for ta in &targs {
                    if !ta.is_inout
                        && let Some((_, ref_name, use_span)) =
                            find_any_local_in_expr(&ta.expr, &inout_ids)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0213InOutAliasing,
                            format!(
                                "aliasing violation: variable '{ref_name}' is passed as `inout` and also referenced in another argument of call to '{name}'"
                            ),
                            Some(use_span),
                        ));
                        had_error = true;
                    }
                }
            }

            if had_error {
                return None;
            }

            Some(TypedExpr {
                kind: TypedExprKind::Call {
                    event_id,
                    target: CallTarget::Function(fsig.id),
                    callee_name: name.to_string(),
                    args: targs,
                },
                ty: Some(fsig.ret_ty),
                diverges: false,
                span,
            })
        } else if self.contract_sigs.contains_key(name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0205AbstractContractCall,
                format!(
                    "abstract contract '{name}' has no executable body and can only be called inside `law ... for {name}`"
                ),
                Some(name_span),
            ));
            None
        } else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown function or variant '{name}'"),
                Some(name_span),
            ));
            None
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_brace_init(
        &mut self,
        type_name: &str,
        type_span: Span,
        entries: &[(ExprAst, ExprAst)],
        span: Span,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: Option<&ValType>,
    ) -> Option<TypedExpr> {
        if type_name == "Checked"
            || matches!(
                self.resolved_aliases.get(type_name),
                Some(ValType::Checked { .. })
            )
        {
            self.diags.push(Diagnostic::new(
                DiagCode::E0217InvalidCheckedType,
                format!(
                    "cannot construct `{type_name}` with brace literal; use `{type_name}::check(...)` or `{type_name}::from_proved(...)`"
                ),
                Some(span),
            ));
            return None;
        }

        // Case 1: `StructName { field: val, ... }` (or alias to a struct)
        let struct_id_opt = self.struct_ids.get(type_name).copied().or_else(|| {
            if let Some(ValType::Struct(sid, _)) = self.resolved_aliases.get(type_name) {
                Some(*sid)
            } else {
                None
            }
        });
        if let Some(sid) = struct_id_opt {
            let sdecl = self.struct_decls[&sid].clone();
            let mut provided: BTreeMap<String, TypedExpr> = BTreeMap::new();
            for (kexpr, vexpr) in entries {
                let ExprAst::Var {
                    name: fname,
                    span: fspan,
                } = kexpr
                else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        format!("expected field identifier in struct '{type_name}' initializer"),
                        Some(kexpr.span()),
                    ));
                    return None;
                };
                let Some((_, fty)) = sdecl.fields.iter().find(|(n, _)| n == fname) else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("struct '{type_name}' has no field '{fname}'"),
                        Some(*fspan),
                    ));
                    return None;
                };
                if provided.contains_key(fname) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0201DuplicateSymbol,
                        format!("duplicate field '{fname}' in struct '{type_name}' initializer"),
                        Some(*fspan),
                    ));
                    return None;
                }
                let tv = self.check_expr_expect(vexpr, scope, ctx, fty)?;
                provided.insert(fname.clone(), tv);
            }
            if provided.len() != sdecl.fields.len() {
                let missing: Vec<&str> = sdecl
                    .fields
                    .iter()
                    .filter(|(n, _)| !provided.contains_key(n))
                    .map(|(n, _)| n.as_str())
                    .collect();
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!(
                        "missing field(s) [{}] in struct '{type_name}' initializer",
                        missing.join(", ")
                    ),
                    Some(span),
                ));
                return None;
            }
            let ordered_fields: Vec<TypedExpr> = sdecl
                .fields
                .iter()
                .map(|(n, _)| provided.remove(n).unwrap())
                .collect();
            return Some(TypedExpr {
                kind: TypedExprKind::StructLit {
                    id: sid,
                    fields: ordered_fields,
                },
                ty: Some(ValType::Struct(sid, sdecl.name)),
                diverges: false,
                span,
            });
        }

        // Case 2: `Map { k: v, ... }` or `MapAlias { k: v, ... }`
        let map_kv: Option<(ValType, ValType)> = if type_name == "Map" {
            if let Some(ValType::Map(k, v)) = expected {
                Some(((**k).clone(), (**v).clone()))
            } else if let Some((k0, v0)) = entries.first() {
                let tk0 = self.check_expr(k0, scope, ctx, None)?;
                let tv0 = self.check_expr(v0, scope, ctx, None)?;
                Some((tk0.ty?, tv0.ty?))
            } else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    "cannot infer key/value types of empty `Map {}`; use a typed alias or annotation",
                    Some(span),
                ));
                return None;
            }
        } else if let Some(ValType::Map(k, v)) = self.resolved_aliases.get(type_name).cloned() {
            Some((*k, *v))
        } else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown struct or Map type alias '{type_name}'"),
                Some(type_span),
            ));
            return None;
        };

        let (kty, vty) = map_kv?;
        if !matches!(kty, ValType::U64 | ValType::Int | ValType::Bool) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0203TypeMismatch,
                format!("invalid Map key type '{kty}'"),
                Some(span),
            ));
            return None;
        }
        let mut tentries = Vec::with_capacity(entries.len());
        for (ke, ve) in entries {
            let tk = self.check_expr_expect(ke, scope, ctx, &kty)?;
            let tv = self.check_expr_expect(ve, scope, ctx, &vty)?;
            tentries.push((tk, tv));
        }
        Some(TypedExpr {
            kind: TypedExprKind::MapLit {
                key_ty: kty.clone(),
                val_ty: vty.clone(),
                entries: tentries,
            },
            ty: Some(ValType::Map(Box::new(kty), Box::new(vty))),
            diverges: false,
            span,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn check_method_call(
        &mut self,
        receiver: &ExprAst,
        method: &str,
        method_span: Span,
        args: &[ExprAst],
        span: Span,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
    ) -> Option<TypedExpr> {
        let trecv = self.check_expr(receiver, scope, ctx, None)?;
        let Some(rty) = trecv.ty.clone() else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0203TypeMismatch,
                "method receiver has no value",
                Some(receiver.span()),
            ));
            return None;
        };

        match &rty {
            ValType::List(elem_ty) => {
                let elem_ty = (**elem_ty).clone();
                match method {
                    "len" => {
                        self.expect_method_arity("List::len", args, 0, span)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListLen(Box::new(
                                trecv,
                            ))),
                            ty: Some(ValType::Int),
                            diverges: false,
                            span,
                        })
                    }
                    "is_empty" => {
                        self.expect_method_arity("List::is_empty", args, 0, span)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListIsEmpty(
                                Box::new(trecv),
                            )),
                            ty: Some(ValType::Bool),
                            diverges: false,
                            span,
                        })
                    }
                    "get" => {
                        self.expect_method_arity("List::get", args, 1, span)?;
                        let tidx = self.check_expr_expect(&args[0], scope, ctx, &ValType::Int)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListGet {
                                list: Box::new(trecv),
                                index: Box::new(tidx),
                            }),
                            ty: Some(ValType::Option(Box::new(elem_ty))),
                            diverges: false,
                            span,
                        })
                    }
                    "contains" => {
                        self.expect_method_arity("List::contains", args, 1, span)?;
                        let telem = self.check_expr_expect(&args[0], scope, ctx, &elem_ty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListContains {
                                list: Box::new(trecv),
                                elem: Box::new(telem),
                            }),
                            ty: Some(ValType::Bool),
                            diverges: false,
                            span,
                        })
                    }
                    "push" => {
                        self.expect_method_arity("List::push", args, 1, span)?;
                        let telem = self.check_expr_expect(&args[0], scope, ctx, &elem_ty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListPush {
                                list: Box::new(trecv),
                                elem: Box::new(telem),
                            }),
                            ty: Some(ValType::List(Box::new(elem_ty))),
                            diverges: false,
                            span,
                        })
                    }
                    "sum" => {
                        self.expect_method_arity("List::sum", args, 0, span)?;
                        if elem_ty != ValType::Int {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0203TypeMismatch,
                                format!("`List::sum` requires `List<Int>`, got `List<{elem_ty}>`"),
                                Some(method_span),
                            ));
                            return None;
                        }
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListSumInt(
                                Box::new(trecv),
                            )),
                            ty: Some(ValType::Int),
                            diverges: false,
                            span,
                        })
                    }
                    "map" => {
                        self.expect_method_arity("List::map", args, 1, span)?;
                        let (params, tbody) = self.check_inline_closure(
                            &args[0],
                            &[elem_ty],
                            None,
                            scope,
                            ctx,
                            "List::map",
                        )?;
                        let out_elem = tbody.ty.clone()?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListMap {
                                list: Box::new(trecv),
                                param: params.into_iter().next().unwrap(),
                                body: Box::new(tbody),
                            }),
                            ty: Some(ValType::List(Box::new(out_elem))),
                            diverges: false,
                            span,
                        })
                    }
                    "filter" => {
                        self.expect_method_arity("List::filter", args, 1, span)?;
                        let (params, tbody) = self.check_inline_closure(
                            &args[0],
                            std::slice::from_ref(&elem_ty),
                            Some(&ValType::Bool),
                            scope,
                            ctx,
                            "List::filter",
                        )?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListFilter {
                                list: Box::new(trecv),
                                param: params.into_iter().next().unwrap(),
                                body: Box::new(tbody),
                            }),
                            ty: Some(ValType::List(Box::new(elem_ty))),
                            diverges: false,
                            span,
                        })
                    }
                    "fold" => {
                        self.expect_method_arity("List::fold", args, 2, span)?;
                        let tinit = self.check_expr(&args[0], scope, ctx, None)?;
                        let acc_ty = tinit.ty.clone()?;
                        let (params, tbody) = self.check_inline_closure(
                            &args[1],
                            &[acc_ty.clone(), elem_ty],
                            Some(&acc_ty),
                            scope,
                            ctx,
                            "List::fold",
                        )?;
                        let mut piter = params.into_iter();
                        let acc_param = piter.next().unwrap();
                        let elem_param = piter.next().unwrap();
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::ListFold {
                                list: Box::new(trecv),
                                init: Box::new(tinit),
                                acc_param,
                                elem_param,
                                body: Box::new(tbody),
                            }),
                            ty: Some(acc_ty),
                            diverges: false,
                            span,
                        })
                    }
                    other => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0202UnknownSymbol,
                            format!("unknown method '{other}' on `List<{elem_ty}>`"),
                            Some(method_span),
                        ));
                        None
                    }
                }
            }
            ValType::Map(kty, vty) => {
                let kty = (**kty).clone();
                let vty = (**vty).clone();
                match method {
                    "len" => {
                        self.expect_method_arity("Map::len", args, 0, span)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapLen(Box::new(
                                trecv,
                            ))),
                            ty: Some(ValType::Int),
                            diverges: false,
                            span,
                        })
                    }
                    "contains" => {
                        self.expect_method_arity("Map::contains", args, 1, span)?;
                        let tk = self.check_expr_expect(&args[0], scope, ctx, &kty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapContains {
                                map: Box::new(trecv),
                                key: Box::new(tk),
                            }),
                            ty: Some(ValType::Bool),
                            diverges: false,
                            span,
                        })
                    }
                    "get" => {
                        self.expect_method_arity("Map::get", args, 1, span)?;
                        let tk = self.check_expr_expect(&args[0], scope, ctx, &kty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapGet {
                                map: Box::new(trecv),
                                key: Box::new(tk),
                            }),
                            ty: Some(ValType::Option(Box::new(vty))),
                            diverges: false,
                            span,
                        })
                    }
                    "insert" => {
                        self.expect_method_arity("Map::insert", args, 2, span)?;
                        let tk = self.check_expr_expect(&args[0], scope, ctx, &kty)?;
                        let tv = self.check_expr_expect(&args[1], scope, ctx, &vty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapInsert {
                                map: Box::new(trecv),
                                key: Box::new(tk),
                                val: Box::new(tv),
                            }),
                            ty: Some(ValType::Map(Box::new(kty), Box::new(vty))),
                            diverges: false,
                            span,
                        })
                    }
                    "remove" => {
                        self.expect_method_arity("Map::remove", args, 1, span)?;
                        let tk = self.check_expr_expect(&args[0], scope, ctx, &kty)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapRemove {
                                map: Box::new(trecv),
                                key: Box::new(tk),
                            }),
                            ty: Some(ValType::Map(Box::new(kty), Box::new(vty))),
                            diverges: false,
                            span,
                        })
                    }
                    "set" => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0211ImmutableAssignment,
                            "`Map::set` is an in-place statement on a mutable variable (`let mut` or `inout`); use `Map::insert` for a pure expression",
                            Some(method_span),
                        ));
                        None
                    }
                    "keys" => {
                        self.expect_method_arity("Map::keys", args, 0, span)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapKeys(Box::new(
                                trecv,
                            ))),
                            ty: Some(ValType::List(Box::new(kty))),
                            diverges: false,
                            span,
                        })
                    }
                    "values" => {
                        self.expect_method_arity("Map::values", args, 0, span)?;
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapValues(
                                Box::new(trecv),
                            )),
                            ty: Some(ValType::List(Box::new(vty))),
                            diverges: false,
                            span,
                        })
                    }
                    "map_values" => {
                        self.expect_method_arity("Map::map_values", args, 1, span)?;
                        let (params, tbody) = self.check_inline_closure(
                            &args[0],
                            &[kty.clone(), vty],
                            None,
                            scope,
                            ctx,
                            "Map::map_values",
                        )?;
                        let out_vty = tbody.ty.clone()?;
                        let mut piter = params.into_iter();
                        let key_param = piter.next().unwrap();
                        let val_param = piter.next().unwrap();
                        Some(TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapMapValues {
                                map: Box::new(trecv),
                                key_param,
                                val_param,
                                body: Box::new(tbody),
                            }),
                            ty: Some(ValType::Map(Box::new(kty), Box::new(out_vty))),
                            diverges: false,
                            span,
                        })
                    }
                    other => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0202UnknownSymbol,
                            format!("unknown method '{other}' on `Map<{kty}, {vty}>`"),
                            Some(method_span),
                        ));
                        None
                    }
                }
            }
            ValType::Checked {
                inner,
                pred_id,
                pred_name,
            } => {
                if method == "value" && args.is_empty() {
                    let inner_ty = (**inner).clone();
                    Some(TypedExpr {
                        kind: TypedExprKind::CheckedValue {
                            inner_ty: inner_ty.clone(),
                            pred_id: *pred_id,
                            pred_name: pred_name.clone(),
                            expr: Box::new(trecv),
                        },
                        ty: Some(inner_ty),
                        diverges: false,
                        span,
                    })
                } else if method == "value" {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!("`Checked::value()` takes 0 arguments, got {}", args.len()),
                        Some(method_span),
                    ));
                    None
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "cannot call method '.{method}' directly on `{rty}`; call '.value()' first"
                        ),
                        Some(method_span),
                    ));
                    None
                }
            }
            other => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("type '{other}' has no method '{method}'"),
                    Some(method_span),
                ));
                None
            }
        }
    }

    fn expect_method_arity(
        &mut self,
        label: &str,
        args: &[ExprAst],
        expected: usize,
        span: Span,
    ) -> Option<()> {
        if args.len() != expected {
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!(
                    "`{label}` expects {expected} argument(s), got {}",
                    args.len()
                ),
                Some(span),
            ));
            None
        } else {
            Some(())
        }
    }

    fn check_inline_closure(
        &mut self,
        arg: &ExprAst,
        param_tys: &[ValType],
        expected_ret: Option<&ValType>,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        label: &str,
    ) -> Option<(Vec<TypedParam>, TypedExpr)> {
        let ExprAst::Closure { params, body, span } = arg else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("`{label}` expects an inline closure `|...| ...`"),
                Some(arg.span()),
            ));
            return None;
        };

        if params.len() != param_tys.len() {
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!(
                    "closure in `{label}` expects {} parameter(s), got {}",
                    param_tys.len(),
                    params.len()
                ),
                Some(*span),
            ));
            return None;
        }

        let inner_depth = ctx.closure_depth + 1;
        let mut cscope = scope.clone();
        let mut seen = BTreeSet::new();
        let mut tparams = Vec::with_capacity(params.len());
        for (p, pty) in params.iter().zip(param_tys) {
            if p.name != "_" && !seen.insert(p.name.clone()) {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0201DuplicateSymbol,
                    format!("duplicate closure parameter '{}'", p.name),
                    Some(p.span),
                ));
                return None;
            }
            let id = self.alloc_local();
            if p.name != "_" {
                cscope.insert(
                    p.name.clone(),
                    LocalBinding {
                        id,
                        ty: pty.clone(),
                        mutable: false,
                        closure_depth: inner_depth,
                    },
                );
            }
            tparams.push(TypedParam {
                id,
                mode: ParamMode::In,
                name: p.name.clone(),
                ty: pty.clone(),
                span: p.span,
            });
        }

        let inner_ctx = CheckCtx {
            ret_ty: None,
            law_target: ctx.law_target,
            closure_depth: inner_depth,
            old_ctx: ctx.old_ctx,
        };
        let tbody = if let Some(exp) = expected_ret {
            self.check_expr_expect(body, &cscope, inner_ctx, exp)?
        } else {
            let te = self.check_expr(body, &cscope, inner_ctx, None)?;
            if te.ty.is_none() {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    "closure body produces no value",
                    Some(body.span()),
                ));
                return None;
            }
            te
        };

        Some((tparams, tbody))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InOutUsage {
    Absent,
    InjectiveCarried,
    Lossy(Span),
}

impl InOutUsage {
    fn combine(self, other: Self) -> Self {
        match (self, other) {
            (InOutUsage::Lossy(s), _) | (_, InOutUsage::Lossy(s)) => InOutUsage::Lossy(s),
            (InOutUsage::InjectiveCarried, _) | (_, InOutUsage::InjectiveCarried) => {
                InOutUsage::InjectiveCarried
            }
            (InOutUsage::Absent, InOutUsage::Absent) => InOutUsage::Absent,
        }
    }
}

fn analyze_via_body_inout_usage(expr: &TypedExpr, target: LocalId) -> InOutUsage {
    match &expr.kind {
        TypedExprKind::Local { id, .. } => {
            if *id == target {
                InOutUsage::InjectiveCarried
            } else {
                InOutUsage::Absent
            }
        }
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => InOutUsage::Absent,
        TypedExprKind::EnumLit { payload, .. } => match payload {
            Some(p) => analyze_via_body_inout_usage(p, target),
            None => InOutUsage::Absent,
        },
        TypedExprKind::OptionSome { value, .. } => analyze_via_body_inout_usage(value, target),
        TypedExprKind::TupleLit(items) | TypedExprKind::StructLit { fields: items, .. } => {
            items.iter().fold(InOutUsage::Absent, |acc, item| {
                acc.combine(analyze_via_body_inout_usage(item, target))
            })
        }
        TypedExprKind::Block { stmts, tail } if stmts.is_empty() => match tail {
            Some(t) => analyze_via_body_inout_usage(t, target),
            None => InOutUsage::Absent,
        },
        _ => {
            let mut set = BTreeSet::new();
            set.insert(target);
            match find_any_local_in_expr(expr, &set) {
                Some((_, _, use_span)) => InOutUsage::Lossy(use_span),
                None => InOutUsage::Absent,
            }
        }
    }
}

fn find_any_local_in_expr(
    expr: &TypedExpr,
    targets: &BTreeSet<LocalId>,
) -> Option<(LocalId, String, Span)> {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => None,
        TypedExprKind::Local { id, name } => {
            if targets.contains(id) {
                Some((*id, name.clone(), expr.span))
            } else {
                None
            }
        }
        TypedExprKind::TupleLit(items)
        | TypedExprKind::ListLit { items, .. }
        | TypedExprKind::StructLit { fields: items, .. } => items
            .iter()
            .find_map(|item| find_any_local_in_expr(item, targets)),
        TypedExprKind::MapLit { entries, .. } => entries.iter().find_map(|(k, v)| {
            find_any_local_in_expr(k, targets).or_else(|| find_any_local_in_expr(v, targets))
        }),
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. } => find_any_local_in_expr(inner, targets),
        TypedExprKind::EnumLit { payload, .. } => payload
            .as_ref()
            .and_then(|p| find_any_local_in_expr(p, targets)),
        TypedExprKind::Binary { lhs, rhs, .. } => {
            find_any_local_in_expr(lhs, targets).or_else(|| find_any_local_in_expr(rhs, targets))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => find_any_local_in_expr(cond, targets)
            .or_else(|| find_any_local_in_expr(then_branch, targets))
            .or_else(|| {
                else_branch
                    .as_ref()
                    .and_then(|eb| find_any_local_in_expr(eb, targets))
            }),
        TypedExprKind::Match { scrutinee, arms } => find_any_local_in_expr(scrutinee, targets)
            .or_else(|| {
                arms.iter().find_map(|a| {
                    a.guard
                        .as_ref()
                        .and_then(|g| find_any_local_in_expr(g, targets))
                        .or_else(|| find_any_local_in_expr(&a.body, targets))
                })
            }),
        TypedExprKind::Call { args, .. } => args
            .iter()
            .find_map(|a| find_any_local_in_expr(&a.expr, targets)),
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => find_any_local_in_expr(a, targets),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                find_any_local_in_expr(a, targets).or_else(|| find_any_local_in_expr(b, targets))
            }
            TypedContainerOp::MapInsert { map, key, val } => find_any_local_in_expr(map, targets)
                .or_else(|| find_any_local_in_expr(key, targets))
                .or_else(|| find_any_local_in_expr(val, targets)),
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                find_any_local_in_expr(list, targets)
                    .or_else(|| find_any_local_in_expr(body, targets))
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => find_any_local_in_expr(list, targets)
                .or_else(|| find_any_local_in_expr(init, targets))
                .or_else(|| find_any_local_in_expr(body, targets)),
            TypedContainerOp::MapMapValues { map, body, .. } => {
                find_any_local_in_expr(map, targets)
                    .or_else(|| find_any_local_in_expr(body, targets))
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            find_any_local_in_expr(coll, targets).or_else(|| find_any_local_in_expr(body, targets))
        }
        TypedExprKind::Block { stmts, tail } => {
            find_any_local_in_stmts(stmts, targets).or_else(|| {
                tail.as_ref()
                    .and_then(|t| find_any_local_in_expr(t, targets))
            })
        }
    }
}

fn find_inout_call_in_expr(expr: &TypedExpr) -> Option<Span> {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => None,
        TypedExprKind::TupleLit(items)
        | TypedExprKind::ListLit { items, .. }
        | TypedExprKind::StructLit { fields: items, .. } => {
            items.iter().find_map(find_inout_call_in_expr)
        }
        TypedExprKind::MapLit { entries, .. } => entries
            .iter()
            .find_map(|(k, v)| find_inout_call_in_expr(k).or_else(|| find_inout_call_in_expr(v))),
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner }
        | TypedExprKind::CheckedCheck { expr: inner, .. }
        | TypedExprKind::CheckedFromProved { expr: inner, .. }
        | TypedExprKind::CheckedValue { expr: inner, .. } => find_inout_call_in_expr(inner),
        TypedExprKind::EnumLit { payload, .. } => {
            payload.as_deref().and_then(find_inout_call_in_expr)
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            find_inout_call_in_expr(lhs).or_else(|| find_inout_call_in_expr(rhs))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => find_inout_call_in_expr(cond)
            .or_else(|| find_inout_call_in_expr(then_branch))
            .or_else(|| else_branch.as_deref().and_then(find_inout_call_in_expr)),
        TypedExprKind::Match { scrutinee, arms } => {
            find_inout_call_in_expr(scrutinee).or_else(|| {
                arms.iter().find_map(|a| {
                    a.guard
                        .as_ref()
                        .and_then(find_inout_call_in_expr)
                        .or_else(|| find_inout_call_in_expr(&a.body))
                })
            })
        }
        TypedExprKind::Call { args, .. } => args.iter().find_map(|a| {
            if a.is_inout {
                Some(a.span)
            } else {
                find_inout_call_in_expr(&a.expr)
            }
        }),
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => find_inout_call_in_expr(a),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                find_inout_call_in_expr(a).or_else(|| find_inout_call_in_expr(b))
            }
            TypedContainerOp::MapInsert { map, key, val } => find_inout_call_in_expr(map)
                .or_else(|| find_inout_call_in_expr(key))
                .or_else(|| find_inout_call_in_expr(val)),
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                find_inout_call_in_expr(list).or_else(|| find_inout_call_in_expr(body))
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => find_inout_call_in_expr(list)
                .or_else(|| find_inout_call_in_expr(init))
                .or_else(|| find_inout_call_in_expr(body)),
            TypedContainerOp::MapMapValues { map, body, .. } => {
                find_inout_call_in_expr(map).or_else(|| find_inout_call_in_expr(body))
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            find_inout_call_in_expr(coll).or_else(|| find_inout_call_in_expr(body))
        }
        TypedExprKind::Block { stmts, tail } => find_inout_call_in_stmts(stmts)
            .or_else(|| tail.as_deref().and_then(find_inout_call_in_expr)),
    }
}

fn find_inout_call_in_stmts(stmts: &[TypedStmt]) -> Option<Span> {
    stmts.iter().find_map(|s| match s {
        TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
            find_inout_call_in_expr(value)
        }
        TypedStmt::For { iter, body, .. } => {
            find_inout_call_in_expr(iter).or_else(|| find_inout_call_in_stmts(body))
        }
        TypedStmt::Expr { expr, .. } => find_inout_call_in_expr(expr),
    })
}

fn find_any_local_in_stmts(
    stmts: &[TypedStmt],
    targets: &BTreeSet<LocalId>,
) -> Option<(LocalId, String, Span)> {
    stmts.iter().find_map(|s| match s {
        TypedStmt::Let { value, .. } => find_any_local_in_expr(value, targets),
        TypedStmt::Assign {
            id,
            name,
            value,
            span,
        } => {
            if targets.contains(id) {
                Some((*id, name.clone(), *span))
            } else {
                find_any_local_in_expr(value, targets)
            }
        }
        TypedStmt::For { iter, body, .. } => {
            find_any_local_in_expr(iter, targets).or_else(|| find_any_local_in_stmts(body, targets))
        }
        TypedStmt::Expr { expr, .. } => find_any_local_in_expr(expr, targets),
    })
}

fn has_cycle_from(start: FnId, edges: &BTreeMap<FnId, Vec<FnId>>) -> bool {
    let Some(initial) = edges.get(&start) else {
        return false;
    };
    let mut work: Vec<FnId> = initial.clone();
    let mut seen = BTreeSet::new();
    while let Some(next) = work.pop() {
        if next == start {
            return true;
        }
        if seen.insert(next)
            && let Some(next_edges) = edges.get(&next)
        {
            work.extend(next_edges);
        }
    }
    false
}

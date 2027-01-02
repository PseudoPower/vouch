use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use serde::{Deserialize, Serialize};

use crate::ast::*;
use crate::modules::{ModId, ModuleNode, ModuleTree, build_module_tree, canon_symbol_name};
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
    I64Lit(i64, Span),
    U64Lit(u64, Span),
    U32Lit(u32, Span),
    U8Lit(u8, Span),
    BytesLit(Vec<u8>, Span),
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
    BytesLen(Box<TypedExpr>),
    BytesIsEmpty(Box<TypedExpr>),
    BytesGet {
        bytes: Box<TypedExpr>,
        index: Box<TypedExpr>,
    },
    BytesSlice {
        bytes: Box<TypedExpr>,
        start: Box<TypedExpr>,
        end: Box<TypedExpr>,
    },
    BytesToList(Box<TypedExpr>),
    BytesFromList(Box<TypedExpr>),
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
    I64Lit(i64),
    U64Lit(u64),
    U32Lit(u32),
    U8Lit(u8),
    BytesLit(Vec<u8>),
    BoolLit(bool),
    IntCast {
        expr: Box<TypedExpr>,
        from_ty: ValType,
        to_ty: ValType,
        checked: bool,
    },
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedUseEdge {
    pub from_span: Span,
    pub from_mod: String,
    pub target_kind: String,
    pub target_name: String,
    pub target_span: Span,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypedProgram {
    pub structs: Vec<TypedStructDecl>,
    pub enums: Vec<TypedEnumDecl>,
    pub contracts: Vec<TypedContract>,
    pub functions: Vec<TypedFunction>,
    pub laws: Vec<TypedLaw>,
    pub decisions: Vec<TypedDecision>,
    #[serde(default)]
    pub use_edges: Vec<TypedUseEdge>,
}

#[derive(Debug, Clone)]
struct PreContractInfo {
    mod_id: ModId,
    canon_name: String,
    has_requires: bool,
}

#[derive(Debug, Clone)]
struct PreFnInfo {
    id: FnId,
    mod_id: ModId,
    canon_name: String,
    flavor: FnFlavor,
    params: Vec<ParamAst>,
    ret_ty: TypeAst,
    has_requires: bool,
    implements_contract: Option<(Vec<String>, String)>,
    has_verify_attr: bool,
}

#[derive(Debug, Clone)]
struct ContractSig {
    id: ContractId,
    name: String,
    raw_name: String,
    version: Option<String>,
    param_tys: Vec<ValType>,
    ret_ty: ValType,
    spec_body_fn: Option<FnId>,
}

#[derive(Debug, Clone)]
struct FnSig {
    id: FnId,
    canon_name: String,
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
    cur_mod: ModId,
    ret_ty: Option<&'a ValType>,
    law_target: Option<ContractId>,
    closure_depth: u32,
    in_guard: bool,
    old_ctx: OldContext<'a>,
}

#[derive(Debug, Clone, Copy)]
enum TypeSym {
    Struct(StructId),
    Enum(EnumId),
    TypeAlias(usize),
}

#[derive(Debug, Clone, Copy)]
enum ValSym {
    Contract(ContractId),
    Spec {
        contract_id: ContractId,
        fn_id: FnId,
    },
    Fn(FnId),
}

#[derive(Debug, Clone)]
struct ScopedEntry<T> {
    target: T,
    decl_mod: ModId,
    underlying_vis: Visibility,
    binding_vis: Visibility,
    decl_span: Span,
    is_import: bool,
}

#[derive(Debug, Clone)]
struct PendingUse {
    vis: Visibility,
    prefix: Vec<(String, Span)>,
    name: String,
    name_span: Span,
    alias: Option<(String, Span)>,
    span: Span,
}

#[derive(Default)]
struct ModuleScopeData {
    mods: BTreeMap<String, ScopedEntry<ModId>>,
    types: BTreeMap<String, ScopedEntry<TypeSym>>,
    vals: BTreeMap<String, ScopedEntry<ValSym>>,
    other_names: BTreeMap<String, Span>,
    uses: Vec<PendingUse>,
}

pub fn resolve_and_typecheck(files: &[FileAst]) -> Result<TypedProgram, Vec<Diagnostic>> {
    resolve_with_sources(files, None)
}

pub(crate) fn resolve_with_sources(
    files: &[FileAst],
    sources: Option<&SourceMap>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    let mut checker = Checker::default();
    let tree = build_module_tree(files, sources, &mut checker.diags);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.init_modules(&tree);
    checker.collect_types(&tree);
    checker.resolve_all_uses();
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.resolve_aliases_and_decls(&tree);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.collect_signatures(&tree);
    if !checker.diags.is_empty() {
        return Err(checker.diags);
    }
    checker.check_bodies(&tree);
    checker.check_checked_predicate_cycles();
    checker.check_verify_policies(&tree, sources);
    checker.check_module_cycles();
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

    modules: Vec<ModuleNode>,
    mod_bindings: Vec<ModuleScopeData>,
    mod_dep_edges: BTreeMap<ModId, Vec<(ModId, Span)>>,

    type_names: BTreeMap<String, Span>,
    raw_aliases: BTreeMap<String, TypeAst>,
    resolved_aliases: BTreeMap<String, ValType>,
    alias_ids: Vec<String>,
    alias_mods: BTreeMap<String, ModId>,

    struct_ids: BTreeMap<String, StructId>,
    struct_canon_names: BTreeMap<StructId, String>,
    struct_mods: BTreeMap<StructId, ModId>,
    struct_decls: BTreeMap<StructId, TypedStructDecl>,

    enum_ids: BTreeMap<String, EnumId>,
    enum_canon_names: BTreeMap<EnumId, String>,
    enum_mods: BTreeMap<EnumId, ModId>,
    enum_decls: BTreeMap<EnumId, TypedEnumDecl>,
    /// Unqualified variant name -> `[(EnumId, variant_idx, decl_mod)]`
    variant_index: BTreeMap<String, Vec<(EnumId, usize, ModId)>>,

    result_enums: BTreeMap<(ValType, ValType), EnumId>,
    result_enum_info: BTreeMap<EnumId, (ValType, ValType)>,

    pre_contracts_by_id: BTreeMap<ContractId, PreContractInfo>,
    pre_fns_by_id: BTreeMap<FnId, PreFnInfo>,
    other_top_kinds: BTreeMap<String, &'static str>,
    checked_pred_uses: Vec<(FnId, String, Span)>,
    reported_cyclic_spans: BTreeSet<Span>,
    reported_cyclic_preds: BTreeSet<FnId>,

    top_names: BTreeMap<String, Span>,
    contract_sigs_by_id: BTreeMap<ContractId, ContractSig>,
    fn_sigs_by_id: BTreeMap<FnId, FnSig>,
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
            "Int"
                | "Bool"
                | "bool"
                | "i64"
                | "u64"
                | "u32"
                | "u8"
                | "Bytes"
                | "List"
                | "Map"
                | "Option"
                | "Checked"
                | "Result"
        )
    }

    fn is_numeric_ty(ty: &ValType) -> bool {
        matches!(
            ty,
            ValType::Int | ValType::I64 | ValType::U64 | ValType::U32 | ValType::U8
        )
    }

    fn is_valid_map_key_ty(ty: &ValType) -> bool {
        matches!(
            ty,
            ValType::U64 | ValType::I64 | ValType::U32 | ValType::U8 | ValType::Int | ValType::Bool
        )
    }

    fn lookup_int_cast_spec(ns: &str, method: &str) -> Option<(ValType, ValType, bool)> {
        match (ns, method) {
            ("u8", "to_u32") => Some((ValType::U8, ValType::U32, false)),
            ("u8", "to_u64") => Some((ValType::U8, ValType::U64, false)),
            ("u8", "to_i64") => Some((ValType::U8, ValType::I64, false)),
            ("u8", "to_int") => Some((ValType::U8, ValType::Int, false)),
            ("u32", "to_u64") => Some((ValType::U32, ValType::U64, false)),
            ("u32", "to_i64") => Some((ValType::U32, ValType::I64, false)),
            ("u32", "to_int") => Some((ValType::U32, ValType::Int, false)),
            ("u64", "to_int") => Some((ValType::U64, ValType::Int, false)),
            ("i64", "to_int") => Some((ValType::I64, ValType::Int, false)),
            ("Int" | "int", "try_to_i64") => Some((ValType::Int, ValType::I64, true)),
            ("Int" | "int", "try_to_u64") => Some((ValType::Int, ValType::U64, true)),
            ("Int" | "int", "try_to_u32") => Some((ValType::Int, ValType::U32, true)),
            ("Int" | "int", "try_to_u8") => Some((ValType::Int, ValType::U8, true)),
            ("i64", "try_to_u64") => Some((ValType::I64, ValType::U64, true)),
            ("i64", "try_to_u32") => Some((ValType::I64, ValType::U32, true)),
            ("i64", "try_to_u8") => Some((ValType::I64, ValType::U8, true)),
            ("u64", "try_to_i64") => Some((ValType::U64, ValType::I64, true)),
            ("u64", "try_to_u32") => Some((ValType::U64, ValType::U32, true)),
            ("u64", "try_to_u8") => Some((ValType::U64, ValType::U8, true)),
            ("u32", "try_to_u8") => Some((ValType::U32, ValType::U8, true)),
            _ => None,
        }
    }

    fn is_reserved_decl_name(name: &str) -> bool {
        matches!(name, "self" | "super" | "crate")
    }

    fn mod_label(&self, mod_id: ModId) -> String {
        let path = &self.modules[mod_id.0 as usize].path;
        if path.is_empty() {
            "<root>".to_string()
        } else {
            path.join("::")
        }
    }

    fn is_descendant_or_same(&self, mut viewer: ModId, target: ModId) -> bool {
        loop {
            if viewer == target {
                return true;
            }
            let Some(p) = self.modules[viewer.0 as usize].parent else {
                return false;
            };
            viewer = p;
        }
    }

    fn can_access_in_holder(&self, viewer: ModId, holder: ModId, binding_vis: Visibility) -> bool {
        binding_vis == Visibility::Public || self.is_descendant_or_same(viewer, holder)
    }

    fn init_modules(&mut self, tree: &ModuleTree<'_>) {
        self.modules = tree.modules.clone();
        self.mod_bindings = (0..self.modules.len())
            .map(|_| ModuleScopeData::default())
            .collect();
        for m in &self.modules {
            for (cname, &(cid, cvis, cspan)) in &m.children {
                self.mod_bindings[m.id.0 as usize].mods.insert(
                    cname.clone(),
                    ScopedEntry {
                        target: cid,
                        decl_mod: m.id,
                        underlying_vis: cvis,
                        binding_vis: cvis,
                        decl_span: cspan,
                        is_import: false,
                    },
                );
            }
        }
    }

    fn register_type_name(&mut self, raw_name: &str, canon_name: &str, span: Span) -> bool {
        if Self::is_builtin_type_name(raw_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("cannot shadow built-in type '{raw_name}'"),
                Some(span),
            ));
            return false;
        }
        if Self::is_reserved_decl_name(raw_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("type name '{raw_name}' is reserved"),
                Some(span),
            ));
            return false;
        }
        if self.type_names.contains_key(canon_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("duplicate type declaration '{canon_name}'"),
                Some(span),
            ));
            false
        } else {
            self.type_names.insert(canon_name.to_string(), span);
            true
        }
    }

    fn register_top_name(&mut self, raw_name: &str, canon_name: &str, span: Span) -> bool {
        if Self::is_reserved_decl_name(raw_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("item name '{raw_name}' is reserved"),
                Some(span),
            ));
            return false;
        }
        if self.top_names.contains_key(canon_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("duplicate top-level symbol '{canon_name}'"),
                Some(span),
            ));
            false
        } else {
            self.top_names.insert(canon_name.to_string(), span);
            true
        }
    }

    fn collect_types(&mut self, tree: &ModuleTree<'_>) {
        // Pass 1a: assign StructIds, EnumIds, and record raw TypeAliases per module.
        for entry in &tree.items {
            let mod_id = entry.mod_id;
            let mod_path = self.modules[mod_id.0 as usize].path.clone();
            match entry.item {
                ItemAst::TypeAlias(ta) => {
                    if self.mod_bindings[mod_id.0 as usize]
                        .types
                        .contains_key(&ta.name)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "duplicate type declaration '{}' in module '{}'",
                                ta.name,
                                self.mod_label(mod_id)
                            ),
                            Some(ta.name_span),
                        ));
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &ta.name);
                    if self.register_type_name(&ta.name, &canon, ta.name_span) {
                        let idx = self.alias_ids.len();
                        self.alias_ids.push(canon.clone());
                        self.raw_aliases.insert(canon.clone(), ta.target.clone());
                        self.alias_mods.insert(canon, mod_id);
                        self.mod_bindings[mod_id.0 as usize].types.insert(
                            ta.name.clone(),
                            ScopedEntry {
                                target: TypeSym::TypeAlias(idx),
                                decl_mod: mod_id,
                                underlying_vis: ta.vis,
                                binding_vis: ta.vis,
                                decl_span: ta.span,
                                is_import: false,
                            },
                        );
                    }
                }
                ItemAst::Struct(s) => {
                    if self.mod_bindings[mod_id.0 as usize]
                        .types
                        .contains_key(&s.name)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "duplicate type declaration '{}' in module '{}'",
                                s.name,
                                self.mod_label(mod_id)
                            ),
                            Some(s.name_span),
                        ));
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &s.name);
                    if self.register_type_name(&s.name, &canon, s.name_span) {
                        let id = StructId(self.next_struct_id);
                        self.next_struct_id += 1;
                        self.struct_ids.insert(canon.clone(), id);
                        self.struct_canon_names.insert(id, canon);
                        self.struct_mods.insert(id, mod_id);
                        self.mod_bindings[mod_id.0 as usize].types.insert(
                            s.name.clone(),
                            ScopedEntry {
                                target: TypeSym::Struct(id),
                                decl_mod: mod_id,
                                underlying_vis: s.vis,
                                binding_vis: s.vis,
                                decl_span: s.span,
                                is_import: false,
                            },
                        );
                    }
                }
                ItemAst::Enum(e) => {
                    if self.mod_bindings[mod_id.0 as usize]
                        .types
                        .contains_key(&e.name)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "duplicate type declaration '{}' in module '{}'",
                                e.name,
                                self.mod_label(mod_id)
                            ),
                            Some(e.name_span),
                        ));
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &e.name);
                    if self.register_type_name(&e.name, &canon, e.name_span) {
                        let id = EnumId(self.next_enum_id);
                        self.next_enum_id += 1;
                        self.enum_ids.insert(canon.clone(), id);
                        self.enum_canon_names.insert(id, canon);
                        self.enum_mods.insert(id, mod_id);
                        self.mod_bindings[mod_id.0 as usize].types.insert(
                            e.name.clone(),
                            ScopedEntry {
                                target: TypeSym::Enum(id),
                                decl_mod: mod_id,
                                underlying_vis: e.vis,
                                binding_vis: e.vis,
                                decl_span: e.span,
                                is_import: false,
                            },
                        );
                    }
                }
                _ => {}
            }
        }

        // Pass 1a.2: pre-allocate deterministic ContractIds and FnIds for all items
        // so `Checked<T, P>` in type aliases, structs, and enums can resolve forward-declared `P`.
        self.pre_register_items(tree);
    }

    fn resolve_aliases_and_decls(&mut self, tree: &ModuleTree<'_>) {
        // Pass 1b: resolve all type aliases with cycle detection in their declaring module.
        let alias_names = self.alias_ids.clone();
        for canon in alias_names {
            let mut visiting = BTreeSet::new();
            let mut visiting_preds = BTreeSet::new();
            let _ = self.resolve_alias(&canon, &mut visiting, &mut visiting_preds);
        }

        // Pass 1c: resolve struct fields and enum variants.
        for entry in &tree.items {
            let mod_id = entry.mod_id;
            let mod_path = self.modules[mod_id.0 as usize].path.clone();
            match entry.item {
                ItemAst::Struct(s) => {
                    let canon = canon_symbol_name(&mod_path, &s.name);
                    let Some(&sid) = self.struct_ids.get(&canon) else {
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
                        if let Some(fty) = self.resolve_type_in_mod(mod_id, &f.ty) {
                            fields.push((f.name.clone(), fty));
                        }
                    }
                    let decl = TypedStructDecl {
                        id: sid,
                        vis: s.vis,
                        name: canon,
                        fields,
                        span: s.span,
                    };
                    self.struct_decls.insert(sid, decl.clone());
                    self.program.structs.push(decl);
                }
                ItemAst::Enum(e) => {
                    let canon = canon_symbol_name(&mod_path, &e.name);
                    let Some(&eid) = self.enum_ids.get(&canon) else {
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
                            Some(pt) => Some(match self.resolve_type_in_mod(mod_id, pt) {
                                Some(t) => t,
                                None => continue,
                            }),
                            None => None,
                        };
                        self.variant_index
                            .entry(v.name.clone())
                            .or_default()
                            .push((eid, vidx, mod_id));
                        variants.push((v.name.clone(), pty));
                    }
                    let decl = TypedEnumDecl {
                        id: eid,
                        vis: e.vis,
                        name: canon,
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

    fn pre_register_items(&mut self, tree: &ModuleTree<'_>) {
        let mut seen_top = BTreeSet::new();
        for entry in &tree.items {
            let mod_id = entry.mod_id;
            let mod_path = self.modules[mod_id.0 as usize].path.clone();
            match entry.item {
                ItemAst::Mod(_) | ItemAst::TypeAlias(_) | ItemAst::Struct(_) | ItemAst::Enum(_) => {
                }
                ItemAst::Use(u) => {
                    if u.vis == Visibility::Public && Self::is_reserved_decl_name("") {
                        unreachable!()
                    }
                    match &u.tree {
                        UseTreeAst::Single { path, alias } => {
                            let Some((last, prefix)) = path.split_last() else {
                                continue;
                            };
                            self.mod_bindings[mod_id.0 as usize].uses.push(PendingUse {
                                vis: u.vis,
                                prefix: prefix.to_vec(),
                                name: last.0.clone(),
                                name_span: last.1,
                                alias: alias.clone(),
                                span: u.span,
                            });
                        }
                        UseTreeAst::Group { prefix, items } => {
                            for it in items {
                                self.mod_bindings[mod_id.0 as usize].uses.push(PendingUse {
                                    vis: u.vis,
                                    prefix: prefix.clone(),
                                    name: it.name.clone(),
                                    name_span: it.name_span,
                                    alias: it.alias.clone(),
                                    span: it.span,
                                });
                            }
                        }
                    }
                }
                ItemAst::Contract(c) => {
                    if Self::is_reserved_decl_name(&c.name) {
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &c.name);
                    if seen_top.insert(canon.clone()) {
                        let cid = ContractId(self.next_contract_id);
                        self.next_contract_id += 1;
                        self.pre_contracts_by_id.insert(
                            cid,
                            PreContractInfo {
                                mod_id,
                                canon_name: canon.clone(),
                                has_requires: !c.requires.is_empty(),
                            },
                        );
                        self.mod_bindings[mod_id.0 as usize].vals.insert(
                            c.name.clone(),
                            ScopedEntry {
                                target: ValSym::Contract(cid),
                                decl_mod: mod_id,
                                underlying_vis: c.vis,
                                binding_vis: c.vis,
                                decl_span: c.span,
                                is_import: false,
                            },
                        );
                    }
                }
                ItemAst::Spec(s) => {
                    if Self::is_reserved_decl_name(&s.name) {
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &s.name);
                    if seen_top.insert(canon.clone()) {
                        let cid = ContractId(self.next_contract_id);
                        self.next_contract_id += 1;
                        let fid = FnId(self.next_fn_id);
                        self.next_fn_id += 1;
                        self.pre_contracts_by_id.insert(
                            cid,
                            PreContractInfo {
                                mod_id,
                                canon_name: canon.clone(),
                                has_requires: !s.requires.is_empty(),
                            },
                        );
                        self.pre_fns_by_id.insert(
                            fid,
                            PreFnInfo {
                                id: fid,
                                mod_id,
                                canon_name: canon.clone(),
                                flavor: FnFlavor::Total,
                                params: s.params.clone(),
                                ret_ty: s.ret_ty.clone(),
                                has_requires: !s.requires.is_empty(),
                                implements_contract: None,
                                has_verify_attr: false,
                            },
                        );
                        self.mod_bindings[mod_id.0 as usize].vals.insert(
                            s.name.clone(),
                            ScopedEntry {
                                target: ValSym::Spec {
                                    contract_id: cid,
                                    fn_id: fid,
                                },
                                decl_mod: mod_id,
                                underlying_vis: s.vis,
                                binding_vis: s.vis,
                                decl_span: s.span,
                                is_import: false,
                            },
                        );
                    }
                }
                ItemAst::Function(f) => {
                    if Self::is_reserved_decl_name(&f.name) {
                        continue;
                    }
                    let canon = canon_symbol_name(&mod_path, &f.name);
                    if seen_top.insert(canon.clone()) {
                        let fid = FnId(self.next_fn_id);
                        self.next_fn_id += 1;
                        self.pre_fns_by_id.insert(
                            fid,
                            PreFnInfo {
                                id: fid,
                                mod_id,
                                canon_name: canon,
                                flavor: f.flavor,
                                params: f.params.clone(),
                                ret_ty: f.ret_ty.clone(),
                                has_requires: !f.requires.is_empty(),
                                implements_contract: f.implements.as_ref().map(|imp| {
                                    (imp.contract_path.clone(), imp.contract_name.clone())
                                }),
                                has_verify_attr: f.verify.is_some(),
                            },
                        );
                        self.mod_bindings[mod_id.0 as usize].vals.insert(
                            f.name.clone(),
                            ScopedEntry {
                                target: ValSym::Fn(fid),
                                decl_mod: mod_id,
                                underlying_vis: f.vis,
                                binding_vis: f.vis,
                                decl_span: f.span,
                                is_import: false,
                            },
                        );
                    }
                }
                ItemAst::Law(l) => {
                    let canon = canon_symbol_name(&mod_path, &l.name);
                    if seen_top.insert(canon.clone()) {
                        self.other_top_kinds.insert(canon, "law");
                    }
                    self.mod_bindings[mod_id.0 as usize]
                        .other_names
                        .entry(l.name.clone())
                        .or_insert(l.name_span);
                }
                ItemAst::Decision(d) => {
                    let canon = canon_symbol_name(&mod_path, &d.name);
                    if seen_top.insert(canon.clone()) {
                        self.other_top_kinds.insert(canon, "decision");
                    }
                    self.mod_bindings[mod_id.0 as usize]
                        .other_names
                        .entry(d.name.clone())
                        .or_insert(d.name_span);
                }
            }
        }
    }

    fn val_type_slug(&self, ty: &ValType) -> String {
        match ty {
            ValType::Int => "Int".to_string(),
            ValType::Bool => "Bool".to_string(),
            ValType::I64 => "i64".to_string(),
            ValType::U64 => "u64".to_string(),
            ValType::U32 => "u32".to_string(),
            ValType::U8 => "u8".to_string(),
            ValType::Bytes => "Bytes".to_string(),
            ValType::Tuple(ts) => {
                if ts.is_empty() {
                    "Unit".to_string()
                } else {
                    let parts: Vec<String> = ts.iter().map(|t| self.val_type_slug(t)).collect();
                    format!("Tup{}_{}", ts.len(), parts.join("_"))
                }
            }
            ValType::List(t) => format!("List_{}", self.val_type_slug(t)),
            ValType::Option(t) => format!("Option_{}", self.val_type_slug(t)),
            ValType::Map(k, v) => {
                format!("Map_{}_{}", self.val_type_slug(k), self.val_type_slug(v))
            }
            ValType::Struct(_, name) | ValType::Enum(_, name) => name.clone(),
            ValType::Checked {
                inner, pred_name, ..
            } => format!(
                "Checked_{}_{}",
                self.val_type_slug(inner),
                pred_name.replace("::", "__")
            ),
        }
    }

    fn intern_result_enum(&mut self, ok_ty: ValType, err_ty: ValType, span: Span) -> EnumId {
        let key = (ok_ty.clone(), err_ty.clone());
        if let Some(&eid) = self.result_enums.get(&key) {
            return eid;
        }
        let mut name = format!(
            "Result__{}__{}",
            self.val_type_slug(&ok_ty),
            self.val_type_slug(&err_ty)
        );
        if self.type_names.contains_key(&name)
            || self
                .enum_canon_names
                .values()
                .any(|existing| existing == &name)
        {
            name = format!("{name}__{}", self.next_enum_id);
        }
        let eid = EnumId(self.next_enum_id);
        self.next_enum_id += 1;
        let decl = TypedEnumDecl {
            id: eid,
            vis: Visibility::Public,
            name: name.clone(),
            variants: vec![
                ("Ok".to_string(), Some(ok_ty.clone())),
                ("Err".to_string(), Some(err_ty.clone())),
            ],
            span,
        };
        self.type_names.entry(name.clone()).or_insert(span);
        self.enum_ids.insert(name.clone(), eid);
        self.enum_canon_names.insert(eid, name);
        self.enum_mods.insert(eid, ModId::ROOT);
        self.enum_decls.insert(eid, decl.clone());
        self.program.enums.push(decl);
        self.result_enums.insert(key.clone(), eid);
        self.result_enum_info.insert(eid, key);
        eid
    }

    fn as_result_enum(&self, ty: &ValType) -> Option<(EnumId, ValType, ValType)> {
        let ValType::Enum(eid, _) = ty else {
            return None;
        };
        let (ok_ty, err_ty) = self.result_enum_info.get(eid)?;
        Some((*eid, ok_ty.clone(), err_ty.clone()))
    }

    fn type_sym_mod(&self, sym: TypeSym) -> ModId {
        match sym {
            TypeSym::Struct(sid) => self.struct_mods.get(&sid).copied().unwrap_or(ModId::ROOT),
            TypeSym::Enum(eid) => self.enum_mods.get(&eid).copied().unwrap_or(ModId::ROOT),
            TypeSym::TypeAlias(idx) => self
                .alias_mods
                .get(&self.alias_ids[idx])
                .copied()
                .unwrap_or(ModId::ROOT),
        }
    }

    fn type_sym_canon(&self, sym: TypeSym) -> String {
        match sym {
            TypeSym::Struct(sid) => self.struct_canon_names[&sid].clone(),
            TypeSym::Enum(eid) => self.enum_canon_names[&eid].clone(),
            TypeSym::TypeAlias(idx) => self.alias_ids[idx].clone(),
        }
    }

    fn val_sym_mod(&self, sym: ValSym) -> ModId {
        match sym {
            ValSym::Contract(cid) => self
                .pre_contracts_by_id
                .get(&cid)
                .map_or(ModId::ROOT, |c| c.mod_id),
            ValSym::Fn(fid) | ValSym::Spec { fn_id: fid, .. } => self
                .pre_fns_by_id
                .get(&fid)
                .map_or(ModId::ROOT, |f| f.mod_id),
        }
    }

    fn val_sym_canon(&self, sym: ValSym) -> String {
        match sym {
            ValSym::Contract(cid) => self.pre_contracts_by_id[&cid].canon_name.clone(),
            ValSym::Fn(fid) | ValSym::Spec { fn_id: fid, .. } => {
                self.pre_fns_by_id[&fid].canon_name.clone()
            }
        }
    }

    fn resolve_mod_path(
        &mut self,
        viewer_mod: ModId,
        segments: &[(String, Span)],
        allow_root_fallback: bool,
        emit_errors: bool,
    ) -> Option<ModId> {
        if segments.is_empty() {
            return Some(viewer_mod);
        }
        let mut idx = 0usize;
        let mut cur = match segments[0].0.as_str() {
            "self" => {
                idx = 1;
                viewer_mod
            }
            "crate" => {
                idx = 1;
                ModId::ROOT
            }
            "super" => {
                let mut c = viewer_mod;
                while idx < segments.len() && segments[idx].0 == "super" {
                    if let Some(p) = self.modules[c.0 as usize].parent {
                        c = p;
                        idx += 1;
                    } else {
                        if emit_errors {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                "cannot use `super` above root module",
                                Some(segments[idx].1),
                            ));
                        }
                        return None;
                    }
                }
                c
            }
            first => {
                if !self.mod_bindings[viewer_mod.0 as usize]
                    .mods
                    .contains_key(first)
                    && allow_root_fallback
                    && viewer_mod != ModId::ROOT
                    && self.mod_bindings[ModId::ROOT.0 as usize]
                        .mods
                        .contains_key(first)
                {
                    ModId::ROOT
                } else {
                    viewer_mod
                }
            }
        };

        while idx < segments.len() {
            let (ref seg, seg_span) = segments[idx];
            if matches!(seg.as_str(), "self" | "super" | "crate") {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0102ParseError,
                        format!("keyword `{seg}` can only appear at the start of a path"),
                        Some(seg_span),
                    ));
                }
                return None;
            }
            let Some(entry) = self.mod_bindings[cur.0 as usize].mods.get(seg).cloned() else {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown module '{seg}' in '{}'", self.mod_label(cur)),
                        Some(seg_span),
                    ));
                }
                return None;
            };
            if !self.can_access_in_holder(viewer_mod, entry.decl_mod, entry.binding_vis) {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0218ModuleVisibility,
                        format!("module '{seg}' is private"),
                        Some(seg_span),
                    ));
                }
                return None;
            }
            self.record_mod_dep(viewer_mod, entry.target, seg_span);
            cur = entry.target;
            idx += 1;
        }
        Some(cur)
    }

    fn resolve_mod_path_strs(
        &mut self,
        viewer_mod: ModId,
        segments: &[String],
        span: Span,
        emit_errors: bool,
    ) -> Option<ModId> {
        let with_spans: Vec<(String, Span)> = segments.iter().map(|s| (s.clone(), span)).collect();
        self.resolve_mod_path(viewer_mod, &with_spans, true, emit_errors)
    }

    fn record_mod_dep(&mut self, from_mod: ModId, to_mod: ModId, span: Span) {
        if !self.is_descendant_or_same(from_mod, to_mod)
            && !self.is_descendant_or_same(to_mod, from_mod)
        {
            self.mod_dep_edges
                .entry(from_mod)
                .or_default()
                .push((to_mod, span));
        }
    }

    fn resolve_all_uses(&mut self) {
        let mut pending: Vec<(ModId, PendingUse)> = Vec::new();
        for (idx, mb) in self.mod_bindings.iter_mut().enumerate() {
            let mod_id = ModId(idx as u32);
            for u in mb.uses.drain(..) {
                pending.push((mod_id, u));
            }
        }
        if pending.is_empty() {
            return;
        }

        loop {
            let mut next_pending = Vec::new();
            let mut made_progress = false;

            for (viewer_mod, u) in pending {
                match self.try_apply_use(viewer_mod, &u, false) {
                    Ok(true) => made_progress = true,
                    Ok(false) => next_pending.push((viewer_mod, u)),
                    Err(()) => made_progress = true,
                }
            }

            if next_pending.is_empty() {
                return;
            }
            if !made_progress {
                for (viewer_mod, u) in next_pending {
                    let _ = self.try_apply_use(viewer_mod, &u, true);
                }
                return;
            }
            pending = next_pending;
        }
    }

    fn try_apply_use(
        &mut self,
        viewer_mod: ModId,
        u: &PendingUse,
        emit_errors: bool,
    ) -> Result<bool, ()> {
        let target_mod = if u.prefix.is_empty() {
            if emit_errors {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!(
                        "`use` path '{}' must reference a module (e.g. `use mod_name::{};`)",
                        u.name, u.name
                    ),
                    Some(u.name_span),
                ));
                return Err(());
            }
            return Ok(false);
        } else {
            let Some(m) = self.resolve_mod_path(viewer_mod, &u.prefix, true, emit_errors) else {
                return if emit_errors { Err(()) } else { Ok(false) };
            };
            m
        };

        let local_name = u
            .alias
            .as_ref()
            .map_or_else(|| u.name.clone(), |(a, _)| a.clone());
        let local_span = u.alias.as_ref().map_or(u.name_span, |(_, s)| *s);
        if Self::is_reserved_decl_name(&local_name) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("cannot bind import alias '{local_name}'"),
                Some(local_span),
            ));
            return Err(());
        }

        let mod_entry = self.mod_bindings[target_mod.0 as usize]
            .mods
            .get(&u.name)
            .cloned();
        let type_entry = self.mod_bindings[target_mod.0 as usize]
            .types
            .get(&u.name)
            .cloned();
        let val_entry = self.mod_bindings[target_mod.0 as usize]
            .vals
            .get(&u.name)
            .cloned();
        let other_span = self.mod_bindings[target_mod.0 as usize]
            .other_names
            .get(&u.name)
            .copied();

        if mod_entry.is_none() && type_entry.is_none() && val_entry.is_none() {
            if let Some(_osp) = other_span {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        format!(
                            "`use` cannot import `law` or `decision` '{}'; reference contract/law explicitly",
                            u.name
                        ),
                        Some(u.name_span),
                    ));
                    return Err(());
                }
                return Ok(false);
            }
            if emit_errors {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!(
                        "unresolved import '{}::{}'",
                        self.mod_label(target_mod),
                        u.name
                    ),
                    Some(u.name_span),
                ));
                return Err(());
            }
            return Ok(false);
        }

        let mut bound_any = false;
        let mut vis_denied: Option<&'static str> = None;

        if let Some(me) = mod_entry {
            if !self.can_access_in_holder(viewer_mod, me.decl_mod, me.binding_vis) {
                vis_denied = Some("module");
            } else if u.vis == Visibility::Public && me.underlying_vis != Visibility::Public {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0218ModuleVisibility,
                        format!("cannot re-export private module '{}' as `pub`", u.name),
                        Some(u.span),
                    ));
                    return Err(());
                }
                return Ok(false);
            } else {
                if let Some(existing) = self.mod_bindings[viewer_mod.0 as usize]
                    .mods
                    .get(&local_name)
                {
                    if existing.target != me.target
                        || (!existing.is_import && existing.decl_mod == viewer_mod)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "the module '{local_name}' is imported/defined multiple times in '{}'",
                                self.mod_label(viewer_mod)
                            ),
                            Some(local_span),
                        ));
                        return Err(());
                    }
                } else {
                    self.mod_bindings[viewer_mod.0 as usize].mods.insert(
                        local_name.clone(),
                        ScopedEntry {
                            target: me.target,
                            decl_mod: viewer_mod,
                            underlying_vis: me.underlying_vis,
                            binding_vis: u.vis,
                            decl_span: u.span,
                            is_import: true,
                        },
                    );
                    self.record_mod_dep(viewer_mod, target_mod, u.span);
                    self.record_mod_dep(viewer_mod, me.target, u.span);
                    self.program.use_edges.push(TypedUseEdge {
                        from_span: u.span,
                        from_mod: self.mod_label(viewer_mod),
                        target_kind: "mod".to_string(),
                        target_name: self.modules[me.target.0 as usize].path.join("::"),
                        target_span: me.decl_span,
                    });
                }
                bound_any = true;
            }
        }

        if let Some(te) = type_entry {
            if !self.can_access_in_holder(viewer_mod, te.decl_mod, te.binding_vis) {
                vis_denied = Some("type");
            } else if u.vis == Visibility::Public && te.underlying_vis != Visibility::Public {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0218ModuleVisibility,
                        format!("cannot re-export private type '{}' as `pub`", u.name),
                        Some(u.span),
                    ));
                    return Err(());
                }
                return Ok(false);
            } else if Self::is_builtin_type_name(&local_name) {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0201DuplicateSymbol,
                    format!("cannot shadow built-in type '{local_name}' with `use` alias"),
                    Some(local_span),
                ));
                return Err(());
            } else {
                let target_orig_mod = self.type_sym_mod(te.target);
                let canon_name = self.type_sym_canon(te.target);
                if let Some(existing) = self.mod_bindings[viewer_mod.0 as usize]
                    .types
                    .get(&local_name)
                {
                    if self.type_sym_canon(existing.target) != canon_name
                        || (!existing.is_import && existing.decl_mod == viewer_mod)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "the type '{local_name}' is imported/defined multiple times in '{}'",
                                self.mod_label(viewer_mod)
                            ),
                            Some(local_span),
                        ));
                        return Err(());
                    }
                } else {
                    self.mod_bindings[viewer_mod.0 as usize].types.insert(
                        local_name.clone(),
                        ScopedEntry {
                            target: te.target,
                            decl_mod: viewer_mod,
                            underlying_vis: te.underlying_vis,
                            binding_vis: u.vis,
                            decl_span: u.span,
                            is_import: true,
                        },
                    );
                    self.record_mod_dep(viewer_mod, target_mod, u.span);
                    self.record_mod_dep(viewer_mod, target_orig_mod, u.span);
                    self.program.use_edges.push(TypedUseEdge {
                        from_span: u.span,
                        from_mod: self.mod_label(viewer_mod),
                        target_kind: "type".to_string(),
                        target_name: canon_name,
                        target_span: te.decl_span,
                    });
                }
                bound_any = true;
            }
        }

        if let Some(ve) = val_entry {
            if !self.can_access_in_holder(viewer_mod, ve.decl_mod, ve.binding_vis) {
                vis_denied = Some("item");
            } else if u.vis == Visibility::Public && ve.underlying_vis != Visibility::Public {
                if emit_errors {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0218ModuleVisibility,
                        format!("cannot re-export private item '{}' as `pub`", u.name),
                        Some(u.span),
                    ));
                    return Err(());
                }
                return Ok(false);
            } else {
                let target_orig_mod = self.val_sym_mod(ve.target);
                let canon_name = self.val_sym_canon(ve.target);
                if let Some(existing) = self.mod_bindings[viewer_mod.0 as usize]
                    .vals
                    .get(&local_name)
                {
                    if self.val_sym_canon(existing.target) != canon_name
                        || (!existing.is_import && existing.decl_mod == viewer_mod)
                    {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "the symbol '{local_name}' is imported/defined multiple times in '{}'",
                                self.mod_label(viewer_mod)
                            ),
                            Some(local_span),
                        ));
                        return Err(());
                    }
                } else {
                    self.mod_bindings[viewer_mod.0 as usize].vals.insert(
                        local_name,
                        ScopedEntry {
                            target: ve.target,
                            decl_mod: viewer_mod,
                            underlying_vis: ve.underlying_vis,
                            binding_vis: u.vis,
                            decl_span: u.span,
                            is_import: true,
                        },
                    );
                    self.record_mod_dep(viewer_mod, target_mod, u.span);
                    self.record_mod_dep(viewer_mod, target_orig_mod, u.span);
                    self.program.use_edges.push(TypedUseEdge {
                        from_span: u.span,
                        from_mod: self.mod_label(viewer_mod),
                        target_kind: "val".to_string(),
                        target_name: canon_name,
                        target_span: ve.decl_span,
                    });
                }
                bound_any = true;
            }
        }

        if bound_any {
            return Ok(true);
        }
        if let Some(kind) = vis_denied {
            if emit_errors {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0218ModuleVisibility,
                    format!(
                        "{kind} '{}' in '{}' is private",
                        u.name,
                        self.mod_label(target_mod)
                    ),
                    Some(u.name_span),
                ));
                return Err(());
            }
            return Ok(false);
        }
        Ok(false)
    }

    fn resolve_type_sym(
        &mut self,
        viewer_mod: ModId,
        module_path: &[String],
        name: &str,
        span: Span,
        emit_not_found: bool,
    ) -> Option<TypeSym> {
        let target_mod = if module_path.is_empty() {
            viewer_mod
        } else {
            self.resolve_mod_path_strs(viewer_mod, module_path, span, emit_not_found)?
        };
        let Some(entry) = self.mod_bindings[target_mod.0 as usize]
            .types
            .get(name)
            .cloned()
        else {
            if emit_not_found {
                let q = if module_path.is_empty() {
                    name.to_string()
                } else {
                    format!("{}::{name}", module_path.join("::"))
                };
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown type '{q}'"),
                    Some(span),
                ));
            }
            return None;
        };
        if !module_path.is_empty()
            && !self.can_access_in_holder(viewer_mod, entry.decl_mod, entry.binding_vis)
        {
            self.diags.push(Diagnostic::new(
                DiagCode::E0218ModuleVisibility,
                format!("type '{}::{name}' is private", self.mod_label(target_mod)),
                Some(span),
            ));
            return None;
        }
        self.record_mod_dep(viewer_mod, target_mod, span);
        self.record_mod_dep(viewer_mod, self.type_sym_mod(entry.target), span);
        Some(entry.target)
    }

    fn resolve_val_sym(
        &mut self,
        viewer_mod: ModId,
        module_path: &[String],
        name: &str,
        span: Span,
        emit_not_found: bool,
    ) -> Option<ValSym> {
        let target_mod = if module_path.is_empty() {
            viewer_mod
        } else {
            self.resolve_mod_path_strs(viewer_mod, module_path, span, emit_not_found)?
        };
        let Some(entry) = self.mod_bindings[target_mod.0 as usize]
            .vals
            .get(name)
            .cloned()
        else {
            if emit_not_found {
                let q = if module_path.is_empty() {
                    name.to_string()
                } else {
                    format!("{}::{name}", module_path.join("::"))
                };
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown symbol '{q}'"),
                    Some(span),
                ));
            }
            return None;
        };
        if !module_path.is_empty()
            && !self.can_access_in_holder(viewer_mod, entry.decl_mod, entry.binding_vis)
        {
            self.diags.push(Diagnostic::new(
                DiagCode::E0218ModuleVisibility,
                format!("symbol '{}::{name}' is private", self.mod_label(target_mod)),
                Some(span),
            ));
            return None;
        }
        self.record_mod_dep(viewer_mod, target_mod, span);
        self.record_mod_dep(viewer_mod, self.val_sym_mod(entry.target), span);
        Some(entry.target)
    }

    fn check_module_cycles(&mut self) {
        if self.mod_dep_edges.is_empty() {
            return;
        }
        let n = self.modules.len();
        let mut color = vec![0u8; n];
        let mut reported = BTreeSet::new();
        for start in 0..n {
            if color[start] == 0 {
                self.dfs_module_cycles(ModId(start as u32), &mut color, &mut reported);
            }
        }
    }

    fn dfs_module_cycles(
        &mut self,
        u: ModId,
        color: &mut [u8],
        reported: &mut BTreeSet<(ModId, ModId)>,
    ) {
        color[u.0 as usize] = 1;
        let edges = self.mod_dep_edges.get(&u).cloned().unwrap_or_default();
        for (v, sp) in edges {
            let st = color[v.0 as usize];
            if st == 1 {
                if reported.insert((u, v)) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0219ModuleCycle,
                        format!(
                            "cyclic module dependency between '{}' and '{}'",
                            self.mod_label(u),
                            self.mod_label(v)
                        ),
                        Some(sp),
                    ));
                }
            } else if st == 0 {
                self.dfs_module_cycles(v, color, reported);
            }
        }
        color[u.0 as usize] = 2;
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
        let alias_mod = self.alias_mods.get(name).copied().unwrap_or(ModId::ROOT);
        if !visiting.insert(name.to_string()) {
            self.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("cyclic type alias '{name}'"),
                Some(target.span()),
            ));
            return None;
        }
        let resolved = self.resolve_type_inner(alias_mod, &target, visiting, visiting_preds)?;
        visiting.remove(name);
        self.resolved_aliases
            .insert(name.to_string(), resolved.clone());
        Some(resolved)
    }

    fn resolve_type_in_mod(&mut self, mod_id: ModId, ty: &TypeAst) -> Option<ValType> {
        let mut visiting = BTreeSet::new();
        let mut visiting_preds = BTreeSet::new();
        self.resolve_type_inner(mod_id, ty, &mut visiting, &mut visiting_preds)
    }

    fn resolve_type_inner(
        &mut self,
        cur_mod: ModId,
        ty: &TypeAst,
        visiting: &mut BTreeSet<String>,
        visiting_preds: &mut BTreeSet<FnId>,
    ) -> Option<ValType> {
        match ty {
            TypeAst::Tuple { elems, .. } => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(self.resolve_type_inner(cur_mod, e, visiting, visiting_preds)?);
                }
                Some(ValType::Tuple(ts))
            }
            TypeAst::Named {
                module_path,
                name,
                args,
                span,
            } => {
                if module_path.is_empty() {
                    match name.as_str() {
                        "Int" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::Int);
                        }
                        "Bool" | "bool" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::Bool);
                        }
                        "i64" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::I64);
                        }
                        "u64" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::U64);
                        }
                        "u32" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::U32);
                        }
                        "u8" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::U8);
                        }
                        "Bytes" => {
                            self.check_no_type_args(name, args, *span)?;
                            return Some(ValType::Bytes);
                        }
                        "List" => {
                            if args.len() != 1 {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0204ArityMismatch,
                                    format!(
                                        "`List<T>` expects 1 type argument, got {}",
                                        args.len()
                                    ),
                                    Some(*span),
                                ));
                                return None;
                            }
                            let inner = self.resolve_type_inner(
                                cur_mod,
                                &args[0],
                                visiting,
                                visiting_preds,
                            )?;
                            return Some(ValType::List(Box::new(inner)));
                        }
                        "Option" => {
                            if args.len() != 1 {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0204ArityMismatch,
                                    format!(
                                        "`Option<T>` expects 1 type argument, got {}",
                                        args.len()
                                    ),
                                    Some(*span),
                                ));
                                return None;
                            }
                            let inner = self.resolve_type_inner(
                                cur_mod,
                                &args[0],
                                visiting,
                                visiting_preds,
                            )?;
                            return Some(ValType::Option(Box::new(inner)));
                        }
                        "Map" => {
                            if args.len() != 2 {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0204ArityMismatch,
                                    format!(
                                        "`Map<K, V>` expects 2 type arguments, got {}",
                                        args.len()
                                    ),
                                    Some(*span),
                                ));
                                return None;
                            }
                            let k = self.resolve_type_inner(
                                cur_mod,
                                &args[0],
                                visiting,
                                visiting_preds,
                            )?;
                            if !Self::is_valid_map_key_ty(&k) {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0203TypeMismatch,
                                    format!(
                                        "invalid Map key type '{k}'; requires ordered scalar key (`u64`, `i64`, `u32`, `u8`, `Int`, `Bool`)"
                                    ),
                                    Some(args[0].span()),
                                ));
                                return None;
                            }
                            let v = self.resolve_type_inner(
                                cur_mod,
                                &args[1],
                                visiting,
                                visiting_preds,
                            )?;
                            return Some(ValType::Map(Box::new(k), Box::new(v)));
                        }
                        "Result" => {
                            if args.len() != 2 {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0204ArityMismatch,
                                    format!(
                                        "`Result<T, E>` expects 2 type arguments, got {}",
                                        args.len()
                                    ),
                                    Some(*span),
                                ));
                                return None;
                            }
                            let ok_ty = self.resolve_type_inner(
                                cur_mod,
                                &args[0],
                                visiting,
                                visiting_preds,
                            )?;
                            let err_ty = self.resolve_type_inner(
                                cur_mod,
                                &args[1],
                                visiting,
                                visiting_preds,
                            )?;
                            let eid = self.intern_result_enum(ok_ty, err_ty, *span);
                            let ename = self.enum_canon_names[&eid].clone();
                            return Some(ValType::Enum(eid, ename));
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
                            let inner = self.resolve_type_inner(
                                cur_mod,
                                &args[0],
                                visiting,
                                visiting_preds,
                            )?;
                            let TypeAst::Named {
                                module_path: p_mod,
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
                            let pred_disp = if p_mod.is_empty() {
                                pred_name.clone()
                            } else {
                                format!("{}::{pred_name}", p_mod.join("::"))
                            };
                            let diags_before = self.diags.len();
                            let sym_opt =
                                self.resolve_val_sym(cur_mod, p_mod, pred_name, *pred_span, false);
                            let pre_fn = match sym_opt {
                                Some(ValSym::Fn(fid) | ValSym::Spec { fn_id: fid, .. }) => {
                                    self.pre_fns_by_id[&fid].clone()
                                }
                                Some(ValSym::Contract(_)) => {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0217InvalidCheckedType,
                                        format!(
                                            "predicate '{pred_disp}' in `Checked<T, P>` cannot be an abstract contract; expected a `total fn`"
                                        ),
                                        Some(*pred_span),
                                    ));
                                    return None;
                                }
                                None => {
                                    if self.diags.len() > diags_before {
                                        return None;
                                    }
                                    let is_type = (p_mod.is_empty()
                                        && Self::is_builtin_type_name(pred_name))
                                        || self
                                            .resolve_type_sym(
                                                cur_mod, p_mod, pred_name, *pred_span, false,
                                            )
                                            .is_some();
                                    if self.diags.len() > diags_before {
                                        return None;
                                    }
                                    if is_type {
                                        self.diags.push(Diagnostic::new(
                                            DiagCode::E0217InvalidCheckedType,
                                            format!(
                                                "'{pred_disp}' is a type, not a `total fn` predicate for `Checked<T, P>`"
                                            ),
                                            Some(*pred_span),
                                        ));
                                    } else {
                                        let kind_opt = self
                                            .resolve_mod_path_strs(
                                                cur_mod, p_mod, *pred_span, false,
                                            )
                                            .and_then(|mid| {
                                                let mod_path = &self.modules[mid.0 as usize].path;
                                                let canon = canon_symbol_name(mod_path, pred_name);
                                                self.other_top_kinds.get(&canon).copied()
                                            });
                                        if let Some(kind) = kind_opt {
                                            self.diags.push(Diagnostic::new(
                                                DiagCode::E0217InvalidCheckedType,
                                                format!(
                                                    "'{pred_disp}' is a {kind}, not a `total fn` predicate for `Checked<T, P>`"
                                                ),
                                                Some(*pred_span),
                                            ));
                                        } else {
                                            self.diags.push(Diagnostic::new(
                                                DiagCode::E0202UnknownSymbol,
                                                format!(
                                                    "unknown predicate function '{pred_disp}' in `Checked<T, P>`"
                                                ),
                                                Some(*pred_span),
                                            ));
                                        }
                                    }
                                    return None;
                                }
                            };

                            if !visiting_preds.insert(pre_fn.id) {
                                self.reported_cyclic_preds.insert(pre_fn.id);
                                if self.reported_cyclic_spans.insert(*pred_span) {
                                    self.diags.push(Diagnostic::new(
                                        DiagCode::E0217InvalidCheckedType,
                                        format!(
                                            "cyclic `Checked` predicate '{pred_disp}': predicate signature depends on `Checked<_, {pred_disp}>`"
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
                                        "predicate '{pred_disp}' in `Checked<T, P>` must be a `total fn` (found {:?})",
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
                                        "predicate '{pred_disp}' in `Checked<T, P>` cannot have a `@verify` policy"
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
                                        "predicate '{pred_disp}' in `Checked<T, P>` cannot have a `requires` clause"
                                    ),
                                    Some(*pred_span),
                                ));
                                return None;
                            }
                            if let Some((imp_path, imp_name)) = &pre_fn.implements_contract
                                && let Some(ValSym::Contract(cid)) = self.resolve_val_sym(
                                    pre_fn.mod_id,
                                    imp_path,
                                    imp_name,
                                    *pred_span,
                                    false,
                                )
                                && let Some(cinfo) = self.pre_contracts_by_id.get(&cid)
                                && cinfo.has_requires
                            {
                                visiting_preds.remove(&pre_fn.id);
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0217InvalidCheckedType,
                                    format!(
                                        "predicate '{pred_disp}' in `Checked<T, P>` implements contract '{}' which has a `requires` clause",
                                        cinfo.canon_name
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
                                        "predicate '{pred_disp}' in `Checked<T, P>` must take exactly 1 parameter, found {}",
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
                                        "predicate '{pred_disp}' in `Checked<T, P>` cannot take an `inout` parameter"
                                    ),
                                    Some(*pred_span),
                                ));
                                return None;
                            }

                            let mut pred_alias_visiting = BTreeSet::new();
                            let Some(param_ty) = self.resolve_type_inner(
                                pre_fn.mod_id,
                                &pre_fn.params[0].ty,
                                &mut pred_alias_visiting,
                                visiting_preds,
                            ) else {
                                visiting_preds.remove(&pre_fn.id);
                                return None;
                            };
                            let mut ret_alias_visiting = BTreeSet::new();
                            let Some(ret_ty) = self.resolve_type_inner(
                                pre_fn.mod_id,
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
                                        "predicate '{pred_disp}' parameter has type `{param_ty}`, expected `{inner}` in `Checked<{inner}, {pred_disp}>`"
                                    ),
                                    Some(*pred_span),
                                ));
                                return None;
                            }
                            if ret_ty != ValType::Bool {
                                self.diags.push(Diagnostic::new(
                                    DiagCode::E0217InvalidCheckedType,
                                    format!(
                                        "predicate '{pred_disp}' in `Checked<T, P>` must return `Bool`, found `{ret_ty}`"
                                    ),
                                    Some(*pred_span),
                                ));
                                return None;
                            }

                            self.checked_pred_uses.push((
                                pre_fn.id,
                                pre_fn.canon_name.clone(),
                                *pred_span,
                            ));
                            return Some(ValType::Checked {
                                inner: Box::new(inner),
                                pred_id: pre_fn.id,
                                pred_name: pre_fn.canon_name,
                            });
                        }
                        _ => {}
                    }
                }

                let sym = self.resolve_type_sym(cur_mod, module_path, name, *span, true)?;
                self.check_no_type_args(name, args, *span)?;
                match sym {
                    TypeSym::TypeAlias(idx) => {
                        let canon = self.alias_ids[idx].clone();
                        self.resolve_alias(&canon, visiting, visiting_preds)
                    }
                    TypeSym::Struct(sid) => {
                        let canon = self.struct_canon_names[&sid].clone();
                        Some(ValType::Struct(sid, canon))
                    }
                    TypeSym::Enum(eid) => {
                        let canon = self.enum_canon_names[&eid].clone();
                        Some(ValType::Enum(eid, canon))
                    }
                }
            }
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

    fn collect_signatures(&mut self, tree: &ModuleTree<'_>) {
        for entry in &tree.items {
            let mod_id = entry.mod_id;
            let mod_path = self.modules[mod_id.0 as usize].path.clone();
            match entry.item {
                ItemAst::Mod(_)
                | ItemAst::Use(_)
                | ItemAst::TypeAlias(_)
                | ItemAst::Struct(_)
                | ItemAst::Enum(_) => {}
                ItemAst::Contract(c) => {
                    let canon = canon_symbol_name(&mod_path, &c.name);
                    if !self.register_top_name(&c.name, &canon, c.name_span) {
                        continue;
                    }
                    self.reject_inout_params(&c.params, "contract");
                    let Some(param_tys) = self.resolve_param_types(mod_id, &c.params) else {
                        continue;
                    };
                    let Some(ret_ty) = self.resolve_type_in_mod(mod_id, &c.ret_ty) else {
                        continue;
                    };
                    let Some(ValSym::Contract(cid)) = self.mod_bindings[mod_id.0 as usize]
                        .vals
                        .get(&c.name)
                        .map(|e| e.target)
                    else {
                        continue;
                    };
                    let sig = ContractSig {
                        id: cid,
                        name: canon,
                        raw_name: c.name.clone(),
                        version: c.version.clone(),
                        param_tys,
                        ret_ty,
                        spec_body_fn: None,
                    };
                    self.contract_sigs_by_id.insert(cid, sig);
                }
                ItemAst::Spec(s) => {
                    let canon = canon_symbol_name(&mod_path, &s.name);
                    if !self.register_top_name(&s.name, &canon, s.name_span) {
                        continue;
                    }
                    self.reject_inout_params(&s.params, "spec");
                    let Some(param_tys) = self.resolve_param_types(mod_id, &s.params) else {
                        continue;
                    };
                    let Some(ret_ty) = self.resolve_type_in_mod(mod_id, &s.ret_ty) else {
                        continue;
                    };
                    let Some(ValSym::Spec {
                        contract_id: cid,
                        fn_id: fid,
                    }) = self.mod_bindings[mod_id.0 as usize]
                        .vals
                        .get(&s.name)
                        .map(|e| e.target)
                    else {
                        continue;
                    };
                    let csig = ContractSig {
                        id: cid,
                        name: canon.clone(),
                        raw_name: s.name.clone(),
                        version: s.version.clone(),
                        param_tys: param_tys.clone(),
                        ret_ty: ret_ty.clone(),
                        spec_body_fn: Some(fid),
                    };
                    let fsig = FnSig {
                        id: fid,
                        canon_name: canon,
                        flavor: FnFlavor::Total,
                        param_modes: vec![ParamMode::In; param_tys.len()],
                        param_tys,
                        ret_ty,
                    };
                    self.contract_sigs_by_id.insert(cid, csig);
                    self.fn_sigs_by_id.insert(fid, fsig);
                }
                ItemAst::Function(f) => {
                    let canon = canon_symbol_name(&mod_path, &f.name);
                    if !self.register_top_name(&f.name, &canon, f.name_span) {
                        continue;
                    }
                    let Some(param_tys) = self.resolve_param_types(mod_id, &f.params) else {
                        continue;
                    };
                    let Some(ret_ty) = self.resolve_type_in_mod(mod_id, &f.ret_ty) else {
                        continue;
                    };
                    let param_modes = f.params.iter().map(|p| p.mode).collect();
                    let Some(ValSym::Fn(fid)) = self.mod_bindings[mod_id.0 as usize]
                        .vals
                        .get(&f.name)
                        .map(|e| e.target)
                    else {
                        continue;
                    };
                    self.fn_sigs_by_id.insert(
                        fid,
                        FnSig {
                            id: fid,
                            canon_name: canon,
                            flavor: f.flavor,
                            param_modes,
                            param_tys,
                            ret_ty,
                        },
                    );
                }
                ItemAst::Law(l) => {
                    let canon = canon_symbol_name(&mod_path, &l.name);
                    let _ = self.register_top_name(&l.name, &canon, l.name_span);
                    self.reject_inout_params(&l.params, "law");
                }
                ItemAst::Decision(d) => {
                    let canon = canon_symbol_name(&mod_path, &d.name);
                    let _ = self.register_top_name(&d.name, &canon, d.name_span);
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
        for fsig in self.fn_sigs_by_id.values() {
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

    fn resolve_param_types(&mut self, mod_id: ModId, params: &[ParamAst]) -> Option<Vec<ValType>> {
        let mut out = Vec::with_capacity(params.len());
        let mut ok = true;
        for p in params {
            if let Some(t) = self.resolve_type_in_mod(mod_id, &p.ty) {
                out.push(t);
            } else {
                ok = false;
            }
        }
        ok.then_some(out)
    }

    fn build_params(
        &mut self,
        mod_id: ModId,
        params: &[ParamAst],
    ) -> (Vec<TypedParam>, BTreeMap<String, LocalBinding>) {
        let mut out = Vec::new();
        let mut scope = BTreeMap::new();
        for p in params {
            let Some(ty) = self.resolve_type_in_mod(mod_id, &p.ty) else {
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

    fn check_bodies(&mut self, tree: &ModuleTree<'_>) {
        for entry in &tree.items {
            let mod_id = entry.mod_id;
            match entry.item {
                ItemAst::Mod(_)
                | ItemAst::Use(_)
                | ItemAst::TypeAlias(_)
                | ItemAst::Struct(_)
                | ItemAst::Enum(_) => {}
                ItemAst::Contract(c) => self.check_contract(mod_id, c),
                ItemAst::Spec(s) => self.check_spec(mod_id, s),
                ItemAst::Function(f) => self.check_function(mod_id, f),
                ItemAst::Law(l) => self.check_law(mod_id, l),
                ItemAst::Decision(d) => self.check_decision(mod_id, d),
            }
        }
    }

    fn check_contract(&mut self, mod_id: ModId, c: &ContractAst) {
        let Some(ValSym::Contract(cid)) = self.mod_bindings[mod_id.0 as usize]
            .vals
            .get(&c.name)
            .map(|e| e.target)
        else {
            return;
        };
        let Some(sig) = self.contract_sigs_by_id.get(&cid).cloned() else {
            return;
        };
        let (params, scope) = self.build_params(mod_id, &c.params);
        let ctx = CheckCtx {
            cur_mod: mod_id,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: false,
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
            name: sig.name,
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

    fn check_spec(&mut self, mod_id: ModId, s: &SpecAst) {
        let Some(ValSym::Spec {
            contract_id: cid, ..
        }) = self.mod_bindings[mod_id.0 as usize]
            .vals
            .get(&s.name)
            .map(|e| e.target)
        else {
            return;
        };
        let Some(csig) = self.contract_sigs_by_id.get(&cid).cloned() else {
            return;
        };
        let Some(body_fid) = csig.spec_body_fn else {
            return;
        };

        let (fn_params, fn_scope) = self.build_params(mod_id, &s.params);
        let req_ctx = CheckCtx {
            cur_mod: mod_id,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: false,
            old_ctx: OldContext::Disallowed,
        };
        let mut fn_requires = Vec::new();
        for req in &s.requires {
            if let Some(treq) = self.check_expr_expect(req, &fn_scope, req_ctx, &ValType::Bool) {
                fn_requires.push(treq);
            }
        }
        let body_ctx = CheckCtx {
            cur_mod: mod_id,
            ret_ty: Some(&csig.ret_ty),
            law_target: None,
            closure_depth: 0,
            in_guard: false,
            old_ctx: OldContext::Disallowed,
        };
        let Some(tbody) = self.check_expr_expect(&s.body, &fn_scope, body_ctx, &csig.ret_ty) else {
            return;
        };

        let body_fn_name = format!("{}$body", csig.name);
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

        let (c_params, c_scope) = self.build_params(mod_id, &s.params);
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
            name: csig.name,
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

    fn check_function(&mut self, mod_id: ModId, f: &FnAst) {
        let Some(ValSym::Fn(fid)) = self.mod_bindings[mod_id.0 as usize]
            .vals
            .get(&f.name)
            .map(|e| e.target)
        else {
            return;
        };
        let Some(fsig) = self.fn_sigs_by_id.get(&fid).cloned() else {
            return;
        };
        let (params, scope) = self.build_params(mod_id, &f.params);
        let has_inout = params.iter().any(|p| p.mode == ParamMode::InOut);

        let mut role = FnRole::Standalone;
        let mut via: Option<TypedViaClause> = None;
        if let Some(imp) = &f.implements {
            let before = self.diags.len();
            let csig = match self.resolve_val_sym(
                mod_id,
                &imp.contract_path,
                &imp.contract_name,
                imp.contract_span,
                false,
            ) {
                Some(
                    ValSym::Contract(cid)
                    | ValSym::Spec {
                        contract_id: cid, ..
                    },
                ) => self.contract_sigs_by_id.get(&cid).cloned(),
                _ => None,
            };
            let Some(csig) = csig else {
                if self.diags.len() == before {
                    let q = if imp.contract_path.is_empty() {
                        imp.contract_name.clone()
                    } else {
                        format!("{}::{}", imp.contract_path.join("::"), imp.contract_name)
                    };
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown contract '{q}' in `implements`"),
                        Some(imp.contract_span),
                    ));
                }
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
            cur_mod: mod_id,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: false,
            old_ctx: OldContext::Disallowed,
        };
        let mut requires = Vec::new();
        for req in &f.requires {
            if let Some(treq) = self.check_expr_expect(req, &req_scope, req_ctx, &ValType::Bool) {
                requires.push(treq);
            }
        }

        let body_ctx = CheckCtx {
            cur_mod: mod_id,
            ret_ty: Some(&fsig.ret_ty),
            law_target: None,
            closure_depth: 0,
            in_guard: false,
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
            name: fsig.canon_name,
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

    fn resolve_verify_target_fn(
        &mut self,
        mod_id: ModId,
        raw: &str,
        span: Span,
        role_label: &str,
    ) -> Result<FnSig, bool> {
        let parts: Vec<String> = raw.split("::").map(str::to_string).collect();
        let Some((fname, mpath)) = parts.split_last() else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0216InvalidVerifyAttr,
                format!("`@verify` {role_label} '{raw}' does not resolve to an existing function"),
                Some(span),
            ));
            return Err(false);
        };
        let before = self.diags.len();
        let sym = self.resolve_val_sym(mod_id, mpath, fname, span, false);
        match sym {
            Some(ValSym::Fn(fid) | ValSym::Spec { fn_id: fid, .. }) => {
                if let Some(sig) = self.fn_sigs_by_id.get(&fid).cloned() {
                    Ok(sig)
                } else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!(
                            "`@verify` {role_label} '{raw}' does not resolve to an existing function"
                        ),
                        Some(span),
                    ));
                    Err(false)
                }
            }
            _ => {
                if self.diags.len() == before {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0216InvalidVerifyAttr,
                        format!(
                            "`@verify` {role_label} '{raw}' does not resolve to an existing function"
                        ),
                        Some(span),
                    ));
                }
                Err(false)
            }
        }
    }

    fn check_verify_policies(&mut self, tree: &ModuleTree<'_>, sources: Option<&SourceMap>) {
        let mut references = BTreeMap::new();
        let fn_idx_by_id: BTreeMap<FnId, usize> = self
            .program
            .functions
            .iter()
            .enumerate()
            .map(|(idx, f)| (f.id, idx))
            .collect();

        for entry in &tree.items {
            let mod_id = entry.mod_id;
            let ItemAst::Function(f) = entry.item else {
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

            let Some(cand_fid) = self.mod_bindings[mod_id.0 as usize]
                .vals
                .get(&f.name)
                .and_then(|e| match e.target {
                    ValSym::Fn(fid) => Some(fid),
                    _ => None,
                })
            else {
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
            let witness_fid = match self.resolve_verify_target_fn(
                mod_id,
                witness_name,
                witness_span,
                "witness",
            ) {
                Err(_) => {
                    witness_ok = false;
                    None
                }
                Ok(wsig) => {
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
            let fallback_fid = match self.resolve_verify_target_fn(
                mod_id,
                fallback_name,
                fallback_span,
                "fallback",
            ) {
                Err(_) => {
                    fb_ok = false;
                    None
                }
                Ok(fbsig) => {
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
        let f_mod = self.pre_fns_by_id[&fsig.id].mod_id;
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
            cur_mod: f_mod,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: true,
            old_ctx: OldContext::ViaGuard(&old_lookup),
        };
        let body_ctx = CheckCtx {
            cur_mod: f_mod,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: false,
            old_ctx: OldContext::ViaBody,
        };

        let mut typed_arms = Vec::with_capacity(via_ast.arms.len());
        let mut arm_patterns: Vec<(TypedPattern, Span)> = Vec::with_capacity(via_ast.arms.len());
        for arm in &via_ast.arms {
            let mut arm_scope = via_base_scope.clone();
            let mut seen = BTreeSet::new();
            let Some(tpat) = self.check_pattern(
                f_mod,
                &arm.pattern,
                &fsig.ret_ty,
                0,
                &mut seen,
                &mut arm_scope,
            ) else {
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
            (TypedPattern::I64Lit(a, _), TypedPattern::I64Lit(b, _)) => a == b,
            (TypedPattern::U64Lit(a, _), TypedPattern::U64Lit(b, _)) => a == b,
            (TypedPattern::U32Lit(a, _), TypedPattern::U32Lit(b, _)) => a == b,
            (TypedPattern::U8Lit(a, _), TypedPattern::U8Lit(b, _)) => a == b,
            (TypedPattern::BytesLit(a, _), TypedPattern::BytesLit(b, _)) => a == b,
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

    fn check_law(&mut self, mod_id: ModId, l: &LawAst) {
        let before = self.diags.len();
        let csig = match self.resolve_val_sym(
            mod_id,
            &l.target_path,
            &l.target_contract,
            l.target_span,
            false,
        ) {
            Some(
                ValSym::Contract(cid)
                | ValSym::Spec {
                    contract_id: cid, ..
                },
            ) => self.contract_sigs_by_id.get(&cid).cloned(),
            _ => None,
        };
        let Some(csig) = csig else {
            if self.diags.len() == before {
                let q = if l.target_path.is_empty() {
                    l.target_contract.clone()
                } else {
                    format!("{}::{}", l.target_path.join("::"), l.target_contract)
                };
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown target contract '{q}' in law '{}'", l.name),
                    Some(l.target_span),
                ));
            }
            return;
        };
        self.check_version_compat(&csig, &l.target_version, l.target_span);
        let (params, scope) = self.build_params(mod_id, &l.params);
        let ctx = CheckCtx {
            cur_mod: mod_id,
            ret_ty: None,
            law_target: Some(csig.id),
            closure_depth: 0,
            in_guard: false,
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
        let canon = canon_symbol_name(&self.modules[mod_id.0 as usize].path, &l.name);
        self.program.laws.push(TypedLaw {
            id,
            name: canon,
            params,
            target_contract: csig.id,
            target_version: l.target_version.clone().or_else(|| csig.version.clone()),
            requires,
            body: tbody,
            span: l.span,
        });
    }

    fn check_decision(&mut self, mod_id: ModId, d: &DecisionAst) {
        let before = self.diags.len();
        let csig = match self.resolve_val_sym(
            mod_id,
            &d.target_path,
            &d.target_contract,
            d.target_span,
            false,
        ) {
            Some(
                ValSym::Contract(cid)
                | ValSym::Spec {
                    contract_id: cid, ..
                },
            ) => self.contract_sigs_by_id.get(&cid).cloned(),
            _ => None,
        };
        let Some(csig) = csig else {
            if self.diags.len() == before {
                let q = if d.target_path.is_empty() {
                    d.target_contract.clone()
                } else {
                    format!("{}::{}", d.target_path.join("::"), d.target_contract)
                };
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown target contract '{q}' in decision '{}'", d.name),
                    Some(d.target_span),
                ));
            }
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
            cur_mod: mod_id,
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
            in_guard: false,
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
        let canon = canon_symbol_name(&self.modules[mod_id.0 as usize].path, &d.name);
        self.program.decisions.push(TypedDecision {
            id,
            name: canon,
            target_contract: csig.id,
            target_version: d.target_version.clone().or_else(|| csig.version.clone()),
            inputs: typed_inputs,
            expect: texpect,
            rationale: d.rationale.clone(),
            span: d.span,
        });
    }

    fn enum_in_scope(&self, cur_mod: ModId, eid: EnumId) -> bool {
        self.mod_bindings[cur_mod.0 as usize]
            .types
            .values()
            .any(|entry| match entry.target {
                TypeSym::Enum(id) => id == eid,
                TypeSym::TypeAlias(idx) => {
                    let canon = &self.alias_ids[idx];
                    matches!(self.resolved_aliases.get(canon), Some(ValType::Enum(id, _)) if *id == eid)
                }
                TypeSym::Struct(_) => false,
            })
    }

    fn has_unqualified_variant_in_mod(
        &self,
        cur_mod: ModId,
        vname: &str,
        expected: Option<&ValType>,
    ) -> bool {
        if let Some(ValType::Enum(exp_eid, _)) = expected
            && self
                .enum_decls
                .get(exp_eid)
                .is_some_and(|ed| ed.variants.iter().any(|(vn, _)| vn == vname))
        {
            return true;
        }
        let Some(cands) = self.variant_index.get(vname) else {
            return false;
        };
        cands
            .iter()
            .any(|&(eid, _, decl_mod)| decl_mod == cur_mod || self.enum_in_scope(cur_mod, eid))
    }

    fn resolve_enum_variant(
        &mut self,
        cur_mod: ModId,
        qualifier: &[String],
        vname: &str,
        expected: Option<&ValType>,
        span: Span,
    ) -> Option<(EnumId, usize, Option<ValType>)> {
        if let Some((ename, mpath)) = qualifier.split_last() {
            let sym = self.resolve_type_sym(cur_mod, mpath, ename, span, true)?;
            let eid = match sym {
                TypeSym::Enum(eid) => eid,
                TypeSym::TypeAlias(idx) => {
                    let canon = self.alias_ids[idx].clone();
                    match self.resolved_aliases.get(&canon) {
                        Some(ValType::Enum(eid, _)) => *eid,
                        _ => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                format!("'{}' is not an enum", qualifier.join("::")),
                                Some(span),
                            ));
                            return None;
                        }
                    }
                }
                TypeSym::Struct(_) => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("'{}' is a struct, not an enum", qualifier.join("::")),
                        Some(span),
                    ));
                    return None;
                }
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
                    format!("enum '{}' has no variant '{vname}'", qualifier.join("::")),
                    Some(span),
                ));
                return None;
            };
            return Some((eid, idx, pty.clone()));
        }

        if let Some(ValType::Enum(exp_eid, _)) = expected
            && let Some(edecl) = self.enum_decls.get(exp_eid)
            && let Some((idx, (_, pty))) = edecl
                .variants
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == vname)
        {
            return Some((*exp_eid, idx, pty.clone()));
        }

        let candidates: Vec<(EnumId, usize)> = self
            .variant_index
            .get(vname)
            .map(|list| {
                list.iter()
                    .copied()
                    .filter(|&(eid, _, decl_mod)| {
                        decl_mod == cur_mod || self.enum_in_scope(cur_mod, eid)
                    })
                    .map(|(eid, idx, _)| (eid, idx))
                    .collect()
            })
            .unwrap_or_default();
        if candidates.len() == 1 {
            let (eid, idx) = candidates[0];
            let pty = self.enum_decls[&eid].variants[idx].1.clone();
            Some((eid, idx, pty))
        } else if candidates.len() > 1 {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("ambiguous unqualified enum variant '{vname}'; qualify as `Enum::{vname}`"),
                Some(span),
            ));
            None
        } else {
            self.diags.push(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown enum variant '{vname}'"),
                Some(span),
            ));
            None
        }
    }

    fn check_pattern(
        &mut self,
        cur_mod: ModId,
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
                ValType::I64 => {
                    let Some(i) = n.to_i64() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer pattern '{n}' out of `i64` range"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedPattern::I64Lit(i, *span))
                }
                ValType::U64 => {
                    if n.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "negative integer pattern cannot match `u64`",
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = n.to_u64() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer pattern '{n}' exceeds `u64::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedPattern::U64Lit(u, *span))
                }
                ValType::U32 => {
                    if n.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "negative integer pattern cannot match `u32`",
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = n.to_u32() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer pattern '{n}' exceeds `u32::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedPattern::U32Lit(u, *span))
                }
                ValType::U8 => {
                    if n.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "negative integer pattern cannot match `u8`",
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = n.to_u8() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer pattern '{n}' exceeds `u8::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedPattern::U8Lit(u, *span))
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
            PatternAst::I64Lit(i, span) => {
                if *expected_ty != ValType::I64 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`i64` pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::I64Lit(*i, *span))
            }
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
            PatternAst::U32Lit(u, span) => {
                if *expected_ty != ValType::U32 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`u32` pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::U32Lit(*u, *span))
            }
            PatternAst::U8Lit(u, span) => {
                if *expected_ty != ValType::U8 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`u8` pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::U8Lit(*u, *span))
            }
            PatternAst::BytesLit(b, span) => {
                if *expected_ty != ValType::Bytes {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`Bytes` pattern cannot match type {expected_ty}"),
                        Some(*span),
                    ));
                    return None;
                }
                Some(TypedPattern::BytesLit(b.clone(), *span))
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
                    tsubs.push(self.check_pattern(
                        cur_mod,
                        sp,
                        et,
                        closure_depth,
                        seen_names,
                        scope_out,
                    )?);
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
                if (qualifier.as_slice() == ["Option"] || qualifier.is_empty())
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
                            cur_mod,
                            sub,
                            inner_ty,
                            closure_depth,
                            seen_names,
                            scope_out,
                        )?;
                        return Some(TypedPattern::OptionSome(Box::new(tsub), *span));
                    }
                }

                // 2. Built-in synthetic `Result::Ok` / `Result::Err`
                if qualifier.as_slice() == ["Result"]
                    || (qualifier.is_empty()
                        && (name == "Ok" || name == "Err")
                        && self.as_result_enum(expected_ty).is_some())
                {
                    if name != "Ok" && name != "Err" {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0202UnknownSymbol,
                            format!("`Result` has no variant '{name}'; expected `Ok` or `Err`"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some((res_eid, ok_ty, err_ty)) = self.as_result_enum(expected_ty) else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("`Result::{name}` pattern requires `Result<_, _>`, got {expected_ty}"),
                            Some(*span),
                        ));
                        return None;
                    };
                    let (vidx, pty) = if name == "Ok" {
                        (0, ok_ty)
                    } else {
                        (1, err_ty)
                    };
                    let Some(sub) = payload else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`Result::{name}(...)` requires a payload pattern"),
                            Some(*span),
                        ));
                        return None;
                    };
                    let tsub = self.check_pattern(
                        cur_mod,
                        sub,
                        &pty,
                        closure_depth,
                        seen_names,
                        scope_out,
                    )?;
                    return Some(TypedPattern::EnumVariant {
                        enum_id: res_eid,
                        variant_idx: vidx,
                        payload: Some(Box::new(tsub)),
                        span: *span,
                    });
                }

                // 3. Enum variant pattern (qualified, payload-carrying, or matching an Enum scrutinee's unit variant!)
                if !qualifier.is_empty()
                    || payload.is_some()
                    || (matches!(expected_ty, ValType::Enum(eid, _) if self.enum_decls[eid].variants.iter().any(|(vn, _)| vn == name)))
                {
                    let (eid, vidx, exp_pty) = self.resolve_enum_variant(
                        cur_mod,
                        qualifier,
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
                                cur_mod,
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
            ValType::Bytes => Some(ValType::U8),
            ValType::Map(k, v) => Some(ValType::Tuple(vec![(**k).clone(), (**v).clone()])),
            other => {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    format!(
                        "cannot iterate over type '{other}'; expected `List<T>`, `Bytes`, or `Map<K, V>`"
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
            ExprAst::IntLit { value, span } => match expected {
                Some(ValType::I64) => {
                    let Some(i) = value.to_i64() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer '{value}' out of `i64` range"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::I64Lit(i),
                        ty: Some(ValType::I64),
                        diverges: false,
                        span: *span,
                    })
                }
                Some(ValType::U64) => {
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
                }
                Some(ValType::U32) => {
                    if value.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("negative integer '{value}' out of `u32` range"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = value.to_u32() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer '{value}' exceeds `u32::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::U32Lit(u),
                        ty: Some(ValType::U32),
                        diverges: false,
                        span: *span,
                    })
                }
                Some(ValType::U8) => {
                    if value.is_negative() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("negative integer '{value}' out of `u8` range"),
                            Some(*span),
                        ));
                        return None;
                    }
                    let Some(u) = value.to_u8() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("integer '{value}' exceeds `u8::MAX`"),
                            Some(*span),
                        ));
                        return None;
                    };
                    Some(TypedExpr {
                        kind: TypedExprKind::U8Lit(u),
                        ty: Some(ValType::U8),
                        diverges: false,
                        span: *span,
                    })
                }
                _ => Some(TypedExpr {
                    kind: TypedExprKind::IntLit(value.clone()),
                    ty: Some(ValType::Int),
                    diverges: false,
                    span: *span,
                }),
            },
            ExprAst::I64Lit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::I64Lit(*value),
                ty: Some(ValType::I64),
                diverges: false,
                span: *span,
            }),
            ExprAst::U64Lit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::U64Lit(*value),
                ty: Some(ValType::U64),
                diverges: false,
                span: *span,
            }),
            ExprAst::U32Lit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::U32Lit(*value),
                ty: Some(ValType::U32),
                diverges: false,
                span: *span,
            }),
            ExprAst::U8Lit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::U8Lit(*value),
                ty: Some(ValType::U8),
                diverges: false,
                span: *span,
            }),
            ExprAst::BytesLit { value, span } => Some(TypedExpr {
                kind: TypedExprKind::BytesLit(value.clone()),
                ty: Some(ValType::Bytes),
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
                if (name == "Ok" || name == "Err")
                    && expected.and_then(|e| self.as_result_enum(e)).is_some()
                {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0204ArityMismatch,
                        format!("variant 'Result::{name}' requires a payload argument"),
                        Some(*span),
                    ));
                    return None;
                }
                if self.has_unqualified_variant_in_mod(ctx.cur_mod, name, expected) {
                    let (eid, vidx, pty) =
                        self.resolve_enum_variant(ctx.cur_mod, &[], name, expected, *span)?;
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
                if qualifier.as_slice() == ["Checked"] {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0217InvalidCheckedType,
                        format!(
                            "`Checked::{name}` is not a unit value; use `Checked::check(x)` or `Checked::from_proved(x)`"
                        ),
                        Some(*span),
                    ));
                    return None;
                }
                if let Some((q_name, q_mpath)) = qualifier.split_last() {
                    let before = self.diags.len();
                    let alias_probe =
                        self.resolve_type_sym(ctx.cur_mod, q_mpath, q_name, *span, false);
                    if self.diags.len() > before {
                        return None;
                    }
                    if let Some(TypeSym::TypeAlias(idx)) = alias_probe
                        && matches!(
                            self.resolved_aliases.get(&self.alias_ids[idx]),
                            Some(ValType::Checked { .. })
                        )
                    {
                        let q_disp = qualifier.join("::");
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0217InvalidCheckedType,
                            format!(
                                "`{q_disp}::{name}` is not a unit value; use `{q_disp}::check(x)` or `{q_disp}::from_proved(x)`"
                            ),
                            Some(*span),
                        ));
                        return None;
                    }
                }
                if qualifier.as_slice() == ["Option"] && name == "None" {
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
                if qualifier.as_slice() == ["Result"] && (name == "Ok" || name == "Err") {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0204ArityMismatch,
                        format!("variant 'Result::{name}' requires a payload argument"),
                        Some(*span),
                    ));
                    return None;
                }
                let (eid, vidx, pty) =
                    self.resolve_enum_variant(ctx.cur_mod, qualifier, name, expected, *span)?;
                if pty.is_some() {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0204ArityMismatch,
                        format!(
                            "variant '{}::{name}' requires a payload argument",
                            qualifier.join("::")
                        ),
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
                qualifier, type_args, name, *name_span, args, *span, scope, ctx, expected,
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
                module_path,
                type_name,
                type_span,
                entries,
                span,
            } => self.check_brace_init(
                module_path,
                type_name,
                *type_span,
                entries,
                *span,
                scope,
                ctx,
                expected,
            ),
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
                let tpat = self.check_pattern(
                    ctx.cur_mod,
                    pattern,
                    &elem_ty,
                    inner_depth,
                    &mut seen,
                    &mut q_scope,
                )?;
                if !self.is_irrefutable(&tpat) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "quantifier binder pattern must be irrefutable (variable, `_`, or tuple)",
                        Some(pattern.span()),
                    ));
                    return None;
                }
                let inner_ctx = CheckCtx {
                    cur_mod: ctx.cur_mod,
                    ret_ty: None,
                    law_target: ctx.law_target,
                    closure_depth: inner_depth,
                    in_guard: false,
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
                    if let Some(t @ (ValType::U64 | ValType::U32 | ValType::U8)) = expected {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("unary '-' cannot produce `{t}`"),
                            Some(*span),
                        ));
                        return None;
                    }
                    if expected == Some(&ValType::I64)
                        && let ExprAst::IntLit { value, .. } = inner.as_ref()
                    {
                        let neg = -value.clone();
                        let Some(i) = neg.to_i64() else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0203TypeMismatch,
                                format!("integer '{neg}' out of `i64` range"),
                                Some(*span),
                            ));
                            return None;
                        };
                        return Some(TypedExpr {
                            kind: TypedExprKind::I64Lit(i),
                            ty: Some(ValType::I64),
                            diverges: false,
                            span: *span,
                        });
                    }
                    let hint = match expected {
                        Some(ValType::I64) => Some(&ValType::I64),
                        Some(ValType::Int) => Some(&ValType::Int),
                        _ => None,
                    };
                    let ti = self.check_expr(inner, scope, ctx, hint)?;
                    let Some(ity) = ti.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "unary '-' operand produces no value",
                            Some(inner.span()),
                        ));
                        return None;
                    };
                    if !matches!(ity, ValType::Int | ValType::I64) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("unary '-' requires `Int` or `i64`, found `{ity}`"),
                            Some(*span),
                        ));
                        return None;
                    }
                    Some(TypedExpr {
                        kind: TypedExprKind::Unary {
                            op: *op,
                            expr: Box::new(ti),
                        },
                        ty: Some(ity),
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
                    let hint = expected.filter(|t| Self::is_numeric_ty(t));
                    let tl = self.check_expr(lhs, scope, ctx, hint)?;
                    let Some(lt) = tl.ty.clone() else {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            "arithmetic operand must produce a value",
                            Some(lhs.span()),
                        ));
                        return None;
                    };
                    if !Self::is_numeric_ty(&lt) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!(
                                "arithmetic requires `Int`, `i64`, `u64`, `u32`, or `u8` operands, got {lt}"
                            ),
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
                    if !Self::is_numeric_ty(&lt) {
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
                        ctx.cur_mod,
                        &arm.pattern,
                        &scrut_ty,
                        ctx.closure_depth,
                        &mut seen,
                        &mut arm_scope,
                    )?;
                    let tguard = match &arm.guard {
                        Some(g) => {
                            let guard_ctx = CheckCtx {
                                in_guard: true,
                                ..ctx
                            };
                            Some(self.check_expr_expect(
                                g,
                                &arm_scope,
                                guard_ctx,
                                &ValType::Bool,
                            )?)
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
            ExprAst::Try { expr, span } => {
                if ctx.in_guard {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "`?` is not allowed inside a `match` or `via` guard",
                        Some(*span),
                    ));
                    return None;
                }
                if ctx.closure_depth > 0 {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "`?` is not allowed inside a closure or quantifier",
                        Some(*span),
                    ));
                    return None;
                }
                let Some(ret_ty) = ctx.ret_ty else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0103UnsupportedSyntax,
                        "`?` is only allowed inside a function or `spec` body",
                        Some(*span),
                    ));
                    return None;
                };
                let Some((ret_res_eid, _, ret_err_ty)) = self.as_result_enum(ret_ty) else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!(
                            "`?` operator requires enclosing function to return `Result<_, _>`, found `{ret_ty}`"
                        ),
                        Some(*span),
                    ));
                    return None;
                };
                let inner_hint = expected.map(|exp_ok| {
                    let hint_eid =
                        self.intern_result_enum(exp_ok.clone(), ret_err_ty.clone(), *span);
                    let ename = self.enum_canon_names[&hint_eid].clone();
                    ValType::Enum(hint_eid, ename)
                });
                let te = self.check_expr(expr, scope, ctx, inner_hint.as_ref())?;
                let Some(op_ty) = te.ty.clone() else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        "`?` operand produces no value",
                        Some(expr.span()),
                    ));
                    return None;
                };
                let Some((op_eid, op_ok_ty, op_err_ty)) = self.as_result_enum(&op_ty) else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!("`?` operator requires a `Result<T, E>` operand, found `{op_ty}`"),
                        Some(expr.span()),
                    ));
                    return None;
                };
                if op_err_ty != ret_err_ty {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0203TypeMismatch,
                        format!(
                            "`?` error type `{op_err_ty}` does not match enclosing function error type `{ret_err_ty}`"
                        ),
                        Some(*span),
                    ));
                    return None;
                }

                let ok_local = self.alloc_local();
                let err_local = self.alloc_local();
                let ok_name = format!("__try_ok_{}", ok_local.0);
                let err_name = format!("__try_err_{}", err_local.0);
                let ret_enum_name = self.enum_canon_names[&ret_res_eid].clone();
                let arm_ok = TypedMatchArm {
                    pattern: TypedPattern::EnumVariant {
                        enum_id: op_eid,
                        variant_idx: 0,
                        payload: Some(Box::new(TypedPattern::Bind {
                            id: ok_local,
                            name: ok_name.clone(),
                            ty: op_ok_ty.clone(),
                            span: *span,
                        })),
                        span: *span,
                    },
                    guard: None,
                    body: TypedExpr {
                        kind: TypedExprKind::Local {
                            id: ok_local,
                            name: ok_name,
                        },
                        ty: Some(op_ok_ty.clone()),
                        diverges: false,
                        span: *span,
                    },
                    span: *span,
                };
                let arm_err = TypedMatchArm {
                    pattern: TypedPattern::EnumVariant {
                        enum_id: op_eid,
                        variant_idx: 1,
                        payload: Some(Box::new(TypedPattern::Bind {
                            id: err_local,
                            name: err_name.clone(),
                            ty: op_err_ty,
                            span: *span,
                        })),
                        span: *span,
                    },
                    guard: None,
                    body: TypedExpr {
                        kind: TypedExprKind::Return {
                            value: Box::new(TypedExpr {
                                kind: TypedExprKind::EnumLit {
                                    id: ret_res_eid,
                                    variant_idx: 1,
                                    payload: Some(Box::new(TypedExpr {
                                        kind: TypedExprKind::Local {
                                            id: err_local,
                                            name: err_name,
                                        },
                                        ty: Some(ret_err_ty),
                                        diverges: false,
                                        span: *span,
                                    })),
                                },
                                ty: Some(ValType::Enum(ret_res_eid, ret_enum_name)),
                                diverges: false,
                                span: *span,
                            }),
                        },
                        ty: Some(ret_ty.clone()),
                        diverges: true,
                        span: *span,
                    },
                    span: *span,
                };
                Some(TypedExpr {
                    kind: TypedExprKind::Match {
                        scrutinee: Box::new(te),
                        arms: vec![arm_ok, arm_err],
                    },
                    ty: Some(op_ok_ty),
                    diverges: false,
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
                        Some(t) => Some(self.resolve_type_in_mod(ctx.cur_mod, t)?),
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
                        ctx.cur_mod,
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
        qualifier: &[String],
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
        if qualifier == ["Checked"] {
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
                    module_path: Vec::new(),
                    name: "Checked".to_string(),
                    args: type_args.to_vec(),
                    span,
                };
                let ValType::Checked {
                    inner,
                    pred_id,
                    pred_name,
                } = self.resolve_type_in_mod(ctx.cur_mod, &synth)?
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

        if let Some((q_name, q_mpath)) = qualifier.split_last() {
            let before = self.diags.len();
            let alias_probe = self.resolve_type_sym(ctx.cur_mod, q_mpath, q_name, span, false);
            if self.diags.len() > before {
                return None;
            }
            if let Some(TypeSym::TypeAlias(idx)) = alias_probe
                && let Some(ValType::Checked {
                    inner,
                    pred_id,
                    pred_name,
                }) = self.resolved_aliases.get(&self.alias_ids[idx]).cloned()
            {
                let q = qualifier.join("::");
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
        }

        if !type_args.is_empty() {
            let q_disp = if qualifier.is_empty() {
                name.to_string()
            } else {
                format!("{}::{name}", qualifier.join("::"))
            };
            self.diags.push(Diagnostic::new(
                DiagCode::E0204ArityMismatch,
                format!("'{q_disp}' does not accept turbofish type arguments"),
                Some(span),
            ));
            return None;
        }

        // 1. Built-in `Bytes::empty()` / `Bytes::from_list(xs)` and explicit integer casts
        if qualifier == ["Bytes"] {
            if !reject_inout_args(&mut self.diags, "Bytes constructor") {
                return None;
            }
            match name {
                "empty" => {
                    if !args.is_empty() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`Bytes::empty` expects 0 arguments, got {}", args.len()),
                            Some(span),
                        ));
                        return None;
                    }
                    return Some(TypedExpr {
                        kind: TypedExprKind::BytesLit(Vec::new()),
                        ty: Some(ValType::Bytes),
                        diverges: false,
                        span,
                    });
                }
                "from_list" => {
                    if args.len() != 1 {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!("`Bytes::from_list` expects 1 argument, got {}", args.len()),
                            Some(span),
                        ));
                        return None;
                    }
                    let u8_list_ty = ValType::List(Box::new(ValType::U8));
                    let tx = self.check_expr_expect(&args[0].expr, scope, ctx, &u8_list_ty)?;
                    return Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesFromList(
                            Box::new(tx),
                        )),
                        ty: Some(ValType::Bytes),
                        diverges: false,
                        span,
                    });
                }
                other => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!(
                            "unknown associated function `Bytes::{other}`; expected `Bytes::empty` or `Bytes::from_list`"
                        ),
                        Some(name_span),
                    ));
                    return None;
                }
            }
        }

        if let [ns] = qualifier
            && (matches!(ns.as_str(), "Int" | "i64" | "u64" | "u32" | "u8")
                || (ns == "int"
                    && Self::lookup_int_cast_spec(ns, name).is_some()
                    && !self.mod_bindings[ctx.cur_mod.0 as usize]
                        .mods
                        .contains_key("int")))
        {
            let Some((from_ty, to_ty, checked)) = Self::lookup_int_cast_spec(ns, name) else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown integer conversion `{ns}::{name}`"),
                    Some(name_span),
                ));
                return None;
            };
            if !reject_inout_args(&mut self.diags, "integer conversion") {
                return None;
            }
            if args.len() != 1 {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("`{ns}::{name}` expects 1 argument, got {}", args.len()),
                    Some(span),
                ));
                return None;
            }
            let te = self.check_expr_expect(&args[0].expr, scope, ctx, &from_ty)?;
            let out_ty = if checked {
                ValType::Option(Box::new(to_ty.clone()))
            } else {
                to_ty.clone()
            };
            return Some(TypedExpr {
                kind: TypedExprKind::IntCast {
                    expr: Box::new(te),
                    from_ty,
                    to_ty,
                    checked,
                },
                ty: Some(out_ty),
                diverges: false,
                span,
            });
        }

        // 1a. Built-in `Some(v)` / `Option::Some(v)`
        if (qualifier == ["Option"] || qualifier.is_empty()) && name == "Some" {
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

        // 1b. Built-in `Result::Ok(v)` / `Result::Err(e)` or unqualified `Ok(v)` / `Err(e)`
        let has_local_val = qualifier.is_empty()
            && self.mod_bindings[ctx.cur_mod.0 as usize]
                .vals
                .contains_key(name);
        if qualifier == ["Result"]
            || (!has_local_val
                && qualifier.is_empty()
                && (name == "Ok" || name == "Err")
                && expected.and_then(|e| self.as_result_enum(e)).is_some())
        {
            if name != "Ok" && name != "Err" {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!(
                        "`Result` has no constructor '{name}'; expected `Result::Ok` or `Result::Err`"
                    ),
                    Some(name_span),
                ));
                return None;
            }
            if !reject_inout_args(&mut self.diags, "Result constructor") {
                return None;
            }
            if args.len() != 1 {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0204ArityMismatch,
                    format!("`Result::{name}` expects 1 argument, got {}", args.len()),
                    Some(span),
                ));
                return None;
            }
            let Some((res_eid, ok_ty, err_ty)) = expected.and_then(|e| self.as_result_enum(e))
            else {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0203TypeMismatch,
                    format!(
                        "cannot infer `Result<T, E>` type for `Result::{name}(...)`; add a type annotation"
                    ),
                    Some(span),
                ));
                return None;
            };
            let (vidx, payload_ty) = if name == "Ok" {
                (0, ok_ty)
            } else {
                (1, err_ty)
            };
            let tpayload = self.check_expr_expect(&args[0].expr, scope, ctx, &payload_ty)?;
            let ename = self.enum_canon_names[&res_eid].clone();
            return Some(TypedExpr {
                kind: TypedExprKind::EnumLit {
                    id: res_eid,
                    variant_idx: vidx,
                    payload: Some(Box::new(tpayload)),
                },
                ty: Some(ValType::Enum(res_eid, ename)),
                diverges: false,
                span,
            });
        }

        // 2. Qualified enum payload constructor or module-qualified symbol, vs unqualified lookup
        let is_enum_ctor = if let Some((q_last, q_prefix)) = qualifier.split_last() {
            let before = self.diags.len();
            let type_probe = self.resolve_type_sym(ctx.cur_mod, q_prefix, q_last, span, false);
            if self.diags.len() > before {
                return None;
            }
            match type_probe {
                Some(TypeSym::Enum(_)) => true,
                Some(TypeSym::TypeAlias(idx)) => matches!(
                    self.resolved_aliases.get(&self.alias_ids[idx]),
                    Some(ValType::Enum(_, _))
                ),
                _ => false,
            }
        } else {
            !has_local_val && self.has_unqualified_variant_in_mod(ctx.cur_mod, name, expected)
        };

        if is_enum_ctor {
            if !reject_inout_args(&mut self.diags, "variant constructor") {
                return None;
            }
            let (eid, vidx, pty) =
                self.resolve_enum_variant(ctx.cur_mod, qualifier, name, expected, name_span)?;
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

        let before = self.diags.len();
        let val_sym = if qualifier.is_empty() {
            self.resolve_val_sym(ctx.cur_mod, &[], name, name_span, false)
        } else {
            self.resolve_val_sym(ctx.cur_mod, qualifier, name, name_span, true)
        };
        let Some(val_sym) = val_sym else {
            if self.diags.len() == before {
                self.diags.push(Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!("unknown function or variant '{name}'"),
                    Some(name_span),
                ));
            }
            return None;
        };

        // 3. Target contract call inside `law ... for C` (or abstract contract error)
        let event_id = self.alloc_call_event();
        let resolved_fid = match val_sym {
            ValSym::Contract(cid) => {
                let csig = self.contract_sigs_by_id[&cid].clone();
                if ctx.law_target == Some(cid) {
                    if !reject_inout_args(&mut self.diags, "contract call") {
                        return None;
                    }
                    if args.len() != csig.param_tys.len() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!(
                                "contract '{}' expects {} arguments, got {}",
                                csig.name,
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
                            callee_name: csig.name,
                            args: targs,
                        },
                        ty: Some(csig.ret_ty),
                        diverges: false,
                        span,
                    });
                }
                self.diags.push(Diagnostic::new(
                    DiagCode::E0205AbstractContractCall,
                    format!(
                        "abstract contract '{}' has no executable body and can only be called inside `law ... for {}`",
                        csig.name, csig.raw_name
                    ),
                    Some(name_span),
                ));
                return None;
            }
            ValSym::Spec {
                contract_id: cid,
                fn_id: fid,
            } => {
                if ctx.law_target == Some(cid) {
                    let csig = self.contract_sigs_by_id[&cid].clone();
                    if !reject_inout_args(&mut self.diags, "contract call") {
                        return None;
                    }
                    if args.len() != csig.param_tys.len() {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0204ArityMismatch,
                            format!(
                                "contract '{}' expects {} arguments, got {}",
                                csig.name,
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
                            callee_name: csig.name,
                            args: targs,
                        },
                        ty: Some(csig.ret_ty),
                        diverges: false,
                        span,
                    });
                }
                fid
            }
            ValSym::Fn(fid) => fid,
        };

        // 4. Function call (with `inout` mode & exclusivity/no-aliasing checks)
        let fsig = self.fn_sigs_by_id[&resolved_fid].clone();
        {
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
                    callee_name: fsig.canon_name,
                    args: targs,
                },
                ty: Some(fsig.ret_ty),
                diverges: false,
                span,
            })
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_brace_init(
        &mut self,
        module_path: &[String],
        type_name: &str,
        type_span: Span,
        entries: &[(ExprAst, ExprAst)],
        span: Span,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: Option<&ValType>,
    ) -> Option<TypedExpr> {
        let disp_name = if module_path.is_empty() {
            type_name.to_string()
        } else {
            format!("{}::{type_name}", module_path.join("::"))
        };
        if module_path.is_empty() && type_name == "Checked" {
            self.diags.push(Diagnostic::new(
                DiagCode::E0217InvalidCheckedType,
                "cannot construct `Checked` with brace literal; use `Checked::check(...)` or `Checked::from_proved(...)`"
                    .to_string(),
                Some(span),
            ));
            return None;
        }

        let mut struct_id_opt: Option<StructId> = None;
        let mut resolved_map_kv: Option<(ValType, ValType)> = None;

        if module_path.is_empty() && type_name == "Map" {
            resolved_map_kv = if let Some(ValType::Map(k, v)) = expected {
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
            };
        } else {
            let sym =
                self.resolve_type_sym(ctx.cur_mod, module_path, type_name, type_span, true)?;
            match sym {
                TypeSym::Struct(sid) => {
                    struct_id_opt = Some(sid);
                }
                TypeSym::TypeAlias(idx) => {
                    let canon = self.alias_ids[idx].clone();
                    match self.resolved_aliases.get(&canon).cloned() {
                        Some(ValType::Checked { .. }) => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0217InvalidCheckedType,
                                format!(
                                    "cannot construct `{disp_name}` with brace literal; use `{disp_name}::check(...)` or `{disp_name}::from_proved(...)`"
                                ),
                                Some(span),
                            ));
                            return None;
                        }
                        Some(ValType::Struct(sid, _)) => {
                            struct_id_opt = Some(sid);
                        }
                        Some(ValType::Map(k, v)) => {
                            resolved_map_kv = Some((*k, *v));
                        }
                        _ => {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0202UnknownSymbol,
                                format!("'{disp_name}' is not a struct or Map type alias"),
                                Some(type_span),
                            ));
                            return None;
                        }
                    }
                }
                TypeSym::Enum(_) => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("enum '{disp_name}' cannot be constructed with brace literal"),
                        Some(type_span),
                    ));
                    return None;
                }
            }
        }

        // Case 1: `StructName { field: val, ... }` (or alias to a struct)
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
                        format!("expected field identifier in struct '{disp_name}' initializer"),
                        Some(kexpr.span()),
                    ));
                    return None;
                };
                let Some((_, fty)) = sdecl.fields.iter().find(|(n, _)| n == fname) else {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("struct '{disp_name}' has no field '{fname}'"),
                        Some(*fspan),
                    ));
                    return None;
                };
                if provided.contains_key(fname) {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0201DuplicateSymbol,
                        format!("duplicate field '{fname}' in struct '{disp_name}' initializer"),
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
                        "missing field(s) [{}] in struct '{disp_name}' initializer",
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
        let (kty, vty) = resolved_map_kv?;
        if !Self::is_valid_map_key_ty(&kty) {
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
            ValType::Bytes => match method {
                "len" => {
                    self.expect_method_arity("Bytes::len", args, 0, span)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesLen(Box::new(
                            trecv,
                        ))),
                        ty: Some(ValType::Int),
                        diverges: false,
                        span,
                    })
                }
                "is_empty" => {
                    self.expect_method_arity("Bytes::is_empty", args, 0, span)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesIsEmpty(Box::new(
                            trecv,
                        ))),
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span,
                    })
                }
                "get" => {
                    self.expect_method_arity("Bytes::get", args, 1, span)?;
                    let ti = self.check_expr_expect(&args[0], scope, ctx, &ValType::Int)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesGet {
                            bytes: Box::new(trecv),
                            index: Box::new(ti),
                        }),
                        ty: Some(ValType::Option(Box::new(ValType::U8))),
                        diverges: false,
                        span,
                    })
                }
                "slice" => {
                    self.expect_method_arity("Bytes::slice", args, 2, span)?;
                    let ts = self.check_expr_expect(&args[0], scope, ctx, &ValType::Int)?;
                    let te = self.check_expr_expect(&args[1], scope, ctx, &ValType::Int)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesSlice {
                            bytes: Box::new(trecv),
                            start: Box::new(ts),
                            end: Box::new(te),
                        }),
                        ty: Some(ValType::Option(Box::new(ValType::Bytes))),
                        diverges: false,
                        span,
                    })
                }
                "to_list" => {
                    self.expect_method_arity("Bytes::to_list", args, 0, span)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::ContainerOp(TypedContainerOp::BytesToList(Box::new(
                            trecv,
                        ))),
                        ty: Some(ValType::List(Box::new(ValType::U8))),
                        diverges: false,
                        span,
                    })
                }
                "eq" => {
                    self.expect_method_arity("Bytes::eq", args, 1, span)?;
                    let to = self.check_expr_expect(&args[0], scope, ctx, &ValType::Bytes)?;
                    Some(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(trecv),
                            rhs: Box::new(to),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span,
                    })
                }
                other => {
                    self.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!("unknown method '{other}' on `Bytes`"),
                        Some(method_span),
                    ));
                    None
                }
            },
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
            cur_mod: ctx.cur_mod,
            ret_ty: None,
            law_target: ctx.law_target,
            closure_depth: inner_depth,
            in_guard: false,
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
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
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
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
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
        | TypedExprKind::IntCast { expr: inner, .. }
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
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => find_any_local_in_expr(a, targets),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                find_any_local_in_expr(a, targets).or_else(|| find_any_local_in_expr(b, targets))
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
            } => find_any_local_in_expr(a, targets)
                .or_else(|| find_any_local_in_expr(b, targets))
                .or_else(|| find_any_local_in_expr(c, targets)),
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
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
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
        | TypedExprKind::IntCast { expr: inner, .. }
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
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => find_inout_call_in_expr(a),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                find_inout_call_in_expr(a).or_else(|| find_inout_call_in_expr(b))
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
            } => find_inout_call_in_expr(a)
                .or_else(|| find_inout_call_in_expr(b))
                .or_else(|| find_inout_call_in_expr(c)),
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

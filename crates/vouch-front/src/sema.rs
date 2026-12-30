use std::collections::{BTreeMap, BTreeSet};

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
    pub name: String,
    pub ty: ValType,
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
        args: Vec<TypedExpr>,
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
    closure_depth: u32,
}

#[derive(Debug, Clone, Copy)]
struct CheckCtx<'a> {
    ret_ty: Option<&'a ValType>,
    law_target: Option<ContractId>,
    closure_depth: u32,
}

pub fn resolve_and_typecheck(files: &[FileAst]) -> Result<TypedProgram, Vec<Diagnostic>> {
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

    fn register_type_name(&mut self, name: &str, span: Span) -> bool {
        if matches!(
            name,
            "Int" | "Bool" | "bool" | "u64" | "List" | "Map" | "Option"
        ) {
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

        // Pass 1b: resolve all type aliases with cycle detection.
        let alias_names: Vec<String> = self.raw_aliases.keys().cloned().collect();
        for name in alias_names {
            let mut visiting = BTreeSet::new();
            let _ = self.resolve_alias(&name, &mut visiting);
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

    fn resolve_alias(&mut self, name: &str, visiting: &mut BTreeSet<String>) -> Option<ValType> {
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
        let resolved = self.resolve_type_inner(&target, visiting)?;
        visiting.remove(name);
        self.resolved_aliases
            .insert(name.to_string(), resolved.clone());
        Some(resolved)
    }

    fn resolve_type(&mut self, ty: &TypeAst) -> Option<ValType> {
        let mut visiting = BTreeSet::new();
        self.resolve_type_inner(ty, &mut visiting)
    }

    fn resolve_type_inner(
        &mut self,
        ty: &TypeAst,
        visiting: &mut BTreeSet<String>,
    ) -> Option<ValType> {
        match ty {
            TypeAst::Tuple { elems, .. } => {
                let mut ts = Vec::with_capacity(elems.len());
                for e in elems {
                    ts.push(self.resolve_type_inner(e, visiting)?);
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
                    let inner = self.resolve_type_inner(&args[0], visiting)?;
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
                    let inner = self.resolve_type_inner(&args[0], visiting)?;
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
                    let k = self.resolve_type_inner(&args[0], visiting)?;
                    if !matches!(k, ValType::U64 | ValType::Int | ValType::Bool) {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0203TypeMismatch,
                            format!("invalid Map key type '{k}'; S0/K0 requires ordered scalar keys (`u64`, `Int`, `Bool`)"),
                            Some(args[0].span()),
                        ));
                        return None;
                    }
                    let v = self.resolve_type_inner(&args[1], visiting)?;
                    Some(ValType::Map(Box::new(k), Box::new(v)))
                }
                other => {
                    if self.raw_aliases.contains_key(other) {
                        self.check_no_type_args(other, args, *span)?;
                        return self.resolve_alias(other, visiting);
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
                        let Some(param_tys) = self.resolve_param_types(&c.params) else {
                            continue;
                        };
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
                        let Some(param_tys) = self.resolve_param_types(&s.params) else {
                            continue;
                        };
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
                    mutable: false,
                    closure_depth: 0,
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
                        "candidate '{}' signature does not match contract '{}'",
                        f.name, csig.name
                    ),
                    Some(imp.span),
                ));
            }
            role = FnRole::Candidate(csig.id);
        }

        let req_ctx = CheckCtx {
            ret_ty: None,
            law_target: None,
            closure_depth: 0,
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
            closure_depth: 0,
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
            closure_depth: 0,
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
            ExprAst::PathUnit {
                qualifier,
                name,
                span,
            } => {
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
                name,
                name_span,
                args,
                span,
            } => self.check_path_call(
                qualifier.as_deref(),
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
                    // Desugar MVS `l.set(k, v);` on a mutable local `Map<K, V>` directly to `l = MapInsert(l, k, v);`!
                    if let ExprAst::MethodCall {
                        receiver,
                        method,
                        args,
                        span: mspan,
                        ..
                    } = e
                        && method == "set"
                    {
                        let ExprAst::Var {
                            name: rname,
                            span: rspan,
                        } = receiver.as_ref()
                        else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0211ImmutableAssignment,
                                "`Map::set` requires a mutable local variable receiver",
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
                                    "`Map::set` requires mutable local variable '{rname}' (`let mut {rname}`)"
                                ),
                                Some(*rspan),
                            ));
                            return None;
                        }
                        let ValType::Map(kty, vty) = &binding.ty else {
                            self.diags.push(Diagnostic::new(
                                DiagCode::E0203TypeMismatch,
                                format!("`set` is only defined on `Map<K, V>`, got {}", binding.ty),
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
                        let tkey = self.check_expr_expect(&args[0], &local_scope, ctx, kty)?;
                        let tval = self.check_expr_expect(&args[1], &local_scope, ctx, vty)?;
                        let recv_expr = TypedExpr {
                            kind: TypedExprKind::Local {
                                id: binding.id,
                                name: rname.clone(),
                            },
                            ty: Some(binding.ty.clone()),
                            diverges: false,
                            span: *rspan,
                        };
                        let updated_map = TypedExpr {
                            kind: TypedExprKind::ContainerOp(TypedContainerOp::MapInsert {
                                map: Box::new(recv_expr),
                                key: Box::new(tkey),
                                val: Box::new(tval),
                            }),
                            ty: Some(binding.ty.clone()),
                            diverges: false,
                            span: *mspan,
                        };
                        tstmts.push(TypedStmt::Assign {
                            id: binding.id,
                            name: rname.clone(),
                            value: updated_map,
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
        name: &str,
        name_span: Span,
        args: &[ExprAst],
        span: Span,
        scope: &BTreeMap<String, LocalBinding>,
        ctx: CheckCtx<'_>,
        expected: Option<&ValType>,
    ) -> Option<TypedExpr> {
        // 1. Built-in `Some(v)` / `Option::Some(v)`
        if (qualifier == Some("Option") || qualifier.is_none()) && name == "Some" {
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
            let tv = self.check_expr(&args[0], scope, ctx, hint)?;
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
                self.check_expr_expect(&args[0], scope, ctx, &pty)?
            } else if let ValType::Tuple(ts) = &pty
                && ts.len() == args.len()
            {
                let mut titems = Vec::with_capacity(args.len());
                for (a, et) in args.iter().zip(ts) {
                    titems.push(self.check_expr_expect(a, scope, ctx, et)?);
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
            let mut targs = Vec::new();
            for (a, pty) in args.iter().zip(&csig.param_tys) {
                targs.push(self.check_expr_expect(a, scope, ctx, pty)?);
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

        // 4. Function call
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
            let mut targs = Vec::new();
            for (a, pty) in args.iter().zip(&fsig.param_tys) {
                targs.push(self.check_expr_expect(a, scope, ctx, pty)?);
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
        // Case 1: `StructName { field: val, ... }`
        if let Some(&sid) = self.struct_ids.get(type_name) {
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
                    "set" => {
                        self.diags.push(Diagnostic::new(
                            DiagCode::E0211ImmutableAssignment,
                            "`Map::set` is an in-place statement on a `let mut` variable; use `Map::insert` for a pure expression",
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
                name: p.name.clone(),
                ty: pty.clone(),
                span: p.span,
            });
        }

        let inner_ctx = CheckCtx {
            ret_ty: None,
            law_target: ctx.law_target,
            closure_depth: inner_depth,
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

//! Core Verified Execution IR (VIR) data types and deterministic hashing.

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const VIR_VERSION: &str = "vir-s2-v1";

/// Explicit runtime integer representation chosen during SIR → VIR lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirIntRepr {
    BigInt,
    CheckedU64,
    CheckedI64,
    CheckedI128,
}

/// Types present in executable VIR modules.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirType {
    Unit,
    Bool,
    Int(VirIntRepr),
    Tuple(Vec<VirType>),
    Option(Box<VirType>),
    List(Box<VirType>),
    Map(Box<VirType>, Box<VirType>),
    Struct(String),
    Enum(String),
    Checked {
        inner: Box<VirType>,
        pred_fn: String,
    },
}

impl VirType {
    pub fn big_int() -> Self {
        Self::Int(VirIntRepr::BigInt)
    }

    pub fn u64() -> Self {
        Self::Int(VirIntRepr::CheckedU64)
    }

    pub fn i64() -> Self {
        Self::Int(VirIntRepr::CheckedI64)
    }

    pub fn i128() -> Self {
        Self::Int(VirIntRepr::CheckedI128)
    }

    /// Whether values of this type are cheap `Copy` scalars in generated Rust.
    pub fn is_copy_scalar(&self) -> bool {
        match self {
            Self::Unit
            | Self::Bool
            | Self::Int(
                VirIntRepr::CheckedU64 | VirIntRepr::CheckedI64 | VirIntRepr::CheckedI128,
            ) => true,
            Self::Checked { inner, .. } => inner.is_copy_scalar(),
            _ => false,
        }
    }

    /// Default read-only parameter passing mode for this type.
    pub fn default_read_pass_mode(&self) -> VirPassMode {
        if self.is_copy_scalar() {
            VirPassMode::ByVal
        } else {
            VirPassMode::ByRef
        }
    }
}

/// Parameter and call-argument passing convention.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirPassMode {
    ByVal,
    ByRef,
    InOutMut,
    DeltaMapMut,
    CowStageMut,
}

impl VirPassMode {
    /// Returns `true` if this passing mode carries a mutable `inout` reference
    /// (raw `&mut T`, `&mut DeltaMap`, or `&mut CowStage`).
    pub fn is_mut_inout(self) -> bool {
        matches!(self, Self::InOutMut | Self::DeltaMapMut | Self::CowStageMut)
    }
}

/// Isolation container strategy used for a staged `inout` parameter inside a
/// `@verify` witness wrapper.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirIsolationMode {
    DeltaMap,
    CowStage,
}

/// Metadata describing one staged `inout` parameter of a `@verify` wrapper.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirStagedParam {
    pub param_name: String,
    pub ty: VirType,
    pub isolation: VirIsolationMode,
}

/// One lowered arm of a `via` adapter clause inside a `@verify` wrapper.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirViaArmSpec {
    pub pattern: VirPattern,
    pub guard: Option<VirExpr>,
    pub frame_preserved_params: Vec<String>,
    pub exposed_inout_params: Vec<String>,
    pub obs_expr: VirExpr,
}

/// Lowered `via` adapter specification for a candidate or fallback inside a
/// `@verify` witness wrapper.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirViaSpec {
    pub ret_binder: String,
    pub contract_param_order: Vec<usize>,
    pub arms: Vec<VirViaArmSpec>,
}

/// Runtime witness wrapper specification for a function annotated with
/// `@verify(witness = ..., fallback = ...)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirWitnessWrapper {
    pub is_pub: bool,
    pub name: String,
    pub params: Vec<VirParam>,
    pub ret_ty: VirType,
    pub raw_fn_name: String,
    pub fallback_fn_name: String,
    pub fallback_staged_fn_name: Option<String>,
    pub witness_fn_name: String,
    pub witness_param_modes: Vec<VirPassMode>,
    pub staged_params: Vec<VirStagedParam>,
    pub candidate_via: Option<VirViaSpec>,
    pub fallback_via: Option<VirViaSpec>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirStructDecl {
    pub is_pub: bool,
    pub name: String,
    pub fields: Vec<(String, VirType)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirEnumDecl {
    pub is_pub: bool,
    pub name: String,
    pub variants: Vec<(String, Option<VirType>)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirParam {
    pub name: String,
    pub ty: VirType,
    pub mode: VirPassMode,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirFn {
    pub is_pub: bool,
    pub name: String,
    pub params: Vec<VirParam>,
    pub ret_ty: VirType,
    pub body: VirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirModule {
    pub vir_version: String,
    pub structs: Vec<VirStructDecl>,
    pub enums: Vec<VirEnumDecl>,
    pub functions: Vec<VirFn>,
    pub wrappers: Vec<VirWitnessWrapper>,
}

impl VirModule {
    pub fn new(
        structs: Vec<VirStructDecl>,
        enums: Vec<VirEnumDecl>,
        functions: Vec<VirFn>,
    ) -> Self {
        Self::with_wrappers(structs, enums, functions, Vec::new())
    }

    pub fn with_wrappers(
        structs: Vec<VirStructDecl>,
        enums: Vec<VirEnumDecl>,
        functions: Vec<VirFn>,
        wrappers: Vec<VirWitnessWrapper>,
    ) -> Self {
        Self {
            vir_version: VIR_VERSION.to_string(),
            structs,
            enums,
            functions,
            wrappers,
        }
    }

    pub fn find_struct(&self, name: &str) -> Option<&VirStructDecl> {
        self.structs.iter().find(|s| s.name == name)
    }

    pub fn find_enum(&self, name: &str) -> Option<&VirEnumDecl> {
        self.enums.iter().find(|e| e.name == name)
    }

    pub fn find_function(&self, name: &str) -> Option<&VirFn> {
        self.functions.iter().find(|f| f.name == name)
    }

    pub fn find_wrapper(&self, name: &str) -> Option<&VirWitnessWrapper> {
        self.wrappers.iter().find(|w| w.name == name)
    }

    /// Compute a deterministic SHA-256 hex digest over the canonical VIR representation.
    pub fn digest(&self) -> String {
        let mut h = CanonicalHasher::new();
        h.tag("VirModule");
        h.str(&self.vir_version);
        h.len(self.structs.len());
        for s in &self.structs {
            hash_struct(s, &mut h);
        }
        h.len(self.enums.len());
        for e in &self.enums {
            hash_enum(e, &mut h);
        }
        h.len(self.functions.len());
        for f in &self.functions {
            hash_fn(f, &mut h);
        }
        h.len(self.wrappers.len());
        for w in &self.wrappers {
            hash_witness_wrapper(w, &mut h);
        }
        h.finish_hex()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirUnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VirPattern {
    Wildcard,
    Bind(String),
    BoolLit(bool),
    IntLit(String),
    U64Lit(u64),
    I64Lit(i64),
    I128Lit(i128),
    Tuple(Vec<VirPattern>),
    OptionSome(Box<VirPattern>),
    OptionNone,
    EnumVariant {
        enum_name: String,
        variant_name: String,
        payload: Option<Box<VirPattern>>,
    },
}

impl VirPattern {
    pub fn from_bigint(n: &BigInt) -> Self {
        Self::IntLit(n.to_string())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirMatchArm {
    pub pattern: VirPattern,
    pub guard: Option<VirExpr>,
    pub body: VirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirCallArg {
    pub is_inout: bool,
    pub pass_mode: VirPassMode,
    pub expr: VirExpr,
}

impl VirCallArg {
    pub fn by_val(expr: VirExpr) -> Self {
        Self {
            is_inout: false,
            pass_mode: VirPassMode::ByVal,
            expr,
        }
    }

    pub fn by_ref(expr: VirExpr) -> Self {
        Self {
            is_inout: false,
            pass_mode: VirPassMode::ByRef,
            expr,
        }
    }

    pub fn inout(expr: VirExpr) -> Self {
        Self {
            is_inout: true,
            pass_mode: VirPassMode::InOutMut,
            expr,
        }
    }

    pub fn delta_map_mut(expr: VirExpr) -> Self {
        Self {
            is_inout: true,
            pass_mode: VirPassMode::DeltaMapMut,
            expr,
        }
    }

    pub fn cow_stage_mut(expr: VirExpr) -> Self {
        Self {
            is_inout: true,
            pass_mode: VirPassMode::CowStageMut,
            expr,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VirStmt {
    Let {
        name: String,
        mutable: bool,
        ty: VirType,
        value: VirExpr,
    },
    Assign {
        target: String,
        value: VirExpr,
    },
    /// In-place `BTreeMap::insert` on a mutable local or `inout` map variable.
    MapSet {
        target: String,
        key: VirExpr,
        val: VirExpr,
    },
    /// In-place `BTreeMap::remove` on a mutable local or `inout` map variable.
    MapRemove {
        target: String,
        key: VirExpr,
    },
    /// In-place `Vec::push` on a mutable local or `inout` list variable.
    ListPush {
        target: String,
        elem: VirExpr,
    },
    ForList {
        elem_pat: VirPattern,
        list: VirExpr,
        body: Vec<VirStmt>,
    },
    ForMap {
        key_pat: VirPattern,
        val_pat: VirPattern,
        map: VirExpr,
        body: Vec<VirStmt>,
    },
    /// Early exit from the innermost `ForList` or `ForMap` loop (e.g. lowered bounded quantifiers).
    Break,
    /// Skip to the next iteration of the innermost `ForList` or `ForMap` loop.
    Continue,
    Expr(VirExpr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VirContainerOp {
    ListConcat {
        lhs: Box<VirExpr>,
        rhs: Box<VirExpr>,
    },
    ListLen(Box<VirExpr>),
    ListIsEmpty(Box<VirExpr>),
    ListGet {
        list: Box<VirExpr>,
        index: Box<VirExpr>,
    },
    ListContains {
        list: Box<VirExpr>,
        elem: Box<VirExpr>,
    },
    ListSumInt(Box<VirExpr>),
    ListPush {
        list: Box<VirExpr>,
        elem: Box<VirExpr>,
    },
    ListMap {
        list: Box<VirExpr>,
        param_name: String,
        param_ty: VirType,
        body: Box<VirExpr>,
    },
    ListFilter {
        list: Box<VirExpr>,
        param_name: String,
        param_ty: VirType,
        body: Box<VirExpr>,
    },
    ListFold {
        list: Box<VirExpr>,
        init: Box<VirExpr>,
        acc_name: String,
        acc_ty: VirType,
        elem_name: String,
        elem_ty: VirType,
        body: Box<VirExpr>,
    },
    MapLen(Box<VirExpr>),
    MapIsEmpty(Box<VirExpr>),
    MapContains {
        map: Box<VirExpr>,
        key: Box<VirExpr>,
    },
    MapGet {
        map: Box<VirExpr>,
        key: Box<VirExpr>,
    },
    MapInsert {
        map: Box<VirExpr>,
        key: Box<VirExpr>,
        val: Box<VirExpr>,
    },
    MapRemove {
        map: Box<VirExpr>,
        key: Box<VirExpr>,
    },
    MapKeys(Box<VirExpr>),
    MapValues(Box<VirExpr>),
    MapMapValues {
        map: Box<VirExpr>,
        key_name: String,
        key_ty: VirType,
        val_name: String,
        val_ty: VirType,
        body: Box<VirExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VirExpr {
    Unit,
    BoolLit(bool),
    IntLit(String),
    U64Lit(u64),
    I64Lit(i64),
    I128Lit(i128),
    Var(String),
    /// Reference to the immutable entry base of a staged `inout` parameter (`old(p)` in `via`).
    OldBase(String),
    Unary {
        op: VirUnaryOp,
        operand_ty: VirType,
        expr: Box<VirExpr>,
    },
    Binary {
        op: VirBinOp,
        operand_ty: VirType,
        lhs: Box<VirExpr>,
        rhs: Box<VirExpr>,
    },
    TupleLit(Vec<VirExpr>),
    TupleProj {
        tuple: Box<VirExpr>,
        index: usize,
    },
    OptionSome(Box<VirExpr>),
    OptionNone {
        elem_ty: VirType,
    },
    ListLit {
        elem_ty: VirType,
        items: Vec<VirExpr>,
    },
    MapLit {
        key_ty: VirType,
        val_ty: VirType,
        entries: Vec<(VirExpr, VirExpr)>,
    },
    StructLit {
        struct_name: String,
        fields: Vec<(String, VirExpr)>,
    },
    FieldAccess {
        base: Box<VirExpr>,
        field: String,
    },
    EnumVariant {
        enum_name: String,
        variant_name: String,
        payload: Option<Box<VirExpr>>,
    },
    Call {
        callee: String,
        args: Vec<VirCallArg>,
    },
    If {
        cond: Box<VirExpr>,
        then_branch: Box<VirExpr>,
        else_branch: Option<Box<VirExpr>>,
    },
    Match {
        scrutinee: Box<VirExpr>,
        arms: Vec<VirMatchArm>,
    },
    Return(Box<VirExpr>),
    Block {
        stmts: Vec<VirStmt>,
        tail: Option<Box<VirExpr>>,
    },
    ContainerOp(VirContainerOp),
    CheckedCheck {
        inner_ty: VirType,
        pred_fn: String,
        expr: Box<VirExpr>,
    },
    CheckedFromProved {
        inner_ty: VirType,
        pred_fn: String,
        expr: Box<VirExpr>,
    },
    CheckedValue {
        inner_ty: VirType,
        pred_fn: String,
        expr: Box<VirExpr>,
    },
}

impl VirExpr {
    pub fn from_bigint(n: &BigInt) -> Self {
        Self::IntLit(n.to_string())
    }
}

// ---------------------------------------------------------------------------
// Deterministic canonical SHA-256 hashing
// ---------------------------------------------------------------------------

struct CanonicalHasher {
    hasher: Sha256,
}

impl CanonicalHasher {
    fn new() -> Self {
        Self {
            hasher: Sha256::new(),
        }
    }

    fn tag(&mut self, tag: &str) {
        self.hasher.update([0x01]);
        self.str(tag);
    }

    fn bool(&mut self, b: bool) {
        self.hasher.update([u8::from(b)]);
    }

    fn u64(&mut self, n: u64) {
        self.hasher.update(n.to_le_bytes());
    }

    fn i64(&mut self, n: i64) {
        self.hasher.update(n.to_le_bytes());
    }

    fn i128(&mut self, n: i128) {
        self.hasher.update(n.to_le_bytes());
    }

    fn len(&mut self, n: usize) {
        self.u64(n as u64);
    }

    fn str(&mut self, s: &str) {
        self.len(s.len());
        self.hasher.update(s.as_bytes());
    }

    fn finish_hex(self) -> String {
        let bytes = self.hasher.finalize();
        let mut out = String::with_capacity(bytes.len() * 2);
        for b in bytes {
            use std::fmt::Write;
            let _ = write!(&mut out, "{b:02x}");
        }
        out
    }
}

fn hash_int_repr(r: VirIntRepr, h: &mut CanonicalHasher) {
    match r {
        VirIntRepr::BigInt => h.tag("BigInt"),
        VirIntRepr::CheckedU64 => h.tag("CheckedU64"),
        VirIntRepr::CheckedI64 => h.tag("CheckedI64"),
        VirIntRepr::CheckedI128 => h.tag("CheckedI128"),
    }
}

fn hash_ty(ty: &VirType, h: &mut CanonicalHasher) {
    match ty {
        VirType::Unit => h.tag("TyUnit"),
        VirType::Bool => h.tag("TyBool"),
        VirType::Int(r) => {
            h.tag("TyInt");
            hash_int_repr(*r, h);
        }
        VirType::Tuple(elems) => {
            h.tag("TyTuple");
            h.len(elems.len());
            for e in elems {
                hash_ty(e, h);
            }
        }
        VirType::Option(inner) => {
            h.tag("TyOption");
            hash_ty(inner, h);
        }
        VirType::List(inner) => {
            h.tag("TyList");
            hash_ty(inner, h);
        }
        VirType::Map(k, v) => {
            h.tag("TyMap");
            hash_ty(k, h);
            hash_ty(v, h);
        }
        VirType::Struct(name) => {
            h.tag("TyStruct");
            h.str(name);
        }
        VirType::Enum(name) => {
            h.tag("TyEnum");
            h.str(name);
        }
        VirType::Checked { inner, pred_fn } => {
            h.tag("TyChecked");
            hash_ty(inner, h);
            h.str(pred_fn);
        }
    }
}

fn hash_pass_mode(mode: VirPassMode, h: &mut CanonicalHasher) {
    match mode {
        VirPassMode::ByVal => h.tag("ByVal"),
        VirPassMode::ByRef => h.tag("ByRef"),
        VirPassMode::InOutMut => h.tag("InOutMut"),
        VirPassMode::DeltaMapMut => h.tag("DeltaMapMut"),
        VirPassMode::CowStageMut => h.tag("CowStageMut"),
    }
}

fn hash_isolation_mode(mode: VirIsolationMode, h: &mut CanonicalHasher) {
    match mode {
        VirIsolationMode::DeltaMap => h.tag("IsoDeltaMap"),
        VirIsolationMode::CowStage => h.tag("IsoCowStage"),
    }
}

fn hash_staged_param(sp: &VirStagedParam, h: &mut CanonicalHasher) {
    h.tag("StagedParam");
    h.str(&sp.param_name);
    hash_ty(&sp.ty, h);
    hash_isolation_mode(sp.isolation, h);
}

fn hash_via_arm_spec(arm: &VirViaArmSpec, h: &mut CanonicalHasher) {
    h.tag("ViaArmSpec");
    hash_pattern(&arm.pattern, h);
    match &arm.guard {
        Some(g) => {
            h.bool(true);
            hash_expr(g, h);
        }
        None => h.bool(false),
    }
    h.len(arm.frame_preserved_params.len());
    for p in &arm.frame_preserved_params {
        h.str(p);
    }
    h.len(arm.exposed_inout_params.len());
    for p in &arm.exposed_inout_params {
        h.str(p);
    }
    hash_expr(&arm.obs_expr, h);
}

fn hash_via_spec(via: &VirViaSpec, h: &mut CanonicalHasher) {
    h.tag("ViaSpec");
    h.str(&via.ret_binder);
    h.len(via.contract_param_order.len());
    for &idx in &via.contract_param_order {
        h.len(idx);
    }
    h.len(via.arms.len());
    for arm in &via.arms {
        hash_via_arm_spec(arm, h);
    }
}

fn hash_witness_wrapper(w: &VirWitnessWrapper, h: &mut CanonicalHasher) {
    h.tag("WitnessWrapper");
    h.bool(w.is_pub);
    h.str(&w.name);
    h.len(w.params.len());
    for p in &w.params {
        h.str(&p.name);
        hash_ty(&p.ty, h);
        hash_pass_mode(p.mode, h);
    }
    hash_ty(&w.ret_ty, h);
    h.str(&w.raw_fn_name);
    h.str(&w.fallback_fn_name);
    match &w.fallback_staged_fn_name {
        Some(name) => {
            h.bool(true);
            h.str(name);
        }
        None => h.bool(false),
    }
    h.str(&w.witness_fn_name);
    h.len(w.witness_param_modes.len());
    for &mode in &w.witness_param_modes {
        hash_pass_mode(mode, h);
    }
    h.len(w.staged_params.len());
    for sp in &w.staged_params {
        hash_staged_param(sp, h);
    }
    match &w.candidate_via {
        Some(via) => {
            h.bool(true);
            hash_via_spec(via, h);
        }
        None => h.bool(false),
    }
    match &w.fallback_via {
        Some(via) => {
            h.bool(true);
            hash_via_spec(via, h);
        }
        None => h.bool(false),
    }
}

fn hash_struct(s: &VirStructDecl, h: &mut CanonicalHasher) {
    h.tag("StructDecl");
    h.bool(s.is_pub);
    h.str(&s.name);
    h.len(s.fields.len());
    for (fname, fty) in &s.fields {
        h.str(fname);
        hash_ty(fty, h);
    }
}

fn hash_enum(e: &VirEnumDecl, h: &mut CanonicalHasher) {
    h.tag("EnumDecl");
    h.bool(e.is_pub);
    h.str(&e.name);
    h.len(e.variants.len());
    for (vname, payload) in &e.variants {
        h.str(vname);
        match payload {
            Some(ty) => {
                h.bool(true);
                hash_ty(ty, h);
            }
            None => h.bool(false),
        }
    }
}

fn hash_fn(f: &VirFn, h: &mut CanonicalHasher) {
    h.tag("Fn");
    h.bool(f.is_pub);
    h.str(&f.name);
    h.len(f.params.len());
    for p in &f.params {
        h.str(&p.name);
        hash_ty(&p.ty, h);
        hash_pass_mode(p.mode, h);
    }
    hash_ty(&f.ret_ty, h);
    hash_expr(&f.body, h);
}

fn hash_unary_op(op: VirUnaryOp, h: &mut CanonicalHasher) {
    match op {
        VirUnaryOp::Neg => h.tag("Neg"),
        VirUnaryOp::Not => h.tag("Not"),
    }
}

fn hash_bin_op(op: VirBinOp, h: &mut CanonicalHasher) {
    match op {
        VirBinOp::Add => h.tag("Add"),
        VirBinOp::Sub => h.tag("Sub"),
        VirBinOp::Mul => h.tag("Mul"),
        VirBinOp::Div => h.tag("Div"),
        VirBinOp::Mod => h.tag("Mod"),
        VirBinOp::Eq => h.tag("Eq"),
        VirBinOp::Ne => h.tag("Ne"),
        VirBinOp::Lt => h.tag("Lt"),
        VirBinOp::Le => h.tag("Le"),
        VirBinOp::Gt => h.tag("Gt"),
        VirBinOp::Ge => h.tag("Ge"),
        VirBinOp::And => h.tag("And"),
        VirBinOp::Or => h.tag("Or"),
    }
}

fn hash_pattern(pat: &VirPattern, h: &mut CanonicalHasher) {
    match pat {
        VirPattern::Wildcard => h.tag("PatWild"),
        VirPattern::Bind(name) => {
            h.tag("PatBind");
            h.str(name);
        }
        VirPattern::BoolLit(b) => {
            h.tag("PatBool");
            h.bool(*b);
        }
        VirPattern::IntLit(s) => {
            h.tag("PatInt");
            h.str(s);
        }
        VirPattern::U64Lit(n) => {
            h.tag("PatU64");
            h.u64(*n);
        }
        VirPattern::I64Lit(n) => {
            h.tag("PatI64");
            h.i64(*n);
        }
        VirPattern::I128Lit(n) => {
            h.tag("PatI128");
            h.i128(*n);
        }
        VirPattern::Tuple(ps) => {
            h.tag("PatTuple");
            h.len(ps.len());
            for p in ps {
                hash_pattern(p, h);
            }
        }
        VirPattern::OptionSome(inner) => {
            h.tag("PatSome");
            hash_pattern(inner, h);
        }
        VirPattern::OptionNone => h.tag("PatNone"),
        VirPattern::EnumVariant {
            enum_name,
            variant_name,
            payload,
        } => {
            h.tag("PatEnum");
            h.str(enum_name);
            h.str(variant_name);
            match payload {
                Some(p) => {
                    h.bool(true);
                    hash_pattern(p, h);
                }
                None => h.bool(false),
            }
        }
    }
}

fn hash_stmt(stmt: &VirStmt, h: &mut CanonicalHasher) {
    match stmt {
        VirStmt::Let {
            name,
            mutable,
            ty,
            value,
        } => {
            h.tag("StmtLet");
            h.str(name);
            h.bool(*mutable);
            hash_ty(ty, h);
            hash_expr(value, h);
        }
        VirStmt::Assign { target, value } => {
            h.tag("StmtAssign");
            h.str(target);
            hash_expr(value, h);
        }
        VirStmt::MapSet { target, key, val } => {
            h.tag("StmtMapSet");
            h.str(target);
            hash_expr(key, h);
            hash_expr(val, h);
        }
        VirStmt::MapRemove { target, key } => {
            h.tag("StmtMapRemove");
            h.str(target);
            hash_expr(key, h);
        }
        VirStmt::ListPush { target, elem } => {
            h.tag("StmtListPush");
            h.str(target);
            hash_expr(elem, h);
        }
        VirStmt::ForList {
            elem_pat,
            list,
            body,
        } => {
            h.tag("StmtForList");
            hash_pattern(elem_pat, h);
            hash_expr(list, h);
            h.len(body.len());
            for s in body {
                hash_stmt(s, h);
            }
        }
        VirStmt::ForMap {
            key_pat,
            val_pat,
            map,
            body,
        } => {
            h.tag("StmtForMap");
            hash_pattern(key_pat, h);
            hash_pattern(val_pat, h);
            hash_expr(map, h);
            h.len(body.len());
            for s in body {
                hash_stmt(s, h);
            }
        }
        VirStmt::Break => h.tag("StmtBreak"),
        VirStmt::Continue => h.tag("StmtContinue"),
        VirStmt::Expr(e) => {
            h.tag("StmtExpr");
            hash_expr(e, h);
        }
    }
}

fn hash_container_op(op: &VirContainerOp, h: &mut CanonicalHasher) {
    match op {
        VirContainerOp::ListConcat { lhs, rhs } => {
            h.tag("OpListConcat");
            hash_expr(lhs, h);
            hash_expr(rhs, h);
        }
        VirContainerOp::ListLen(list) => {
            h.tag("OpListLen");
            hash_expr(list, h);
        }
        VirContainerOp::ListIsEmpty(list) => {
            h.tag("OpListIsEmpty");
            hash_expr(list, h);
        }
        VirContainerOp::ListGet { list, index } => {
            h.tag("OpListGet");
            hash_expr(list, h);
            hash_expr(index, h);
        }
        VirContainerOp::ListContains { list, elem } => {
            h.tag("OpListContains");
            hash_expr(list, h);
            hash_expr(elem, h);
        }
        VirContainerOp::ListSumInt(list) => {
            h.tag("OpListSumInt");
            hash_expr(list, h);
        }
        VirContainerOp::ListPush { list, elem } => {
            h.tag("OpListPush");
            hash_expr(list, h);
            hash_expr(elem, h);
        }
        VirContainerOp::ListMap {
            list,
            param_name,
            param_ty,
            body,
        } => {
            h.tag("OpListMap");
            hash_expr(list, h);
            h.str(param_name);
            hash_ty(param_ty, h);
            hash_expr(body, h);
        }
        VirContainerOp::ListFilter {
            list,
            param_name,
            param_ty,
            body,
        } => {
            h.tag("OpListFilter");
            hash_expr(list, h);
            h.str(param_name);
            hash_ty(param_ty, h);
            hash_expr(body, h);
        }
        VirContainerOp::ListFold {
            list,
            init,
            acc_name,
            acc_ty,
            elem_name,
            elem_ty,
            body,
        } => {
            h.tag("OpListFold");
            hash_expr(list, h);
            hash_expr(init, h);
            h.str(acc_name);
            hash_ty(acc_ty, h);
            h.str(elem_name);
            hash_ty(elem_ty, h);
            hash_expr(body, h);
        }
        VirContainerOp::MapLen(map) => {
            h.tag("OpMapLen");
            hash_expr(map, h);
        }
        VirContainerOp::MapIsEmpty(map) => {
            h.tag("OpMapIsEmpty");
            hash_expr(map, h);
        }
        VirContainerOp::MapContains { map, key } => {
            h.tag("OpMapContains");
            hash_expr(map, h);
            hash_expr(key, h);
        }
        VirContainerOp::MapGet { map, key } => {
            h.tag("OpMapGet");
            hash_expr(map, h);
            hash_expr(key, h);
        }
        VirContainerOp::MapInsert { map, key, val } => {
            h.tag("OpMapInsert");
            hash_expr(map, h);
            hash_expr(key, h);
            hash_expr(val, h);
        }
        VirContainerOp::MapRemove { map, key } => {
            h.tag("OpMapRemove");
            hash_expr(map, h);
            hash_expr(key, h);
        }
        VirContainerOp::MapKeys(map) => {
            h.tag("OpMapKeys");
            hash_expr(map, h);
        }
        VirContainerOp::MapValues(map) => {
            h.tag("OpMapValues");
            hash_expr(map, h);
        }
        VirContainerOp::MapMapValues {
            map,
            key_name,
            key_ty,
            val_name,
            val_ty,
            body,
        } => {
            h.tag("OpMapMapValues");
            hash_expr(map, h);
            h.str(key_name);
            hash_ty(key_ty, h);
            h.str(val_name);
            hash_ty(val_ty, h);
            hash_expr(body, h);
        }
    }
}

fn hash_expr(expr: &VirExpr, h: &mut CanonicalHasher) {
    match expr {
        VirExpr::Unit => h.tag("ExprUnit"),
        VirExpr::BoolLit(b) => {
            h.tag("ExprBool");
            h.bool(*b);
        }
        VirExpr::IntLit(s) => {
            h.tag("ExprInt");
            h.str(s);
        }
        VirExpr::U64Lit(n) => {
            h.tag("ExprU64");
            h.u64(*n);
        }
        VirExpr::I64Lit(n) => {
            h.tag("ExprI64");
            h.i64(*n);
        }
        VirExpr::I128Lit(n) => {
            h.tag("ExprI128");
            h.i128(*n);
        }
        VirExpr::Var(name) => {
            h.tag("ExprVar");
            h.str(name);
        }
        VirExpr::OldBase(name) => {
            h.tag("ExprOldBase");
            h.str(name);
        }
        VirExpr::Unary {
            op,
            operand_ty,
            expr,
        } => {
            h.tag("ExprUnary");
            hash_unary_op(*op, h);
            hash_ty(operand_ty, h);
            hash_expr(expr, h);
        }
        VirExpr::Binary {
            op,
            operand_ty,
            lhs,
            rhs,
        } => {
            h.tag("ExprBinary");
            hash_bin_op(*op, h);
            hash_ty(operand_ty, h);
            hash_expr(lhs, h);
            hash_expr(rhs, h);
        }
        VirExpr::TupleLit(items) => {
            h.tag("ExprTuple");
            h.len(items.len());
            for item in items {
                hash_expr(item, h);
            }
        }
        VirExpr::TupleProj { tuple, index } => {
            h.tag("ExprTupleProj");
            hash_expr(tuple, h);
            h.len(*index);
        }
        VirExpr::OptionSome(inner) => {
            h.tag("ExprSome");
            hash_expr(inner, h);
        }
        VirExpr::OptionNone { elem_ty } => {
            h.tag("ExprNone");
            hash_ty(elem_ty, h);
        }
        VirExpr::ListLit { elem_ty, items } => {
            h.tag("ExprList");
            hash_ty(elem_ty, h);
            h.len(items.len());
            for item in items {
                hash_expr(item, h);
            }
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            h.tag("ExprMap");
            hash_ty(key_ty, h);
            hash_ty(val_ty, h);
            h.len(entries.len());
            for (k, v) in entries {
                hash_expr(k, h);
                hash_expr(v, h);
            }
        }
        VirExpr::StructLit {
            struct_name,
            fields,
        } => {
            h.tag("ExprStruct");
            h.str(struct_name);
            h.len(fields.len());
            for (fname, fexpr) in fields {
                h.str(fname);
                hash_expr(fexpr, h);
            }
        }
        VirExpr::FieldAccess { base, field } => {
            h.tag("ExprField");
            hash_expr(base, h);
            h.str(field);
        }
        VirExpr::EnumVariant {
            enum_name,
            variant_name,
            payload,
        } => {
            h.tag("ExprEnum");
            h.str(enum_name);
            h.str(variant_name);
            match payload {
                Some(p) => {
                    h.bool(true);
                    hash_expr(p, h);
                }
                None => h.bool(false),
            }
        }
        VirExpr::Call { callee, args } => {
            h.tag("ExprCall");
            h.str(callee);
            h.len(args.len());
            for arg in args {
                h.bool(arg.is_inout);
                hash_pass_mode(arg.pass_mode, h);
                hash_expr(&arg.expr, h);
            }
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            h.tag("ExprIf");
            hash_expr(cond, h);
            hash_expr(then_branch, h);
            match else_branch {
                Some(eb) => {
                    h.bool(true);
                    hash_expr(eb, h);
                }
                None => h.bool(false),
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            h.tag("ExprMatch");
            hash_expr(scrutinee, h);
            h.len(arms.len());
            for arm in arms {
                hash_pattern(&arm.pattern, h);
                match &arm.guard {
                    Some(g) => {
                        h.bool(true);
                        hash_expr(g, h);
                    }
                    None => h.bool(false),
                }
                hash_expr(&arm.body, h);
            }
        }
        VirExpr::Return(val) => {
            h.tag("ExprReturn");
            hash_expr(val, h);
        }
        VirExpr::Block { stmts, tail } => {
            h.tag("ExprBlock");
            h.len(stmts.len());
            for s in stmts {
                hash_stmt(s, h);
            }
            match tail {
                Some(t) => {
                    h.bool(true);
                    hash_expr(t, h);
                }
                None => h.bool(false),
            }
        }
        VirExpr::ContainerOp(op) => {
            h.tag("ExprContainerOp");
            hash_container_op(op, h);
        }
        VirExpr::CheckedCheck {
            inner_ty,
            pred_fn,
            expr,
        } => {
            h.tag("ExprCheckedCheck");
            hash_ty(inner_ty, h);
            h.str(pred_fn);
            hash_expr(expr, h);
        }
        VirExpr::CheckedFromProved {
            inner_ty,
            pred_fn,
            expr,
        } => {
            h.tag("ExprCheckedFromProved");
            hash_ty(inner_ty, h);
            h.str(pred_fn);
            hash_expr(expr, h);
        }
        VirExpr::CheckedValue {
            inner_ty,
            pred_fn,
            expr,
        } => {
            h.tag("ExprCheckedValue");
            hash_ty(inner_ty, h);
            h.str(pred_fn);
            hash_expr(expr, h);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digest_is_deterministic_and_sensitive() {
        let make_mod = |lit: &str| {
            VirModule::new(
                vec![VirStructDecl {
                    is_pub: true,
                    name: "Boxed".to_string(),
                    fields: vec![("v".to_string(), VirType::big_int())],
                }],
                vec![VirEnumDecl {
                    is_pub: true,
                    name: "Status".to_string(),
                    variants: vec![
                        ("Committed".to_string(), None),
                        ("Rejected".to_string(), None),
                    ],
                }],
                vec![VirFn {
                    is_pub: true,
                    name: "id".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::big_int(),
                        mode: VirPassMode::ByRef,
                    }],
                    ret_ty: VirType::big_int(),
                    body: VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::big_int(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::IntLit(lit.to_string())),
                    },
                }],
            )
        };

        let m1 = make_mod("1");
        let m2 = make_mod("1");
        let m3 = make_mod("2");
        assert_eq!(m1.vir_version, VIR_VERSION);
        assert_eq!(m1.digest(), m2.digest());
        assert_eq!(m1.digest().len(), 64);
        assert_ne!(m1.digest(), m3.digest());
    }

    #[test]
    fn pass_mode_defaults_match_scalar_copy_rules() {
        assert_eq!(VirType::Bool.default_read_pass_mode(), VirPassMode::ByVal);
        assert_eq!(VirType::u64().default_read_pass_mode(), VirPassMode::ByVal);
        assert_eq!(VirType::i64().default_read_pass_mode(), VirPassMode::ByVal);
        assert_eq!(VirType::i128().default_read_pass_mode(), VirPassMode::ByVal);
        assert_eq!(
            VirType::big_int().default_read_pass_mode(),
            VirPassMode::ByRef
        );
        assert_eq!(
            VirType::List(Box::new(VirType::u64())).default_read_pass_mode(),
            VirPassMode::ByRef
        );
        assert!(VirPassMode::InOutMut.is_mut_inout());
        assert!(VirPassMode::DeltaMapMut.is_mut_inout());
        assert!(VirPassMode::CowStageMut.is_mut_inout());
        assert!(!VirPassMode::ByVal.is_mut_inout());
        assert!(!VirPassMode::ByRef.is_mut_inout());
    }

    #[test]
    fn vir_version_and_wrapper_digest_sensitivity() {
        assert_eq!(VIR_VERSION, "vir-s2-v1");

        let base_wrapper = || VirWitnessWrapper {
            is_pub: true,
            name: "settle_batch_guarded".to_string(),
            params: vec![VirParam {
                name: "ledger".to_string(),
                ty: VirType::Map(Box::new(VirType::u64()), Box::new(VirType::big_int())),
                mode: VirPassMode::InOutMut,
            }],
            ret_ty: VirType::Enum("Status".to_string()),
            raw_fn_name: "settle_batch_guarded__raw".to_string(),
            fallback_fn_name: "settle_batch".to_string(),
            fallback_staged_fn_name: Some("settle_batch__staged".to_string()),
            witness_fn_name: "settle_witness".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![VirStagedParam {
                param_name: "ledger".to_string(),
                ty: VirType::Map(Box::new(VirType::u64()), Box::new(VirType::big_int())),
                isolation: VirIsolationMode::DeltaMap,
            }],
            candidate_via: Some(VirViaSpec {
                ret_binder: "status".to_string(),
                contract_param_order: vec![0],
                arms: vec![VirViaArmSpec {
                    pattern: VirPattern::EnumVariant {
                        enum_name: "Status".to_string(),
                        variant_name: "Rejected".to_string(),
                        payload: None,
                    },
                    guard: Some(VirExpr::Binary {
                        op: VirBinOp::Eq,
                        operand_ty: VirType::Map(
                            Box::new(VirType::u64()),
                            Box::new(VirType::big_int()),
                        ),
                        lhs: Box::new(VirExpr::Var("ledger".to_string())),
                        rhs: Box::new(VirExpr::OldBase("ledger".to_string())),
                    }),
                    frame_preserved_params: vec!["ledger".to_string()],
                    exposed_inout_params: vec![],
                    obs_expr: VirExpr::EnumVariant {
                        enum_name: "Outcome".to_string(),
                        variant_name: "Reject".to_string(),
                        payload: None,
                    },
                }],
            }),
            fallback_via: None,
        };

        let m_empty = VirModule::new(vec![], vec![], vec![]);
        let m_wrapped = VirModule::with_wrappers(vec![], vec![], vec![], vec![base_wrapper()]);
        let m_wrapped_dup = VirModule::with_wrappers(vec![], vec![], vec![], vec![base_wrapper()]);
        assert_eq!(m_wrapped.digest(), m_wrapped_dup.digest());
        assert_ne!(m_empty.digest(), m_wrapped.digest());
        assert!(m_wrapped.find_wrapper("settle_batch_guarded").is_some());

        // Sensitivity to isolation mode, fallback staged name, witness name, and OldBase vs Var
        let mut w_cow = base_wrapper();
        w_cow.staged_params[0].isolation = VirIsolationMode::CowStage;
        let m_cow = VirModule::with_wrappers(vec![], vec![], vec![], vec![w_cow]);
        assert_ne!(m_wrapped.digest(), m_cow.digest());

        let mut w_fb = base_wrapper();
        w_fb.fallback_staged_fn_name = None;
        let m_fb = VirModule::with_wrappers(vec![], vec![], vec![], vec![w_fb]);
        assert_ne!(m_wrapped.digest(), m_fb.digest());

        let mut w_var = base_wrapper();
        w_var.candidate_via.as_mut().unwrap().arms[0].guard = Some(VirExpr::Binary {
            op: VirBinOp::Eq,
            operand_ty: VirType::Map(Box::new(VirType::u64()), Box::new(VirType::big_int())),
            lhs: Box::new(VirExpr::Var("ledger".to_string())),
            rhs: Box::new(VirExpr::Var("ledger".to_string())),
        });
        let m_var = VirModule::with_wrappers(vec![], vec![], vec![], vec![w_var]);
        assert_ne!(m_wrapped.digest(), m_var.digest());
    }

    #[test]
    fn checked_type_copy_scalar_and_digest_sensitivity() {
        let checked_u64 = VirType::Checked {
            inner: Box::new(VirType::u64()),
            pred_fn: "is_pos_u64".to_string(),
        };
        let checked_bool = VirType::Checked {
            inner: Box::new(VirType::Bool),
            pred_fn: "is_true".to_string(),
        };
        let checked_int = VirType::Checked {
            inner: Box::new(VirType::big_int()),
            pred_fn: "is_nonneg".to_string(),
        };
        let checked_list = VirType::Checked {
            inner: Box::new(VirType::List(Box::new(VirType::big_int()))),
            pred_fn: "is_sorted".to_string(),
        };

        assert!(checked_u64.is_copy_scalar());
        assert_eq!(checked_u64.default_read_pass_mode(), VirPassMode::ByVal);
        assert!(checked_bool.is_copy_scalar());
        assert_eq!(checked_bool.default_read_pass_mode(), VirPassMode::ByVal);

        assert!(!checked_int.is_copy_scalar());
        assert_eq!(checked_int.default_read_pass_mode(), VirPassMode::ByRef);
        assert!(!checked_list.is_copy_scalar());
        assert_eq!(checked_list.default_read_pass_mode(), VirPassMode::ByRef);

        let mk_fn_mod = |ret_ty: VirType, body: VirExpr| {
            VirModule::new(
                vec![],
                vec![],
                vec![VirFn {
                    is_pub: true,
                    name: "f".to_string(),
                    params: vec![],
                    ret_ty,
                    body,
                }],
            )
        };

        let m_check_a = mk_fn_mod(
            VirType::Option(Box::new(checked_int.clone())),
            VirExpr::CheckedCheck {
                inner_ty: VirType::big_int(),
                pred_fn: "is_nonneg".to_string(),
                expr: Box::new(VirExpr::IntLit("5".to_string())),
            },
        );
        let m_check_b = mk_fn_mod(
            VirType::Option(Box::new(VirType::Checked {
                inner: Box::new(VirType::big_int()),
                pred_fn: "is_pos".to_string(),
            })),
            VirExpr::CheckedCheck {
                inner_ty: VirType::big_int(),
                pred_fn: "is_pos".to_string(),
                expr: Box::new(VirExpr::IntLit("5".to_string())),
            },
        );
        let m_from_proved = mk_fn_mod(
            checked_int.clone(),
            VirExpr::CheckedFromProved {
                inner_ty: VirType::big_int(),
                pred_fn: "is_nonneg".to_string(),
                expr: Box::new(VirExpr::IntLit("5".to_string())),
            },
        );
        let m_val = mk_fn_mod(
            VirType::big_int(),
            VirExpr::CheckedValue {
                inner_ty: VirType::big_int(),
                pred_fn: "is_nonneg".to_string(),
                expr: Box::new(VirExpr::CheckedFromProved {
                    inner_ty: VirType::big_int(),
                    pred_fn: "is_nonneg".to_string(),
                    expr: Box::new(VirExpr::IntLit("5".to_string())),
                }),
            },
        );

        assert_ne!(m_check_a.digest(), m_check_b.digest());
        assert_ne!(m_check_a.digest(), m_from_proved.digest());
        assert_ne!(m_from_proved.digest(), m_val.digest());
    }
}

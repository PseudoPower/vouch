//! Core Verified Execution IR (VIR) data types and deterministic hashing.

use std::collections::BTreeSet;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const VIR_VERSION: &str = "vir-s3-v0";

/// Explicit runtime integer representation chosen during SIR → VIR lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirIntRepr {
    BigInt,
    CheckedU64,
    CheckedU32,
    CheckedU8,
    CheckedI64,
    CheckedI128,
}

/// Types present in executable VIR modules.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirType {
    Unit,
    Bool,
    Int(VirIntRepr),
    Bytes,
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

    pub fn u32() -> Self {
        Self::Int(VirIntRepr::CheckedU32)
    }

    pub fn u8() -> Self {
        Self::Int(VirIntRepr::CheckedU8)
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
                VirIntRepr::CheckedU64
                | VirIntRepr::CheckedU32
                | VirIntRepr::CheckedU8
                | VirIntRepr::CheckedI64
                | VirIntRepr::CheckedI128,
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
    U32Lit(u32),
    U8Lit(u8),
    I64Lit(i64),
    I128Lit(i128),
    BytesLit(Vec<u8>),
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
    ForBytes {
        elem_pat: VirPattern,
        bytes: VirExpr,
        body: Vec<VirStmt>,
    },
    ForMap {
        key_pat: VirPattern,
        val_pat: VirPattern,
        map: VirExpr,
        body: Vec<VirStmt>,
    },
    /// Early exit from the innermost `ForList`, `ForBytes`, or `ForMap` loop.
    Break,
    /// Skip to the next iteration of the innermost `ForList`, `ForBytes`, or `ForMap` loop.
    Continue,
    Expr(VirExpr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VirContainerOp {
    BytesEmpty,
    BytesFromList(Box<VirExpr>),
    BytesLen(Box<VirExpr>),
    BytesIsEmpty(Box<VirExpr>),
    BytesGet {
        bytes: Box<VirExpr>,
        index: Box<VirExpr>,
    },
    BytesSlice {
        bytes: Box<VirExpr>,
        start: Box<VirExpr>,
        end: Box<VirExpr>,
    },
    BytesToList(Box<VirExpr>),
    BytesEq {
        lhs: Box<VirExpr>,
        rhs: Box<VirExpr>,
    },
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
    U32Lit(u32),
    U8Lit(u8),
    I64Lit(i64),
    I128Lit(i128),
    BytesLit(Vec<u8>),
    Var(String),
    /// Reference to the immutable entry base of a staged `inout` parameter (`old(p)` in `via`).
    OldBase(String),
    IntCast {
        from_ty: VirType,
        to_ty: VirType,
        checked: bool,
        expr: Box<VirExpr>,
    },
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
// Multi-backend boundary freeze & capability audit
// ---------------------------------------------------------------------------

/// Target backend for VIR multi-backend boundary classification and audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirBackendTarget {
    Rust,
    Wasm,
    C11Oracle,
    C11,
}

/// Scalar wire representation at the raw `wasm32-unknown-unknown` C-ABI boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirWasmScalarKind {
    Unit,
    BoolAsI32,
    U64,
    I64,
}

/// Exported WASM parameter metadata including optional `Checked<T, P>` predicate guard.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirWasmExportParam {
    pub name: String,
    pub abi: VirWasmScalarKind,
    pub checked_pred: Option<String>,
}

/// One public function or `@verify` wrapper exportable across the WASM scalar ABI.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirWasmExportEntry {
    pub vir_name: String,
    pub wasm_export_name: String,
    pub is_wrapper: bool,
    pub params: Vec<VirWasmExportParam>,
    pub ret: VirWasmScalarKind,
    pub ret_checked_pred: Option<String>,
    pub requires_checked_validation: bool,
}

/// Public item excluded from raw backend ABI export with an explicit reason.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirNonAbiItem {
    pub name: String,
    pub reason: String,
}

/// Deterministic multi-backend capability and ABI boundary report for a [`VirModule`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VirBackendBoundaryReport {
    pub vir_version: String,
    pub vir_digest: String,
    pub target: VirBackendTarget,
    pub execution_dependencies: Vec<String>,
    pub integer_representation_notes: Vec<String>,
    pub wasm_exports: Vec<VirWasmExportEntry>,
    pub non_abi_items: Vec<VirNonAbiItem>,
}

/// Inspect `module` and classify backend dependencies, integer representations,
/// WASM scalar ABI exports, and non-ABI items for `target`.
pub fn check_backend_boundary(
    module: &VirModule,
    target: VirBackendTarget,
) -> VirBackendBoundaryReport {
    let vir_version = module.vir_version.clone();
    let vir_digest = module.digest();
    let int_reprs = collect_module_int_reprs(module);
    let has_bool = match target {
        VirBackendTarget::C11 => module_uses_bool_anywhere(module),
        _ => module_uses_bool(module),
    };

    let execution_dependencies = match target {
        VirBackendTarget::Rust => vec![
            format!("vouch-vir ({vir_version})"),
            "vouch-codegen-rust".to_string(),
            "vouch-rt (no_std + alloc)".to_string(),
            "rustc (--edition 2024)".to_string(),
        ],
        VirBackendTarget::Wasm => vec![
            format!("vouch-vir ({vir_version})"),
            "vouch-codegen-rust (wasm32)".to_string(),
            "vouch-rt (no_std + alloc)".to_string(),
            "rustc --target wasm32-unknown-unknown (--crate-type cdylib, --edition 2024)"
                .to_string(),
        ],
        VirBackendTarget::C11Oracle => vec![
            format!("vouch-vir ({vir_version})"),
            "vouch-codegen-c (vouch-c11-abi-v1)".to_string(),
            "ISO C11 compiler (-std=c11, <stdbool.h>, <stddef.h>, <stdint.h>)".to_string(),
        ],
        VirBackendTarget::C11 => {
            let mut deps = vec![
                format!("vouch-vir ({vir_version})"),
                "vouch-codegen-c (Route B v1, vouch-c11-abi-v1)".to_string(),
                "ISO C11 compiler (-std=c11, <stdbool.h>, <stddef.h>, <stdint.h>, <stdlib.h> / VOUCH_C11_TRAP)"
                    .to_string(),
            ];
            if int_reprs.contains(&VirIntRepr::BigInt)
                || int_reprs.contains(&VirIntRepr::CheckedI64)
            {
                deps.push(
                    "C11 Int/i64 finite-width boundary: mathematical Int (BigInt) and CheckedI64 lower to signed 64-bit int64_t (<prefix>_int_t) with checked arithmetic (<prefix>_i64_checked_*); soundness holds up to explicit VOUCH_C11_TRAP() on signed 64-bit overflow, underflow, division/remainder by zero, or -INT64_MIN"
                        .to_string(),
                );
            }
            if module_uses_checked(module) {
                deps.push(
                    "C11 Checked<T, P> encapsulation: struct `.value` is readable in C11; external C callers must construct Checked values via `<prefix>_<checked>_check(...)` rather than raw struct literals"
                        .to_string(),
                );
            }
            deps
        }
    };

    let integer_representation_notes = build_int_repr_notes(target, &int_reprs, has_bool);

    let mut wasm_exports = Vec::new();
    let mut non_abi_items = Vec::new();

    match target {
        VirBackendTarget::Rust => {
            // Safe Rust codegen (`vouch_core`) supports the full VIR surface directly.
        }
        VirBackendTarget::Wasm => {
            let superseded_raw_names: BTreeSet<&str> = module
                .wrappers
                .iter()
                .map(|w| w.raw_fn_name.as_str())
                .collect();
            let wrapper_names: BTreeSet<&str> =
                module.wrappers.iter().map(|w| w.name.as_str()).collect();
            let mut seen_export_names: BTreeSet<String> = BTreeSet::new();

            for f in &module.functions {
                if !f.is_pub {
                    continue;
                }
                if superseded_raw_names.contains(f.name.as_str())
                    || wrapper_names.contains(f.name.as_str())
                {
                    non_abi_items.push(VirNonAbiItem {
                        name: f.name.clone(),
                        reason: "superseded by @verify witness wrapper (unchecked raw helper is never exported)"
                            .to_string(),
                    });
                    continue;
                }
                match classify_wasm_callable(&f.name, false, &f.params, &f.ret_ty) {
                    Ok(entry) => {
                        if seen_export_names.insert(entry.wasm_export_name.clone()) {
                            wasm_exports.push(entry);
                        } else {
                            non_abi_items.push(VirNonAbiItem {
                                name: f.name.clone(),
                                reason: format!(
                                    "duplicate WASM export symbol '{}'",
                                    entry.wasm_export_name
                                ),
                            });
                        }
                    }
                    Err(item) => non_abi_items.push(item),
                }
            }

            for w in &module.wrappers {
                if !w.is_pub {
                    continue;
                }
                match classify_wasm_callable(&w.name, true, &w.params, &w.ret_ty) {
                    Ok(entry) => {
                        if seen_export_names.insert(entry.wasm_export_name.clone()) {
                            wasm_exports.push(entry);
                        } else {
                            non_abi_items.push(VirNonAbiItem {
                                name: w.name.clone(),
                                reason: format!(
                                    "duplicate WASM export symbol '{}'",
                                    entry.wasm_export_name
                                ),
                            });
                        }
                    }
                    Err(item) => non_abi_items.push(item),
                }
            }
        }
        VirBackendTarget::C11Oracle => {
            let superseded_raw_names: BTreeSet<&str> = module
                .wrappers
                .iter()
                .map(|w| w.raw_fn_name.as_str())
                .collect();
            let wrapper_names: BTreeSet<&str> =
                module.wrappers.iter().map(|w| w.name.as_str()).collect();

            for f in &module.functions {
                if !f.is_pub
                    || superseded_raw_names.contains(f.name.as_str())
                    || wrapper_names.contains(f.name.as_str())
                {
                    continue;
                }
                if let Some(reason) = c11_oracle_non_abi_reason(module, &f.params, &f.ret_ty) {
                    non_abi_items.push(VirNonAbiItem {
                        name: f.name.clone(),
                        reason,
                    });
                }
            }

            for w in &module.wrappers {
                if !w.is_pub {
                    continue;
                }
                if let Some(reason) = c11_oracle_non_abi_reason(module, &w.params, &w.ret_ty) {
                    non_abi_items.push(VirNonAbiItem {
                        name: w.name.clone(),
                        reason,
                    });
                }
            }
        }
        VirBackendTarget::C11 => {
            collect_c11_route_b_non_abi_items(module, &mut non_abi_items);
        }
    }

    VirBackendBoundaryReport {
        vir_version,
        vir_digest,
        target,
        execution_dependencies,
        integer_representation_notes,
        wasm_exports,
        non_abi_items,
    }
}

fn build_int_repr_notes(
    target: VirBackendTarget,
    reprs: &BTreeSet<VirIntRepr>,
    has_bool: bool,
) -> Vec<String> {
    let mut notes = Vec::new();
    match target {
        VirBackendTarget::Rust => {
            if reprs.contains(&VirIntRepr::BigInt) {
                notes.push(
                    "BigInt (`Int`): represented as `vouch_rt::Int` (`num_bigint::BigInt`) with truncated-toward-zero division/remainder and explicit zero-divisor panic."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU64) {
                notes.push(
                    "CheckedU64 (`u64`): represented as Rust `u64` with explicit checked arithmetic (`vouch_rt::u64_checked_*`)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU32) {
                notes.push(
                    "CheckedU32 (`u32`): represented as Rust `u32` with explicit checked arithmetic (`vouch_rt::u32_checked_*`)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU8) {
                notes.push(
                    "CheckedU8 (`u8`): represented as Rust `u8` with explicit checked arithmetic (`vouch_rt::u8_checked_*`)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI64) {
                notes.push(
                    "CheckedI64 (`i64`): represented as Rust `i64` with explicit checked arithmetic (`vouch_rt::i64_checked_*`)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI128) {
                notes.push(
                    "CheckedI128 (`i128`): represented as Rust `i128` with explicit checked arithmetic (`vouch_rt::i128_checked_*`)."
                        .to_string(),
                );
            }
            if notes.is_empty() {
                notes.push("No integer representations used in module.".to_string());
            }
        }
        VirBackendTarget::Wasm => {
            if reprs.contains(&VirIntRepr::CheckedU64) {
                notes.push(
                    "CheckedU64 (`u64`): crosses WASM scalar C-ABI as 64-bit unsigned `u64` (`i64` WASM value type); overflow/div-by-zero traps inside `vouch_core`."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU32) {
                notes.push(
                    "CheckedU32 (`u32`): executed inside `vouch_core` via `vouch_rt::u32_checked_*`; excluded from direct scalar WASM exports."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU8) {
                notes.push(
                    "CheckedU8 (`u8`): executed inside `vouch_core` via `vouch_rt::u8_checked_*`; excluded from direct scalar WASM exports."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI64) {
                notes.push(
                    "CheckedI64 (`i64`): crosses WASM scalar C-ABI as signed `i64`; overflow/div-by-zero traps inside `vouch_core`."
                        .to_string(),
                );
            }
            if has_bool {
                notes.push(
                    "Bool (`bool`): crosses WASM scalar C-ABI as `i32` (`BoolAsI32`: nonzero -> `true`, `0` -> `false` on input; `0`/`1` on return)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::BigInt) {
                notes.push(
                    "BigInt (`Int`): executed inside `vouch_core` via `vouch_rt::Int` (`no_std + alloc`); excluded from raw scalar WASM exports."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI128) {
                notes.push(
                    "CheckedI128 (`i128`): executed inside `vouch_core` via `vouch_rt::i128_checked_*`; excluded from direct scalar WASM exports."
                        .to_string(),
                );
            }
            if notes.is_empty() {
                notes.push(
                    "No integer or boolean scalar representations used in module.".to_string(),
                );
            }
        }
        VirBackendTarget::C11Oracle => {
            notes.push(
                "vouch-c11-abi-v1: `size_t` encodes static slice (`List`) and canonical map (`Map`) lengths with zero heap allocation."
                    .to_string(),
            );
            if reprs.contains(&VirIntRepr::BigInt) {
                notes.push(
                    "BigInt (`Int`): lowered to signed `int64_t` (`<prefix>_int_t`); static export fails closed with `IntOutOfI64Range` outside `i64::MIN..=i64::MAX`."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU64) {
                notes.push("CheckedU64 (`u64`): lowered to C11 `uint64_t`.".to_string());
            }
            if reprs.contains(&VirIntRepr::CheckedU32) {
                notes.push("CheckedU32 (`u32`): lowered to C11 `uint32_t`.".to_string());
            }
            if reprs.contains(&VirIntRepr::CheckedU8) {
                notes.push("CheckedU8 (`u8`): lowered to C11 `uint8_t`.".to_string());
            }
            if reprs.contains(&VirIntRepr::CheckedI64) {
                notes.push(
                    "CheckedI64 (`i64`): signed 64-bit integer fits C11 `int64_t`.".to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI128) {
                notes.push(
                    "CheckedI128 (`i128`): no `vouch-c11-abi-v1` representation (cannot be emitted as `int64_t`/`uint64_t`)."
                        .to_string(),
                );
            }
        }
        VirBackendTarget::C11 => {
            notes.push(
                "Route B v1 calling convention: C11 scalars (`()`, `bool`, `u64`, `u32`, `u8`, `Int`/`i64`, `Checked<Scalar, P>`) pass by value; read-only composites and slices (`Struct`, `Enum`, `Tuple`, `Option`, `List<T>`, `Bytes`, `Checked<Composite, P>`) pass by non-null `const T *`; fixed-value `inout` parameters (`InOutMut`) pass by non-null `T *`; all return values pass by value."
                    .to_string(),
            );
            if reprs.contains(&VirIntRepr::CheckedU64) {
                notes.push(
                    "CheckedU64 (`u64`): lowered to C11 `uint64_t` with portable explicit checked arithmetic (`<prefix>_u64_checked_*`); overflow or division/remainder by zero invokes `VOUCH_C11_TRAP()` (default `abort()`)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU32) {
                notes.push(
                    "CheckedU32 (`u32`): lowered to C11 `uint32_t` with portable explicit checked arithmetic (`<prefix>_u32_checked_*`); overflow or division/remainder by zero invokes `VOUCH_C11_TRAP()`."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedU8) {
                notes.push(
                    "CheckedU8 (`u8`): lowered to C11 `uint8_t` with portable explicit checked arithmetic (`<prefix>_u8_checked_*`); overflow or division/remainder by zero invokes `VOUCH_C11_TRAP()`."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::BigInt) {
                notes.push(
                    "BigInt (`Int`): lowered to signed 64-bit C11 `int64_t` (`<prefix>_int_t`) by value with portable checked arithmetic (`<prefix>_i64_checked_*`); literals outside `i64::MIN..=i64::MAX` fail closed at codegen (`IntOutOfI64Range`), and runtime overflow, underflow, division/remainder by zero, or `-INT64_MIN` invokes `VOUCH_C11_TRAP()` (finite-width soundness up to trap)."
                        .to_string(),
                );
            }
            if reprs.contains(&VirIntRepr::CheckedI64) {
                notes.push(
                    "CheckedI64 (`i64`): lowered to signed 64-bit C11 `int64_t` (`<prefix>_int_t`) by value with portable checked arithmetic (`<prefix>_i64_checked_*`); runtime overflow, underflow, division/remainder by zero, or `-INT64_MIN` invokes `VOUCH_C11_TRAP()`."
                        .to_string(),
                );
            }
            if has_bool {
                notes.push("Bool (`bool`): lowered to `<stdbool.h>` `bool`.".to_string());
            }
            if reprs.contains(&VirIntRepr::CheckedI128) {
                notes.push(
                    "CheckedI128 (`i128`): fail-closed rejected in Route B v1 (no portable ISO C11 128-bit integer)."
                        .to_string(),
                );
            }
        }
    }
    notes
}

fn classify_wasm_callable(
    name: &str,
    is_wrapper: bool,
    params: &[VirParam],
    ret_ty: &VirType,
) -> Result<VirWasmExportEntry, VirNonAbiItem> {
    if name == "memory" {
        return Err(VirNonAbiItem {
            name: name.to_string(),
            reason: "export symbol 'memory' is reserved by WASM linear memory".to_string(),
        });
    }

    let mut wasm_params = Vec::with_capacity(params.len());
    for p in params {
        if p.mode != VirPassMode::ByVal {
            return Err(VirNonAbiItem {
                name: name.to_string(),
                reason: format!(
                    "parameter '{}' uses {:?} passing mode (stays inside safe Rust `vouch_core`)",
                    p.name, p.mode
                ),
            });
        }
        let (abi, checked_pred) =
            classify_wasm_scalar_type(&p.ty).map_err(|why| VirNonAbiItem {
                name: name.to_string(),
                reason: format!("parameter '{}': {why}", p.name),
            })?;
        wasm_params.push(VirWasmExportParam {
            name: p.name.clone(),
            abi,
            checked_pred,
        });
    }

    let (ret, ret_checked_pred) =
        classify_wasm_scalar_type(ret_ty).map_err(|why| VirNonAbiItem {
            name: name.to_string(),
            reason: format!("return type: {why}"),
        })?;

    let requires_checked_validation = wasm_params.iter().any(|p| p.checked_pred.is_some());

    Ok(VirWasmExportEntry {
        vir_name: name.to_string(),
        wasm_export_name: name.to_string(),
        is_wrapper,
        params: wasm_params,
        ret,
        ret_checked_pred,
        requires_checked_validation,
    })
}

fn classify_wasm_scalar_type(ty: &VirType) -> Result<(VirWasmScalarKind, Option<String>), String> {
    match ty {
        VirType::Unit => Ok((VirWasmScalarKind::Unit, None)),
        VirType::Bool => Ok((VirWasmScalarKind::BoolAsI32, None)),
        VirType::Int(VirIntRepr::CheckedU64) => Ok((VirWasmScalarKind::U64, None)),
        VirType::Int(VirIntRepr::CheckedI64) => Ok((VirWasmScalarKind::I64, None)),
        VirType::Checked { inner, pred_fn } => match inner.as_ref() {
            VirType::Unit => Ok((VirWasmScalarKind::Unit, Some(pred_fn.clone()))),
            VirType::Bool => Ok((VirWasmScalarKind::BoolAsI32, Some(pred_fn.clone()))),
            VirType::Int(VirIntRepr::CheckedU64) => {
                Ok((VirWasmScalarKind::U64, Some(pred_fn.clone())))
            }
            VirType::Int(VirIntRepr::CheckedI64) => {
                Ok((VirWasmScalarKind::I64, Some(pred_fn.clone())))
            }
            other => Err(format!(
                "Checked<{}> with predicate '{pred_fn}' is not a scalar WASM C-ABI type",
                describe_vir_type(other)
            )),
        },
        VirType::Int(VirIntRepr::CheckedU32) => Err(
            "32-bit unsigned integer (`u32`) is not a scalar WASM C-ABI export type".to_string(),
        ),
        VirType::Int(VirIntRepr::CheckedU8) => {
            Err("8-bit unsigned integer (`u8`) is not a scalar WASM C-ABI export type".to_string())
        }
        VirType::Int(VirIntRepr::BigInt) => Err(
            "arbitrary-precision Int (`BigInt`) is not a scalar WASM C-ABI export type".to_string(),
        ),
        VirType::Int(VirIntRepr::CheckedI128) => {
            Err("128-bit integer (`i128`) is not a scalar WASM C-ABI export type".to_string())
        }
        VirType::Bytes => Err("Bytes type is not a scalar WASM C-ABI export type".to_string()),
        VirType::Tuple(_) => Err("Tuple type is not a scalar WASM C-ABI export type".to_string()),
        VirType::Option(_) => Err("Option type is not a scalar WASM C-ABI export type".to_string()),
        VirType::List(_) => Err("List type is not a scalar WASM C-ABI export type".to_string()),
        VirType::Map(_, _) => Err("Map type is not a scalar WASM C-ABI export type".to_string()),
        VirType::Struct(name) => Err(format!(
            "Struct '{name}' is not a scalar WASM C-ABI export type"
        )),
        VirType::Enum(name) => Err(format!(
            "Enum '{name}' is not a scalar WASM C-ABI export type"
        )),
    }
}

fn describe_vir_type(ty: &VirType) -> String {
    match ty {
        VirType::Unit => "()".to_string(),
        VirType::Bool => "bool".to_string(),
        VirType::Int(VirIntRepr::BigInt) => "Int".to_string(),
        VirType::Int(VirIntRepr::CheckedU64) => "u64".to_string(),
        VirType::Int(VirIntRepr::CheckedU32) => "u32".to_string(),
        VirType::Int(VirIntRepr::CheckedU8) => "u8".to_string(),
        VirType::Int(VirIntRepr::CheckedI64) => "i64".to_string(),
        VirType::Int(VirIntRepr::CheckedI128) => "i128".to_string(),
        VirType::Bytes => "Bytes".to_string(),
        VirType::Tuple(_) => "Tuple".to_string(),
        VirType::Option(_) => "Option".to_string(),
        VirType::List(_) => "List".to_string(),
        VirType::Map(_, _) => "Map".to_string(),
        VirType::Struct(n) => format!("Struct({n})"),
        VirType::Enum(n) => format!("Enum({n})"),
        VirType::Checked { inner, pred_fn } => {
            format!("Checked<{}, {pred_fn}>", describe_vir_type(inner))
        }
    }
}

fn c11_oracle_non_abi_reason(
    module: &VirModule,
    params: &[VirParam],
    ret_ty: &VirType,
) -> Option<String> {
    for p in params {
        if p.mode.is_mut_inout() {
            return Some(format!(
                "parameter '{}' uses mutating {:?} mode (requires value-adapted oracle for static C11 headers)",
                p.name, p.mode
            ));
        }
        if type_contains_i128(module, &p.ty, &mut BTreeSet::new()) {
            return Some(format!(
                "parameter '{}' uses CheckedI128 (`i128`), which has no `vouch-c11-abi-v1` layout",
                p.name
            ));
        }
    }
    if type_contains_i128(module, ret_ty, &mut BTreeSet::new()) {
        return Some(
            "return type uses CheckedI128 (`i128`), which has no `vouch-c11-abi-v1` layout"
                .to_string(),
        );
    }
    None
}

fn type_contains_i128(module: &VirModule, ty: &VirType, visited: &mut BTreeSet<String>) -> bool {
    match ty {
        VirType::Unit
        | VirType::Bool
        | VirType::Bytes
        | VirType::Int(
            VirIntRepr::BigInt
            | VirIntRepr::CheckedU64
            | VirIntRepr::CheckedU32
            | VirIntRepr::CheckedU8
            | VirIntRepr::CheckedI64,
        ) => false,
        VirType::Int(VirIntRepr::CheckedI128) => true,
        VirType::Tuple(ts) => ts.iter().any(|t| type_contains_i128(module, t, visited)),
        VirType::Option(inner) | VirType::List(inner) | VirType::Checked { inner, .. } => {
            type_contains_i128(module, inner, visited)
        }
        VirType::Map(k, v) => {
            type_contains_i128(module, k, visited) || type_contains_i128(module, v, visited)
        }
        VirType::Struct(name) => {
            if !visited.insert(format!("S:{name}")) {
                return false;
            }
            module.find_struct(name).is_some_and(|s| {
                s.fields
                    .iter()
                    .any(|(_, t)| type_contains_i128(module, t, visited))
            })
        }
        VirType::Enum(name) => {
            if !visited.insert(format!("E:{name}")) {
                return false;
            }
            module.find_enum(name).is_some_and(|e| {
                e.variants.iter().any(|(_, p)| {
                    p.as_ref()
                        .is_some_and(|t| type_contains_i128(module, t, visited))
                })
            })
        }
    }
}

fn collect_module_int_reprs(module: &VirModule) -> BTreeSet<VirIntRepr> {
    let mut reprs = BTreeSet::new();
    for s in &module.structs {
        for (_, t) in &s.fields {
            collect_type_int_reprs(t, &mut reprs);
        }
    }
    for e in &module.enums {
        for (_, p) in &e.variants {
            if let Some(t) = p {
                collect_type_int_reprs(t, &mut reprs);
            }
        }
    }
    for f in &module.functions {
        for p in &f.params {
            collect_type_int_reprs(&p.ty, &mut reprs);
        }
        collect_type_int_reprs(&f.ret_ty, &mut reprs);
        collect_expr_int_reprs(&f.body, &mut reprs);
    }
    for w in &module.wrappers {
        for p in &w.params {
            collect_type_int_reprs(&p.ty, &mut reprs);
        }
        collect_type_int_reprs(&w.ret_ty, &mut reprs);
        for sp in &w.staged_params {
            collect_type_int_reprs(&sp.ty, &mut reprs);
        }
        for via in [&w.candidate_via, &w.fallback_via].into_iter().flatten() {
            for arm in &via.arms {
                collect_pattern_int_reprs(&arm.pattern, &mut reprs);
                if let Some(g) = &arm.guard {
                    collect_expr_int_reprs(g, &mut reprs);
                }
                collect_expr_int_reprs(&arm.obs_expr, &mut reprs);
            }
        }
    }
    reprs
}

fn collect_type_int_reprs(ty: &VirType, reprs: &mut BTreeSet<VirIntRepr>) {
    match ty {
        VirType::Unit | VirType::Bool | VirType::Bytes | VirType::Struct(_) | VirType::Enum(_) => {}
        VirType::Int(r) => {
            reprs.insert(*r);
        }
        VirType::Tuple(elems) => {
            for e in elems {
                collect_type_int_reprs(e, reprs);
            }
        }
        VirType::Option(inner) | VirType::List(inner) | VirType::Checked { inner, .. } => {
            collect_type_int_reprs(inner, reprs);
        }
        VirType::Map(k, v) => {
            collect_type_int_reprs(k, reprs);
            collect_type_int_reprs(v, reprs);
        }
    }
}

fn collect_pattern_int_reprs(pat: &VirPattern, reprs: &mut BTreeSet<VirIntRepr>) {
    match pat {
        VirPattern::Wildcard
        | VirPattern::Bind(_)
        | VirPattern::BoolLit(_)
        | VirPattern::OptionNone => {}
        VirPattern::IntLit(_) => {
            reprs.insert(VirIntRepr::BigInt);
        }
        VirPattern::U64Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU64);
        }
        VirPattern::U32Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU32);
        }
        VirPattern::U8Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU8);
        }
        VirPattern::I64Lit(_) => {
            reprs.insert(VirIntRepr::CheckedI64);
        }
        VirPattern::I128Lit(_) => {
            reprs.insert(VirIntRepr::CheckedI128);
        }
        VirPattern::BytesLit(_) => {
            reprs.insert(VirIntRepr::CheckedU8);
        }
        VirPattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_int_reprs(p, reprs);
            }
        }
        VirPattern::OptionSome(inner) => collect_pattern_int_reprs(inner, reprs),
        VirPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_int_reprs(p, reprs);
            }
        }
    }
}

fn collect_stmt_int_reprs(stmt: &VirStmt, reprs: &mut BTreeSet<VirIntRepr>) {
    match stmt {
        VirStmt::Let { ty, value, .. } => {
            collect_type_int_reprs(ty, reprs);
            collect_expr_int_reprs(value, reprs);
        }
        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => {
            collect_expr_int_reprs(value, reprs);
        }
        VirStmt::MapSet { key, val, .. } => {
            collect_expr_int_reprs(key, reprs);
            collect_expr_int_reprs(val, reprs);
        }
        VirStmt::MapRemove { key, .. } => collect_expr_int_reprs(key, reprs),
        VirStmt::ListPush { elem, .. } => collect_expr_int_reprs(elem, reprs),
        VirStmt::ForList {
            elem_pat,
            list,
            body,
        } => {
            collect_pattern_int_reprs(elem_pat, reprs);
            collect_expr_int_reprs(list, reprs);
            for s in body {
                collect_stmt_int_reprs(s, reprs);
            }
        }
        VirStmt::ForBytes {
            elem_pat,
            bytes,
            body,
        } => {
            reprs.insert(VirIntRepr::CheckedU8);
            collect_pattern_int_reprs(elem_pat, reprs);
            collect_expr_int_reprs(bytes, reprs);
            for s in body {
                collect_stmt_int_reprs(s, reprs);
            }
        }
        VirStmt::ForMap {
            key_pat,
            val_pat,
            map,
            body,
        } => {
            collect_pattern_int_reprs(key_pat, reprs);
            collect_pattern_int_reprs(val_pat, reprs);
            collect_expr_int_reprs(map, reprs);
            for s in body {
                collect_stmt_int_reprs(s, reprs);
            }
        }
        VirStmt::Break | VirStmt::Continue => {}
    }
}

fn collect_expr_int_reprs(expr: &VirExpr, reprs: &mut BTreeSet<VirIntRepr>) {
    match expr {
        VirExpr::Unit | VirExpr::BoolLit(_) | VirExpr::Var(_) | VirExpr::OldBase(_) => {}
        VirExpr::IntLit(_) => {
            reprs.insert(VirIntRepr::BigInt);
        }
        VirExpr::U64Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU64);
        }
        VirExpr::U32Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU32);
        }
        VirExpr::U8Lit(_) => {
            reprs.insert(VirIntRepr::CheckedU8);
        }
        VirExpr::I64Lit(_) => {
            reprs.insert(VirIntRepr::CheckedI64);
        }
        VirExpr::I128Lit(_) => {
            reprs.insert(VirIntRepr::CheckedI128);
        }
        VirExpr::BytesLit(_) => {
            reprs.insert(VirIntRepr::CheckedU8);
        }
        VirExpr::IntCast {
            from_ty,
            to_ty,
            expr,
            ..
        } => {
            collect_type_int_reprs(from_ty, reprs);
            collect_type_int_reprs(to_ty, reprs);
            collect_expr_int_reprs(expr, reprs);
        }
        VirExpr::Unary {
            operand_ty, expr, ..
        } => {
            collect_type_int_reprs(operand_ty, reprs);
            collect_expr_int_reprs(expr, reprs);
        }
        VirExpr::Binary {
            operand_ty,
            lhs,
            rhs,
            ..
        } => {
            collect_type_int_reprs(operand_ty, reprs);
            collect_expr_int_reprs(lhs, reprs);
            collect_expr_int_reprs(rhs, reprs);
        }
        VirExpr::TupleLit(items) => {
            for it in items {
                collect_expr_int_reprs(it, reprs);
            }
        }
        VirExpr::TupleProj { tuple, .. } => collect_expr_int_reprs(tuple, reprs),
        VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => collect_expr_int_reprs(inner, reprs),
        VirExpr::OptionNone { elem_ty } => collect_type_int_reprs(elem_ty, reprs),
        VirExpr::ListLit { elem_ty, items } => {
            collect_type_int_reprs(elem_ty, reprs);
            for it in items {
                collect_expr_int_reprs(it, reprs);
            }
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_type_int_reprs(key_ty, reprs);
            collect_type_int_reprs(val_ty, reprs);
            for (k, v) in entries {
                collect_expr_int_reprs(k, reprs);
                collect_expr_int_reprs(v, reprs);
            }
        }
        VirExpr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_int_reprs(v, reprs);
            }
        }
        VirExpr::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_expr_int_reprs(p, reprs);
            }
        }
        VirExpr::Call { args, .. } => {
            for a in args {
                collect_expr_int_reprs(&a.expr, reprs);
            }
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_int_reprs(cond, reprs);
            collect_expr_int_reprs(then_branch, reprs);
            if let Some(eb) = else_branch {
                collect_expr_int_reprs(eb, reprs);
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            collect_expr_int_reprs(scrutinee, reprs);
            for arm in arms {
                collect_pattern_int_reprs(&arm.pattern, reprs);
                if let Some(g) = &arm.guard {
                    collect_expr_int_reprs(g, reprs);
                }
                collect_expr_int_reprs(&arm.body, reprs);
            }
        }
        VirExpr::Block { stmts, tail } => {
            for s in stmts {
                collect_stmt_int_reprs(s, reprs);
            }
            if let Some(t) = tail {
                collect_expr_int_reprs(t, reprs);
            }
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::BytesEmpty => {
                reprs.insert(VirIntRepr::CheckedU8);
            }
            VirContainerOp::BytesFromList(e) | VirContainerOp::BytesToList(e) => {
                reprs.insert(VirIntRepr::CheckedU8);
                collect_expr_int_reprs(e, reprs);
            }
            VirContainerOp::BytesLen(e) => {
                reprs.insert(VirIntRepr::CheckedU8);
                reprs.insert(VirIntRepr::BigInt);
                collect_expr_int_reprs(e, reprs);
            }
            VirContainerOp::BytesIsEmpty(e) => {
                reprs.insert(VirIntRepr::CheckedU8);
                collect_expr_int_reprs(e, reprs);
            }
            VirContainerOp::BytesGet { bytes, index } => {
                reprs.insert(VirIntRepr::CheckedU8);
                reprs.insert(VirIntRepr::BigInt);
                collect_expr_int_reprs(bytes, reprs);
                collect_expr_int_reprs(index, reprs);
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                reprs.insert(VirIntRepr::CheckedU8);
                reprs.insert(VirIntRepr::BigInt);
                collect_expr_int_reprs(bytes, reprs);
                collect_expr_int_reprs(start, reprs);
                collect_expr_int_reprs(end, reprs);
            }
            VirContainerOp::BytesEq { lhs, rhs } => {
                reprs.insert(VirIntRepr::CheckedU8);
                collect_expr_int_reprs(lhs, reprs);
                collect_expr_int_reprs(rhs, reprs);
            }
            VirContainerOp::ListConcat { lhs, rhs } => {
                collect_expr_int_reprs(lhs, reprs);
                collect_expr_int_reprs(rhs, reprs);
            }
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::MapLen(e) => {
                reprs.insert(VirIntRepr::BigInt);
                collect_expr_int_reprs(e, reprs);
            }
            VirContainerOp::ListIsEmpty(e)
            | VirContainerOp::MapIsEmpty(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => collect_expr_int_reprs(e, reprs),
            VirContainerOp::ListGet { list: a, index: b } => {
                reprs.insert(VirIntRepr::BigInt);
                collect_expr_int_reprs(a, reprs);
                collect_expr_int_reprs(b, reprs);
            }
            VirContainerOp::ListContains { list: a, elem: b }
            | VirContainerOp::ListPush { list: a, elem: b }
            | VirContainerOp::MapContains { map: a, key: b }
            | VirContainerOp::MapGet { map: a, key: b }
            | VirContainerOp::MapRemove { map: a, key: b } => {
                collect_expr_int_reprs(a, reprs);
                collect_expr_int_reprs(b, reprs);
            }
            VirContainerOp::MapInsert { map, key, val } => {
                collect_expr_int_reprs(map, reprs);
                collect_expr_int_reprs(key, reprs);
                collect_expr_int_reprs(val, reprs);
            }
            VirContainerOp::ListMap {
                list,
                param_ty,
                body,
                ..
            }
            | VirContainerOp::ListFilter {
                list,
                param_ty,
                body,
                ..
            } => {
                collect_expr_int_reprs(list, reprs);
                collect_type_int_reprs(param_ty, reprs);
                collect_expr_int_reprs(body, reprs);
            }
            VirContainerOp::ListFold {
                list,
                init,
                acc_ty,
                elem_ty,
                body,
                ..
            } => {
                collect_expr_int_reprs(list, reprs);
                collect_expr_int_reprs(init, reprs);
                collect_type_int_reprs(acc_ty, reprs);
                collect_type_int_reprs(elem_ty, reprs);
                collect_expr_int_reprs(body, reprs);
            }
            VirContainerOp::MapMapValues {
                map,
                key_ty,
                val_ty,
                body,
                ..
            } => {
                collect_expr_int_reprs(map, reprs);
                collect_type_int_reprs(key_ty, reprs);
                collect_type_int_reprs(val_ty, reprs);
                collect_expr_int_reprs(body, reprs);
            }
        },
        VirExpr::CheckedCheck { inner_ty, expr, .. }
        | VirExpr::CheckedFromProved { inner_ty, expr, .. }
        | VirExpr::CheckedValue { inner_ty, expr, .. } => {
            collect_type_int_reprs(inner_ty, reprs);
            collect_expr_int_reprs(expr, reprs);
        }
    }
}

fn module_uses_bool(module: &VirModule) -> bool {
    module
        .functions
        .iter()
        .any(|f| f.params.iter().any(|p| type_uses_bool(&p.ty)) || type_uses_bool(&f.ret_ty))
        || module
            .wrappers
            .iter()
            .any(|w| w.params.iter().any(|p| type_uses_bool(&p.ty)) || type_uses_bool(&w.ret_ty))
}

fn type_uses_bool(ty: &VirType) -> bool {
    match ty {
        VirType::Bool => true,
        VirType::Checked { inner, .. } => type_uses_bool(inner),
        VirType::Tuple(ts) => ts.iter().any(type_uses_bool),
        VirType::Option(inner) | VirType::List(inner) => type_uses_bool(inner),
        VirType::Map(k, v) => type_uses_bool(k) || type_uses_bool(v),
        _ => false,
    }
}

fn module_uses_bool_anywhere(module: &VirModule) -> bool {
    if module_uses_bool(module) {
        return true;
    }
    if module
        .structs
        .iter()
        .any(|s| s.fields.iter().any(|(_, t)| type_uses_bool(t)))
    {
        return true;
    }
    if module.enums.iter().any(|e| {
        e.variants
            .iter()
            .any(|(_, p)| p.as_ref().is_some_and(type_uses_bool))
    }) {
        return true;
    }
    module.functions.iter().any(|f| expr_uses_bool(&f.body))
}

fn pattern_uses_bool(pat: &VirPattern) -> bool {
    match pat {
        VirPattern::BoolLit(_) => true,
        VirPattern::Tuple(ps) => ps.iter().any(pattern_uses_bool),
        VirPattern::OptionSome(inner) => pattern_uses_bool(inner),
        VirPattern::EnumVariant { payload, .. } => {
            payload.as_deref().is_some_and(pattern_uses_bool)
        }
        _ => false,
    }
}

fn stmt_uses_bool(stmt: &VirStmt) -> bool {
    match stmt {
        VirStmt::Let { ty, value, .. } => type_uses_bool(ty) || expr_uses_bool(value),
        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => expr_uses_bool(value),
        VirStmt::MapSet { key, val, .. } => expr_uses_bool(key) || expr_uses_bool(val),
        VirStmt::MapRemove { key, .. } => expr_uses_bool(key),
        VirStmt::ListPush { elem, .. } => expr_uses_bool(elem),
        VirStmt::ForList {
            elem_pat,
            list,
            body,
        } => pattern_uses_bool(elem_pat) || expr_uses_bool(list) || body.iter().any(stmt_uses_bool),
        VirStmt::ForBytes {
            elem_pat,
            bytes,
            body,
        } => {
            pattern_uses_bool(elem_pat) || expr_uses_bool(bytes) || body.iter().any(stmt_uses_bool)
        }
        VirStmt::ForMap {
            key_pat,
            val_pat,
            map,
            body,
        } => {
            pattern_uses_bool(key_pat)
                || pattern_uses_bool(val_pat)
                || expr_uses_bool(map)
                || body.iter().any(stmt_uses_bool)
        }
        VirStmt::Break | VirStmt::Continue => false,
    }
}

fn expr_uses_bool(expr: &VirExpr) -> bool {
    match expr {
        VirExpr::BoolLit(_) => true,
        VirExpr::IntCast {
            from_ty,
            to_ty,
            expr,
            ..
        } => type_uses_bool(from_ty) || type_uses_bool(to_ty) || expr_uses_bool(expr),
        VirExpr::Unary {
            op,
            operand_ty,
            expr,
        } => matches!(op, VirUnaryOp::Not) || type_uses_bool(operand_ty) || expr_uses_bool(expr),
        VirExpr::Binary {
            op,
            operand_ty,
            lhs,
            rhs,
        } => {
            matches!(
                op,
                VirBinOp::Eq
                    | VirBinOp::Ne
                    | VirBinOp::Lt
                    | VirBinOp::Le
                    | VirBinOp::Gt
                    | VirBinOp::Ge
                    | VirBinOp::And
                    | VirBinOp::Or
            ) || type_uses_bool(operand_ty)
                || expr_uses_bool(lhs)
                || expr_uses_bool(rhs)
        }
        VirExpr::TupleLit(items) => items.iter().any(expr_uses_bool),
        VirExpr::TupleProj { tuple, .. } => expr_uses_bool(tuple),
        VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => expr_uses_bool(inner),
        VirExpr::OptionNone { elem_ty } => type_uses_bool(elem_ty),
        VirExpr::ListLit { elem_ty, items } => {
            type_uses_bool(elem_ty) || items.iter().any(expr_uses_bool)
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            type_uses_bool(key_ty)
                || type_uses_bool(val_ty)
                || entries
                    .iter()
                    .any(|(k, v)| expr_uses_bool(k) || expr_uses_bool(v))
        }
        VirExpr::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_uses_bool(v)),
        VirExpr::EnumVariant { payload, .. } => payload.as_deref().is_some_and(expr_uses_bool),
        VirExpr::Call { args, .. } => args.iter().any(|a| expr_uses_bool(&a.expr)),
        VirExpr::If { .. } => true,
        VirExpr::Match { scrutinee, arms } => {
            expr_uses_bool(scrutinee)
                || arms.iter().any(|arm| {
                    pattern_uses_bool(&arm.pattern)
                        || arm.guard.is_some()
                        || expr_uses_bool(&arm.body)
                })
        }
        VirExpr::Block { stmts, tail } => {
            stmts.iter().any(stmt_uses_bool) || tail.as_deref().is_some_and(expr_uses_bool)
        }
        VirExpr::CheckedCheck { inner_ty, expr, .. }
        | VirExpr::CheckedFromProved { inner_ty, expr, .. }
        | VirExpr::CheckedValue { inner_ty, expr, .. } => {
            type_uses_bool(inner_ty) || expr_uses_bool(expr)
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::BytesEmpty => false,
            VirContainerOp::BytesIsEmpty(_) | VirContainerOp::BytesEq { .. } => true,
            VirContainerOp::BytesFromList(e)
            | VirContainerOp::BytesLen(e)
            | VirContainerOp::BytesToList(e) => expr_uses_bool(e),
            VirContainerOp::BytesGet { bytes: a, index: b } => {
                expr_uses_bool(a) || expr_uses_bool(b)
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                expr_uses_bool(bytes) || expr_uses_bool(start) || expr_uses_bool(end)
            }
            VirContainerOp::ListIsEmpty(_)
            | VirContainerOp::MapIsEmpty(_)
            | VirContainerOp::ListContains { .. }
            | VirContainerOp::MapContains { .. } => true,
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::MapLen(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => expr_uses_bool(e),
            VirContainerOp::ListConcat { lhs: a, rhs: b }
            | VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::ListPush { list: a, elem: b }
            | VirContainerOp::MapGet { map: a, key: b }
            | VirContainerOp::MapRemove { map: a, key: b } => {
                expr_uses_bool(a) || expr_uses_bool(b)
            }
            VirContainerOp::MapInsert { map, key, val } => {
                expr_uses_bool(map) || expr_uses_bool(key) || expr_uses_bool(val)
            }
            VirContainerOp::ListMap {
                list,
                param_ty,
                body,
                ..
            }
            | VirContainerOp::ListFilter {
                list,
                param_ty,
                body,
                ..
            } => expr_uses_bool(list) || type_uses_bool(param_ty) || expr_uses_bool(body),
            VirContainerOp::ListFold {
                list,
                init,
                acc_ty,
                elem_ty,
                body,
                ..
            } => {
                expr_uses_bool(list)
                    || expr_uses_bool(init)
                    || type_uses_bool(acc_ty)
                    || type_uses_bool(elem_ty)
                    || expr_uses_bool(body)
            }
            VirContainerOp::MapMapValues {
                map,
                key_ty,
                val_ty,
                body,
                ..
            } => {
                expr_uses_bool(map)
                    || type_uses_bool(key_ty)
                    || type_uses_bool(val_ty)
                    || expr_uses_bool(body)
            }
        },
        _ => false,
    }
}

fn module_uses_checked(module: &VirModule) -> bool {
    if module
        .structs
        .iter()
        .any(|s| s.fields.iter().any(|(_, t)| type_uses_checked(t)))
    {
        return true;
    }
    if module.enums.iter().any(|e| {
        e.variants
            .iter()
            .any(|(_, p)| p.as_ref().is_some_and(type_uses_checked))
    }) {
        return true;
    }
    if module.functions.iter().any(|f| {
        f.params.iter().any(|p| type_uses_checked(&p.ty))
            || type_uses_checked(&f.ret_ty)
            || expr_uses_checked(&f.body)
    }) {
        return true;
    }
    module.wrappers.iter().any(|w| {
        w.params.iter().any(|p| type_uses_checked(&p.ty))
            || type_uses_checked(&w.ret_ty)
            || w.staged_params.iter().any(|sp| type_uses_checked(&sp.ty))
    })
}

fn type_uses_checked(ty: &VirType) -> bool {
    match ty {
        VirType::Checked { .. } => true,
        VirType::Tuple(ts) => ts.iter().any(type_uses_checked),
        VirType::Option(inner) | VirType::List(inner) => type_uses_checked(inner),
        VirType::Map(k, v) => type_uses_checked(k) || type_uses_checked(v),
        _ => false,
    }
}

fn stmt_uses_checked(stmt: &VirStmt) -> bool {
    match stmt {
        VirStmt::Let { ty, value, .. } => type_uses_checked(ty) || expr_uses_checked(value),
        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => expr_uses_checked(value),
        VirStmt::MapSet { key, val, .. } => expr_uses_checked(key) || expr_uses_checked(val),
        VirStmt::MapRemove { key, .. } => expr_uses_checked(key),
        VirStmt::ListPush { elem, .. } => expr_uses_checked(elem),
        VirStmt::ForList { list, body, .. } => {
            expr_uses_checked(list) || body.iter().any(stmt_uses_checked)
        }
        VirStmt::ForBytes { bytes, body, .. } => {
            expr_uses_checked(bytes) || body.iter().any(stmt_uses_checked)
        }
        VirStmt::ForMap { map, body, .. } => {
            expr_uses_checked(map) || body.iter().any(stmt_uses_checked)
        }
        VirStmt::Break | VirStmt::Continue => false,
    }
}

fn expr_uses_checked(expr: &VirExpr) -> bool {
    match expr {
        VirExpr::CheckedCheck { .. }
        | VirExpr::CheckedFromProved { .. }
        | VirExpr::CheckedValue { .. } => true,
        VirExpr::IntCast {
            from_ty,
            to_ty,
            expr,
            ..
        } => type_uses_checked(from_ty) || type_uses_checked(to_ty) || expr_uses_checked(expr),
        VirExpr::Unary {
            operand_ty, expr, ..
        } => type_uses_checked(operand_ty) || expr_uses_checked(expr),
        VirExpr::Binary {
            operand_ty,
            lhs,
            rhs,
            ..
        } => type_uses_checked(operand_ty) || expr_uses_checked(lhs) || expr_uses_checked(rhs),
        VirExpr::TupleLit(items) => items.iter().any(expr_uses_checked),
        VirExpr::TupleProj { tuple, .. } => expr_uses_checked(tuple),
        VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => expr_uses_checked(inner),
        VirExpr::OptionNone { elem_ty } => type_uses_checked(elem_ty),
        VirExpr::ListLit { elem_ty, items } => {
            type_uses_checked(elem_ty) || items.iter().any(expr_uses_checked)
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            type_uses_checked(key_ty)
                || type_uses_checked(val_ty)
                || entries
                    .iter()
                    .any(|(k, v)| expr_uses_checked(k) || expr_uses_checked(v))
        }
        VirExpr::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_uses_checked(v)),
        VirExpr::EnumVariant { payload, .. } => payload.as_deref().is_some_and(expr_uses_checked),
        VirExpr::Call { args, .. } => args.iter().any(|a| expr_uses_checked(&a.expr)),
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_checked(cond)
                || expr_uses_checked(then_branch)
                || else_branch.as_deref().is_some_and(expr_uses_checked)
        }
        VirExpr::Match { scrutinee, arms } => {
            expr_uses_checked(scrutinee)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_uses_checked)
                        || expr_uses_checked(&arm.body)
                })
        }
        VirExpr::Block { stmts, tail } => {
            stmts.iter().any(stmt_uses_checked) || tail.as_deref().is_some_and(expr_uses_checked)
        }
        _ => false,
    }
}

fn c11_route_b_allows_inout_type(ty: &VirType) -> bool {
    match ty {
        VirType::Unit
        | VirType::Bool
        | VirType::Int(
            VirIntRepr::CheckedU64
            | VirIntRepr::CheckedU32
            | VirIntRepr::CheckedU8
            | VirIntRepr::BigInt
            | VirIntRepr::CheckedI64,
        )
        | VirType::Tuple(_)
        | VirType::Option(_)
        | VirType::Struct(_)
        | VirType::Enum(_) => true,
        VirType::Checked { inner, .. } => c11_route_b_allows_inout_type(inner),
        VirType::Bytes
        | VirType::List(_)
        | VirType::Map(_, _)
        | VirType::Int(VirIntRepr::CheckedI128) => false,
    }
}

fn collect_c11_route_b_non_abi_items(module: &VirModule, out: &mut Vec<VirNonAbiItem>) {
    let mut raw_to_wrapper: std::collections::BTreeMap<&str, &str> =
        std::collections::BTreeMap::new();
    let mut seen_raw_fns: BTreeSet<&str> = BTreeSet::new();

    for w in &module.wrappers {
        raw_to_wrapper.insert(w.raw_fn_name.as_str(), w.name.as_str());
        out.push(VirNonAbiItem {
            name: w.name.clone(),
            reason: "@verify witness wrapper is unsupported in Route B v1 (deferred to v2)"
                .to_string(),
        });
    }

    for s in &module.structs {
        let mut reasons = Vec::new();
        let mut visited = BTreeSet::new();
        visited.insert(format!("S:{}", s.name));
        for (fname, fty) in &s.fields {
            c11_route_b_type_reasons(
                module,
                fty,
                &format!("field '{fname}'"),
                &mut visited,
                &mut reasons,
            );
        }
        if !reasons.is_empty() {
            out.push(VirNonAbiItem {
                name: s.name.clone(),
                reason: join_unique_reasons(reasons),
            });
        }
    }

    for e in &module.enums {
        let mut reasons = Vec::new();
        if e.variants.is_empty() {
            reasons.push("empty enum has no valid ISO C11 representation".to_string());
        }
        let mut visited = BTreeSet::new();
        visited.insert(format!("E:{}", e.name));
        for (vname, payload) in &e.variants {
            if let Some(pty) = payload {
                c11_route_b_type_reasons(
                    module,
                    pty,
                    &format!("variant '{vname}' payload"),
                    &mut visited,
                    &mut reasons,
                );
            }
        }
        if !reasons.is_empty() {
            out.push(VirNonAbiItem {
                name: e.name.clone(),
                reason: join_unique_reasons(reasons),
            });
        }
    }

    for f in &module.functions {
        let mut reasons = Vec::new();
        if let Some(wrapper_name) = raw_to_wrapper.get(f.name.as_str()) {
            seen_raw_fns.insert(f.name.as_str());
            reasons.push(format!(
                "raw helper for @verify witness wrapper '{wrapper_name}' is unsupported in Route B v1 (deferred to v2)"
            ));
        }
        for p in &f.params {
            match p.mode {
                VirPassMode::ByVal | VirPassMode::ByRef => {}
                VirPassMode::InOutMut => {
                    if !c11_route_b_allows_inout_type(&p.ty) {
                        reasons.push(format!(
                            "parameter '{}' uses InOutMut on '{}' which is unsupported in Route B v1 (requires heap/bounded buffer; deferred to v2)",
                            p.name,
                            describe_vir_type(&p.ty)
                        ));
                    }
                }
                VirPassMode::DeltaMapMut | VirPassMode::CowStageMut => {
                    reasons.push(format!(
                        "parameter '{}' uses unsupported passing mode {:?} in Route B v1 (deferred to v2)",
                        p.name, p.mode
                    ));
                }
            }
            c11_route_b_type_reasons(
                module,
                &p.ty,
                &format!("parameter '{}'", p.name),
                &mut BTreeSet::new(),
                &mut reasons,
            );
        }
        c11_route_b_type_reasons(
            module,
            &f.ret_ty,
            "return type",
            &mut BTreeSet::new(),
            &mut reasons,
        );
        c11_route_b_expr_reasons(module, &f.body, &mut reasons);
        if !reasons.is_empty() {
            out.push(VirNonAbiItem {
                name: f.name.clone(),
                reason: join_unique_reasons(reasons),
            });
        }
    }

    // Ensure every wrapper's raw_fn_name is reported even if absent from `module.functions`.
    for w in &module.wrappers {
        if !seen_raw_fns.contains(w.raw_fn_name.as_str()) {
            out.push(VirNonAbiItem {
                name: w.raw_fn_name.clone(),
                reason: format!(
                    "raw helper for @verify witness wrapper '{}' is unsupported in Route B v1 (deferred to v2)",
                    w.name
                ),
            });
        }
    }
}

fn join_unique_reasons(reasons: Vec<String>) -> String {
    let mut seen = BTreeSet::new();
    let mut ordered = Vec::new();
    for r in reasons {
        if seen.insert(r.clone()) {
            ordered.push(r);
        }
    }
    ordered.join("; ")
}

fn c11_route_b_type_reasons(
    module: &VirModule,
    ty: &VirType,
    ctx: &str,
    visited: &mut BTreeSet<String>,
    reasons: &mut Vec<String>,
) {
    match ty {
        VirType::Unit
        | VirType::Bool
        | VirType::Bytes
        | VirType::Int(
            VirIntRepr::CheckedU64
            | VirIntRepr::CheckedU32
            | VirIntRepr::CheckedU8
            | VirIntRepr::BigInt
            | VirIntRepr::CheckedI64,
        ) => {}
        VirType::Int(VirIntRepr::CheckedI128) => {
            reasons.push(format!(
                "{ctx}: CheckedI128 (`i128`) is unsupported in Route B v1"
            ));
        }
        VirType::List(elem) => {
            c11_route_b_type_reasons(module, elem, ctx, visited, reasons);
        }
        VirType::Map(_, _) => {
            reasons.push(format!(
                "{ctx}: Map<K, V> is unsupported in Route B v1 (deferred to v2)"
            ));
        }
        VirType::Tuple(ts) => {
            for t in ts {
                c11_route_b_type_reasons(module, t, ctx, visited, reasons);
            }
        }
        VirType::Option(inner) | VirType::Checked { inner, .. } => {
            c11_route_b_type_reasons(module, inner, ctx, visited, reasons);
        }
        VirType::Struct(name) => {
            if !visited.insert(format!("S:{name}")) {
                return;
            }
            if let Some(s) = module.find_struct(name) {
                for (_, fty) in &s.fields {
                    c11_route_b_type_reasons(module, fty, ctx, visited, reasons);
                }
            }
        }
        VirType::Enum(name) => {
            if !visited.insert(format!("E:{name}")) {
                return;
            }
            if let Some(e) = module.find_enum(name) {
                if e.variants.is_empty() {
                    reasons.push(format!(
                        "{ctx}: empty enum '{name}' is unsupported in Route B v1"
                    ));
                }
                for (_, p) in &e.variants {
                    if let Some(pty) = p {
                        c11_route_b_type_reasons(module, pty, ctx, visited, reasons);
                    }
                }
            }
        }
    }
}

fn c11_route_b_pattern_reasons(pat: &VirPattern, reasons: &mut Vec<String>) {
    match pat {
        VirPattern::Wildcard
        | VirPattern::Bind(_)
        | VirPattern::BoolLit(_)
        | VirPattern::U64Lit(_)
        | VirPattern::U32Lit(_)
        | VirPattern::U8Lit(_)
        | VirPattern::I64Lit(_)
        | VirPattern::BytesLit(_)
        | VirPattern::OptionNone => {}
        VirPattern::IntLit(s) => {
            if s.trim().parse::<i64>().is_err() {
                reasons.push(format!(
                    "pattern IntLit '{s}' is outside signed 64-bit C11 range (`IntOutOfI64Range`)"
                ));
            }
        }
        VirPattern::I128Lit(_) => {
            reasons.push("pattern I128Lit (`i128`) is unsupported in Route B v1".to_string());
        }
        VirPattern::Tuple(ps) => {
            for p in ps {
                c11_route_b_pattern_reasons(p, reasons);
            }
        }
        VirPattern::OptionSome(inner) => c11_route_b_pattern_reasons(inner, reasons),
        VirPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                c11_route_b_pattern_reasons(p, reasons);
            }
        }
    }
}

fn c11_route_b_stmt_reasons(module: &VirModule, stmt: &VirStmt, reasons: &mut Vec<String>) {
    match stmt {
        VirStmt::Let {
            name, ty, value, ..
        } => {
            c11_route_b_type_reasons(
                module,
                ty,
                &format!("local '{name}'"),
                &mut BTreeSet::new(),
                reasons,
            );
            c11_route_b_expr_reasons(module, value, reasons);
        }
        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => {
            c11_route_b_expr_reasons(module, value, reasons);
        }
        VirStmt::MapSet { key, val, .. } => {
            reasons
                .push("statement MapSet is unsupported in Route B v1 (deferred to v2)".to_string());
            c11_route_b_expr_reasons(module, key, reasons);
            c11_route_b_expr_reasons(module, val, reasons);
        }
        VirStmt::MapRemove { key, .. } => {
            reasons.push(
                "statement MapRemove is unsupported in Route B v1 (deferred to v2)".to_string(),
            );
            c11_route_b_expr_reasons(module, key, reasons);
        }
        VirStmt::ListPush { elem, .. } => {
            reasons.push(
                "statement ListPush is unsupported in Route B v1 (deferred to v2)".to_string(),
            );
            c11_route_b_expr_reasons(module, elem, reasons);
        }
        VirStmt::ForList {
            elem_pat,
            list,
            body,
        } => {
            c11_route_b_pattern_reasons(elem_pat, reasons);
            c11_route_b_expr_reasons(module, list, reasons);
            for s in body {
                c11_route_b_stmt_reasons(module, s, reasons);
            }
        }
        VirStmt::ForBytes {
            elem_pat,
            bytes,
            body,
        } => {
            c11_route_b_pattern_reasons(elem_pat, reasons);
            c11_route_b_expr_reasons(module, bytes, reasons);
            for s in body {
                c11_route_b_stmt_reasons(module, s, reasons);
            }
        }
        VirStmt::ForMap {
            key_pat,
            val_pat,
            map,
            body,
        } => {
            reasons
                .push("statement ForMap is unsupported in Route B v1 (deferred to v2)".to_string());
            c11_route_b_pattern_reasons(key_pat, reasons);
            c11_route_b_pattern_reasons(val_pat, reasons);
            c11_route_b_expr_reasons(module, map, reasons);
            for s in body {
                c11_route_b_stmt_reasons(module, s, reasons);
            }
        }
        VirStmt::Break | VirStmt::Continue => {}
    }
}

fn c11_route_b_expr_reasons(module: &VirModule, expr: &VirExpr, reasons: &mut Vec<String>) {
    match expr {
        VirExpr::Unit
        | VirExpr::BoolLit(_)
        | VirExpr::U64Lit(_)
        | VirExpr::U32Lit(_)
        | VirExpr::U8Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::BytesLit(_)
        | VirExpr::Var(_) => {}
        VirExpr::IntCast {
            from_ty,
            to_ty,
            expr,
            ..
        } => {
            c11_route_b_type_reasons(
                module,
                from_ty,
                "IntCast source",
                &mut BTreeSet::new(),
                reasons,
            );
            c11_route_b_type_reasons(
                module,
                to_ty,
                "IntCast target",
                &mut BTreeSet::new(),
                reasons,
            );
            c11_route_b_expr_reasons(module, expr, reasons);
        }
        VirExpr::IntLit(s) => {
            if s.trim().parse::<i64>().is_err() {
                reasons.push(format!(
                    "expression IntLit '{s}' is outside signed 64-bit C11 range (`IntOutOfI64Range`)"
                ));
            }
        }
        VirExpr::I128Lit(_) => {
            reasons.push("expression I128Lit (`i128`) is unsupported in Route B v1".to_string());
        }
        VirExpr::OldBase(_) => {
            reasons.push("expression OldBase is unsupported in Route B v1".to_string());
        }
        VirExpr::Unary {
            op,
            operand_ty,
            expr,
        } => {
            c11_route_b_type_reasons(
                module,
                operand_ty,
                "unary operand",
                &mut BTreeSet::new(),
                reasons,
            );
            match op {
                VirUnaryOp::Neg => {
                    if !matches!(
                        operand_ty,
                        VirType::Int(VirIntRepr::BigInt | VirIntRepr::CheckedI64)
                    ) {
                        reasons.push(format!(
                            "expression Unary::Neg on '{}' is unsupported in Route B v1 (only Int/i64 supported)",
                            describe_vir_type(operand_ty)
                        ));
                    } else if matches!(
                        expr.as_ref(),
                        VirExpr::IntLit(s) if s.trim() == "9223372036854775808"
                    ) {
                        return;
                    }
                }
                VirUnaryOp::Not if *operand_ty != VirType::Bool => {
                    reasons.push(format!(
                        "expression Unary::Not on non-bool operand '{}' is unsupported in Route B v1",
                        describe_vir_type(operand_ty)
                    ));
                }
                VirUnaryOp::Not => {}
            }
            c11_route_b_expr_reasons(module, expr, reasons);
        }
        VirExpr::Binary {
            op,
            operand_ty,
            lhs,
            rhs,
        } => {
            c11_route_b_type_reasons(
                module,
                operand_ty,
                "binary operand",
                &mut BTreeSet::new(),
                reasons,
            );
            match op {
                VirBinOp::Add
                | VirBinOp::Sub
                | VirBinOp::Mul
                | VirBinOp::Div
                | VirBinOp::Mod
                | VirBinOp::Lt
                | VirBinOp::Le
                | VirBinOp::Gt
                | VirBinOp::Ge
                    if !matches!(
                        operand_ty,
                        VirType::Int(
                            VirIntRepr::CheckedU64
                                | VirIntRepr::CheckedU32
                                | VirIntRepr::CheckedU8
                                | VirIntRepr::BigInt
                                | VirIntRepr::CheckedI64
                        )
                    ) =>
                {
                    reasons.push(format!(
                        "binary operator {:?} on '{}' is unsupported in Route B v1 (only u64/u32/u8/Int/i64 supported)",
                        op,
                        describe_vir_type(operand_ty)
                    ));
                }
                VirBinOp::And | VirBinOp::Or if *operand_ty != VirType::Bool => {
                    reasons.push(format!(
                        "logical operator {:?} on non-bool '{}' is unsupported in Route B v1",
                        op,
                        describe_vir_type(operand_ty)
                    ));
                }
                _ => {}
            }
            c11_route_b_expr_reasons(module, lhs, reasons);
            c11_route_b_expr_reasons(module, rhs, reasons);
        }
        VirExpr::TupleLit(items) => {
            for item in items {
                c11_route_b_expr_reasons(module, item, reasons);
            }
        }
        VirExpr::TupleProj { tuple, .. } => c11_route_b_expr_reasons(module, tuple, reasons),
        VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => c11_route_b_expr_reasons(module, inner, reasons),
        VirExpr::OptionNone { elem_ty } => {
            c11_route_b_type_reasons(
                module,
                elem_ty,
                "OptionNone element",
                &mut BTreeSet::new(),
                reasons,
            );
        }
        VirExpr::ListLit { elem_ty, items } => {
            if !items.is_empty() {
                reasons.push(
                    "non-empty expression ListLit is unsupported in Route B v1 (zero-heap C11)"
                        .to_string(),
                );
            }
            c11_route_b_type_reasons(
                module,
                elem_ty,
                "ListLit element",
                &mut BTreeSet::new(),
                reasons,
            );
            for item in items {
                c11_route_b_expr_reasons(module, item, reasons);
            }
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            reasons.push(
                "expression MapLit is unsupported in Route B v1 (deferred to v2)".to_string(),
            );
            c11_route_b_type_reasons(module, key_ty, "MapLit key", &mut BTreeSet::new(), reasons);
            c11_route_b_type_reasons(
                module,
                val_ty,
                "MapLit value",
                &mut BTreeSet::new(),
                reasons,
            );
            for (k, v) in entries {
                c11_route_b_expr_reasons(module, k, reasons);
                c11_route_b_expr_reasons(module, v, reasons);
            }
        }
        VirExpr::StructLit { fields, .. } => {
            for (_, v) in fields {
                c11_route_b_expr_reasons(module, v, reasons);
            }
        }
        VirExpr::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                c11_route_b_expr_reasons(module, p, reasons);
            }
        }
        VirExpr::Call { args, .. } => {
            for arg in args {
                if !matches!(
                    arg.pass_mode,
                    VirPassMode::ByVal | VirPassMode::ByRef | VirPassMode::InOutMut
                ) {
                    reasons.push(format!(
                        "call argument uses unsupported passing mode {:?} in Route B v1",
                        arg.pass_mode
                    ));
                }
                c11_route_b_expr_reasons(module, &arg.expr, reasons);
            }
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            c11_route_b_expr_reasons(module, cond, reasons);
            c11_route_b_expr_reasons(module, then_branch, reasons);
            if let Some(eb) = else_branch {
                c11_route_b_expr_reasons(module, eb, reasons);
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            c11_route_b_expr_reasons(module, scrutinee, reasons);
            for arm in arms {
                c11_route_b_pattern_reasons(&arm.pattern, reasons);
                if let Some(g) = &arm.guard {
                    c11_route_b_expr_reasons(module, g, reasons);
                }
                c11_route_b_expr_reasons(module, &arm.body, reasons);
            }
        }
        VirExpr::Block { stmts, tail } => {
            for s in stmts {
                c11_route_b_stmt_reasons(module, s, reasons);
            }
            if let Some(t) = tail {
                c11_route_b_expr_reasons(module, t, reasons);
            }
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::BytesEmpty => {}
            VirContainerOp::BytesFromList(expr)
            | VirContainerOp::BytesLen(expr)
            | VirContainerOp::BytesIsEmpty(expr)
            | VirContainerOp::BytesToList(expr) => {
                c11_route_b_expr_reasons(module, expr, reasons);
            }
            VirContainerOp::BytesGet { bytes, index } => {
                c11_route_b_expr_reasons(module, bytes, reasons);
                c11_route_b_expr_reasons(module, index, reasons);
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                c11_route_b_expr_reasons(module, bytes, reasons);
                c11_route_b_expr_reasons(module, start, reasons);
                c11_route_b_expr_reasons(module, end, reasons);
            }
            VirContainerOp::BytesEq { lhs, rhs } => {
                c11_route_b_expr_reasons(module, lhs, reasons);
                c11_route_b_expr_reasons(module, rhs, reasons);
            }
            VirContainerOp::ListLen(list)
            | VirContainerOp::ListIsEmpty(list)
            | VirContainerOp::ListSumInt(list) => {
                c11_route_b_expr_reasons(module, list, reasons);
            }
            VirContainerOp::ListGet { list, index } => {
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, index, reasons);
            }
            VirContainerOp::ListContains { list, elem } => {
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, elem, reasons);
            }
            VirContainerOp::ListConcat { lhs, rhs } => {
                reasons.push(
                    "ContainerOp::ListConcat is unsupported in Route B v1 (allocating; deferred to v2)"
                        .to_string(),
                );
                c11_route_b_expr_reasons(module, lhs, reasons);
                c11_route_b_expr_reasons(module, rhs, reasons);
            }
            VirContainerOp::ListPush { list, elem } => {
                reasons.push(
                    "ContainerOp::ListPush is unsupported in Route B v1 (allocating; deferred to v2)"
                        .to_string(),
                );
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, elem, reasons);
            }
            VirContainerOp::ListMap { list, body, .. } => {
                reasons.push(
                    "ContainerOp::ListMap is unsupported in Route B v1 (allocating; deferred to v2)"
                        .to_string(),
                );
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, body, reasons);
            }
            VirContainerOp::ListFilter { list, body, .. } => {
                reasons.push(
                    "ContainerOp::ListFilter is unsupported in Route B v1 (allocating; deferred to v2)"
                        .to_string(),
                );
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, body, reasons);
            }
            VirContainerOp::ListFold {
                list, init, body, ..
            } => {
                reasons.push(
                    "ContainerOp::ListFold is unsupported in Route B v1 (closure; deferred to v2)"
                        .to_string(),
                );
                c11_route_b_expr_reasons(module, list, reasons);
                c11_route_b_expr_reasons(module, init, reasons);
                c11_route_b_expr_reasons(module, body, reasons);
            }
            VirContainerOp::MapLen(m)
            | VirContainerOp::MapIsEmpty(m)
            | VirContainerOp::MapKeys(m)
            | VirContainerOp::MapValues(m) => {
                reasons.push(
                    "Map ContainerOp is unsupported in Route B v1 (deferred to v2)".to_string(),
                );
                c11_route_b_expr_reasons(module, m, reasons);
            }
            VirContainerOp::MapContains { map, key }
            | VirContainerOp::MapGet { map, key }
            | VirContainerOp::MapRemove { map, key } => {
                reasons.push(
                    "Map ContainerOp is unsupported in Route B v1 (deferred to v2)".to_string(),
                );
                c11_route_b_expr_reasons(module, map, reasons);
                c11_route_b_expr_reasons(module, key, reasons);
            }
            VirContainerOp::MapInsert { map, key, val } => {
                reasons.push(
                    "Map ContainerOp is unsupported in Route B v1 (deferred to v2)".to_string(),
                );
                c11_route_b_expr_reasons(module, map, reasons);
                c11_route_b_expr_reasons(module, key, reasons);
                c11_route_b_expr_reasons(module, val, reasons);
            }
            VirContainerOp::MapMapValues { map, body, .. } => {
                reasons.push(
                    "Map ContainerOp is unsupported in Route B v1 (deferred to v2)".to_string(),
                );
                c11_route_b_expr_reasons(module, map, reasons);
                c11_route_b_expr_reasons(module, body, reasons);
            }
        },
        VirExpr::CheckedCheck { inner_ty, expr, .. }
        | VirExpr::CheckedFromProved { inner_ty, expr, .. }
        | VirExpr::CheckedValue { inner_ty, expr, .. } => {
            c11_route_b_type_reasons(
                module,
                inner_ty,
                "Checked inner type",
                &mut BTreeSet::new(),
                reasons,
            );
            c11_route_b_expr_reasons(module, expr, reasons);
        }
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

    fn u8(&mut self, n: u8) {
        self.hasher.update([n]);
    }

    fn u32(&mut self, n: u32) {
        self.hasher.update(n.to_le_bytes());
    }

    fn i64(&mut self, n: i64) {
        self.hasher.update(n.to_le_bytes());
    }

    fn i128(&mut self, n: i128) {
        self.hasher.update(n.to_le_bytes());
    }

    fn bytes(&mut self, bs: &[u8]) {
        self.len(bs.len());
        self.hasher.update(bs);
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
        VirIntRepr::CheckedU32 => h.tag("CheckedU32"),
        VirIntRepr::CheckedU8 => h.tag("CheckedU8"),
        VirIntRepr::CheckedI64 => h.tag("CheckedI64"),
        VirIntRepr::CheckedI128 => h.tag("CheckedI128"),
    }
}

fn hash_ty(ty: &VirType, h: &mut CanonicalHasher) {
    match ty {
        VirType::Unit => h.tag("TyUnit"),
        VirType::Bool => h.tag("TyBool"),
        VirType::Bytes => h.tag("TyBytes"),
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
        VirPattern::U32Lit(n) => {
            h.tag("PatU32");
            h.u32(*n);
        }
        VirPattern::U8Lit(n) => {
            h.tag("PatU8");
            h.u8(*n);
        }
        VirPattern::I64Lit(n) => {
            h.tag("PatI64");
            h.i64(*n);
        }
        VirPattern::I128Lit(n) => {
            h.tag("PatI128");
            h.i128(*n);
        }
        VirPattern::BytesLit(bs) => {
            h.tag("PatBytes");
            h.bytes(bs);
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
        VirStmt::ForBytes {
            elem_pat,
            bytes,
            body,
        } => {
            h.tag("StmtForBytes");
            hash_pattern(elem_pat, h);
            hash_expr(bytes, h);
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
        VirContainerOp::BytesEmpty => h.tag("OpBytesEmpty"),
        VirContainerOp::BytesFromList(list) => {
            h.tag("OpBytesFromList");
            hash_expr(list, h);
        }
        VirContainerOp::BytesLen(bytes) => {
            h.tag("OpBytesLen");
            hash_expr(bytes, h);
        }
        VirContainerOp::BytesIsEmpty(bytes) => {
            h.tag("OpBytesIsEmpty");
            hash_expr(bytes, h);
        }
        VirContainerOp::BytesGet { bytes, index } => {
            h.tag("OpBytesGet");
            hash_expr(bytes, h);
            hash_expr(index, h);
        }
        VirContainerOp::BytesSlice { bytes, start, end } => {
            h.tag("OpBytesSlice");
            hash_expr(bytes, h);
            hash_expr(start, h);
            hash_expr(end, h);
        }
        VirContainerOp::BytesToList(bytes) => {
            h.tag("OpBytesToList");
            hash_expr(bytes, h);
        }
        VirContainerOp::BytesEq { lhs, rhs } => {
            h.tag("OpBytesEq");
            hash_expr(lhs, h);
            hash_expr(rhs, h);
        }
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
        VirExpr::U32Lit(n) => {
            h.tag("ExprU32");
            h.u32(*n);
        }
        VirExpr::U8Lit(n) => {
            h.tag("ExprU8");
            h.u8(*n);
        }
        VirExpr::I64Lit(n) => {
            h.tag("ExprI64");
            h.i64(*n);
        }
        VirExpr::I128Lit(n) => {
            h.tag("ExprI128");
            h.i128(*n);
        }
        VirExpr::BytesLit(bs) => {
            h.tag("ExprBytes");
            h.bytes(bs);
        }
        VirExpr::Var(name) => {
            h.tag("ExprVar");
            h.str(name);
        }
        VirExpr::OldBase(name) => {
            h.tag("ExprOldBase");
            h.str(name);
        }
        VirExpr::IntCast {
            from_ty,
            to_ty,
            checked,
            expr,
        } => {
            h.tag("ExprIntCast");
            hash_ty(from_ty, h);
            hash_ty(to_ty, h);
            h.bool(*checked);
            hash_expr(expr, h);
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
        assert_eq!(VIR_VERSION, "vir-s3-v0");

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

    #[test]
    fn backend_boundary_classifies_scalar_checked_non_abi_and_wrapper_supersession() {
        let checked_u64 = VirType::Checked {
            inner: Box::new(VirType::u64()),
            pred_fn: "is_nonzero_u64".to_string(),
        };

        let mut module = VirModule::with_wrappers(
            vec![],
            vec![],
            vec![
                // Private predicate helper: not exported, not listed in non_abi_items.
                VirFn {
                    is_pub: false,
                    name: "is_nonzero_u64".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::Bool,
                    body: VirExpr::Binary {
                        op: VirBinOp::Ne,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::U64Lit(0)),
                    },
                },
                // Exportable plain scalar function (`u64`, `i64`, `bool`, `()`).
                VirFn {
                    is_pub: true,
                    name: "scalar_mix".to_string(),
                    params: vec![
                        VirParam {
                            name: "a".to_string(),
                            ty: VirType::u64(),
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "b".to_string(),
                            ty: VirType::i64(),
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "flag".to_string(),
                            ty: VirType::Bool,
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "u".to_string(),
                            ty: VirType::Unit,
                            mode: VirPassMode::ByVal,
                        },
                    ],
                    ret_ty: VirType::Bool,
                    body: VirExpr::Var("flag".to_string()),
                },
                // Exportable Checked<u64, is_nonzero_u64> param + return.
                VirFn {
                    is_pub: true,
                    name: "checked_step".to_string(),
                    params: vec![VirParam {
                        name: "n".to_string(),
                        ty: checked_u64.clone(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: checked_u64.clone(),
                    body: VirExpr::Var("n".to_string()),
                },
                // Non-ABI: BigInt + List + inout Map.
                VirFn {
                    is_pub: true,
                    name: "big_sum".to_string(),
                    params: vec![VirParam {
                        name: "xs".to_string(),
                        ty: VirType::List(Box::new(VirType::big_int())),
                        mode: VirPassMode::ByRef,
                    }],
                    ret_ty: VirType::big_int(),
                    body: VirExpr::ContainerOp(VirContainerOp::ListSumInt(Box::new(VirExpr::Var(
                        "xs".to_string(),
                    )))),
                },
                // Public raw helper superseded by @verify wrapper below: must NEVER export!
                VirFn {
                    is_pub: true,
                    name: "guarded_add__raw".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::u64(),
                    body: VirExpr::Var("x".to_string()),
                },
            ],
            vec![
                VirWitnessWrapper {
                    is_pub: true,
                    name: "guarded_add".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::u64(),
                    raw_fn_name: "guarded_add__raw".to_string(),
                    fallback_fn_name: "guarded_add_fb".to_string(),
                    fallback_staged_fn_name: None,
                    witness_fn_name: "guarded_add_w".to_string(),
                    witness_param_modes: vec![VirPassMode::ByVal, VirPassMode::ByVal],
                    staged_params: vec![],
                    candidate_via: None,
                    fallback_via: None,
                },
                VirWitnessWrapper {
                    is_pub: true,
                    name: "mutate_map".to_string(),
                    params: vec![VirParam {
                        name: "m".to_string(),
                        ty: VirType::Map(Box::new(VirType::u64()), Box::new(VirType::big_int())),
                        mode: VirPassMode::InOutMut,
                    }],
                    ret_ty: VirType::Unit,
                    raw_fn_name: "mutate_map__raw".to_string(),
                    fallback_fn_name: "mutate_map_fb".to_string(),
                    fallback_staged_fn_name: None,
                    witness_fn_name: "mutate_map_w".to_string(),
                    witness_param_modes: vec![VirPassMode::ByRef],
                    staged_params: vec![],
                    candidate_via: None,
                    fallback_via: None,
                },
            ],
        );

        let wasm_report = check_backend_boundary(&module, VirBackendTarget::Wasm);
        assert_eq!(wasm_report.vir_version, VIR_VERSION);
        assert_eq!(wasm_report.vir_digest, module.digest());
        assert_eq!(wasm_report.target, VirBackendTarget::Wasm);
        assert!(
            wasm_report
                .execution_dependencies
                .iter()
                .any(|d| d.contains("wasm32-unknown-unknown"))
        );
        assert!(
            wasm_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("BigInt"))
        );
        assert!(
            wasm_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("CheckedU64"))
        );
        assert!(
            wasm_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("CheckedI64"))
        );

        let export_names: Vec<&str> = wasm_report
            .wasm_exports
            .iter()
            .map(|e| e.wasm_export_name.as_str())
            .collect();
        assert_eq!(
            export_names,
            vec!["scalar_mix", "checked_step", "guarded_add"]
        );
        assert!(!export_names.contains(&"guarded_add__raw"));

        let scalar_entry = &wasm_report.wasm_exports[0];
        assert!(!scalar_entry.is_wrapper);
        assert!(!scalar_entry.requires_checked_validation);
        assert_eq!(scalar_entry.ret, VirWasmScalarKind::BoolAsI32);
        assert_eq!(scalar_entry.params[0].abi, VirWasmScalarKind::U64);
        assert_eq!(scalar_entry.params[1].abi, VirWasmScalarKind::I64);
        assert_eq!(scalar_entry.params[2].abi, VirWasmScalarKind::BoolAsI32);
        assert_eq!(scalar_entry.params[3].abi, VirWasmScalarKind::Unit);

        let checked_entry = &wasm_report.wasm_exports[1];
        assert!(checked_entry.requires_checked_validation);
        assert_eq!(
            checked_entry.params[0].checked_pred.as_deref(),
            Some("is_nonzero_u64")
        );
        assert_eq!(
            checked_entry.ret_checked_pred.as_deref(),
            Some("is_nonzero_u64")
        );
        assert_eq!(checked_entry.ret, VirWasmScalarKind::U64);

        let wrapper_entry = &wasm_report.wasm_exports[2];
        assert!(wrapper_entry.is_wrapper);
        assert!(!wrapper_entry.requires_checked_validation);

        let non_abi_names: Vec<&str> = wasm_report
            .non_abi_items
            .iter()
            .map(|i| i.name.as_str())
            .collect();
        assert!(non_abi_names.contains(&"big_sum"));
        assert!(non_abi_names.contains(&"guarded_add__raw"));
        assert!(non_abi_names.contains(&"mutate_map"));

        let rust_report = check_backend_boundary(&module, VirBackendTarget::Rust);
        assert_eq!(rust_report.target, VirBackendTarget::Rust);
        assert!(rust_report.wasm_exports.is_empty());
        assert!(rust_report.non_abi_items.is_empty());

        let c11_report = check_backend_boundary(&module, VirBackendTarget::C11Oracle);
        assert_eq!(c11_report.target, VirBackendTarget::C11Oracle);
        assert!(c11_report.wasm_exports.is_empty());
        assert!(
            c11_report
                .non_abi_items
                .iter()
                .any(|i| i.name == "mutate_map")
        );
        assert!(
            c11_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("IntOutOfI64Range"))
        );

        // Removing public flag from superseded raw helper omits it from non_abi_items cleanly.
        module.functions[4].is_pub = false;
        let wasm_report_priv = check_backend_boundary(&module, VirBackendTarget::Wasm);
        assert!(
            !wasm_report_priv
                .non_abi_items
                .iter()
                .any(|i| i.name == "guarded_add__raw")
        );
    }

    #[test]
    fn rb01_c11_route_b_boundary_accepts_pure_v0_and_reports_all_unsupported_constructs() {
        let checked_u64 = VirType::Checked {
            inner: Box::new(VirType::u64()),
            pred_fn: "is_nonzero".to_string(),
        };

        let pure_v0 = VirModule::new(
            vec![VirStructDecl {
                is_pub: true,
                name: "Pair".to_string(),
                fields: vec![
                    ("a".to_string(), VirType::u64()),
                    ("ok".to_string(), VirType::Bool),
                ],
            }],
            vec![VirEnumDecl {
                is_pub: true,
                name: "Choice".to_string(),
                variants: vec![
                    ("None".to_string(), None),
                    ("One".to_string(), Some(VirType::Struct("Pair".to_string()))),
                ],
            }],
            vec![
                VirFn {
                    is_pub: true,
                    name: "is_nonzero".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::Bool,
                    body: VirExpr::Binary {
                        op: VirBinOp::Ne,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::U64Lit(0)),
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "combine".to_string(),
                    params: vec![
                        VirParam {
                            name: "c".to_string(),
                            ty: VirType::Enum("Choice".to_string()),
                            mode: VirPassMode::ByRef,
                        },
                        VirParam {
                            name: "n".to_string(),
                            ty: checked_u64.clone(),
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "t".to_string(),
                            ty: VirType::Tuple(vec![VirType::u64(), VirType::Bool]),
                            mode: VirPassMode::ByRef,
                        },
                        VirParam {
                            name: "o".to_string(),
                            ty: VirType::Option(Box::new(VirType::u64())),
                            mode: VirPassMode::ByRef,
                        },
                    ],
                    ret_ty: VirType::u64(),
                    body: VirExpr::CheckedValue {
                        inner_ty: VirType::u64(),
                        pred_fn: "is_nonzero".to_string(),
                        expr: Box::new(VirExpr::Var("n".to_string())),
                    },
                },
            ],
        );

        let clean = check_backend_boundary(&pure_v0, VirBackendTarget::C11);
        assert_eq!(clean.target, VirBackendTarget::C11);
        assert_eq!(clean.vir_version, VIR_VERSION);
        assert_eq!(clean.vir_digest, pure_v0.digest());
        assert!(clean.wasm_exports.is_empty());
        assert!(
            clean.non_abi_items.is_empty(),
            "pure Route B v0 module must have empty non_abi_items, got: {:?}",
            clean.non_abi_items
        );
        assert!(
            clean
                .execution_dependencies
                .iter()
                .any(|d| d.contains("Route B v1, vouch-c11-abi-v1"))
        );
        assert!(
            clean
                .execution_dependencies
                .iter()
                .any(|d| d.contains("Checked<T, P> encapsulation") && d.contains(".value"))
        );
        assert!(
            clean
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("CheckedU64") && n.contains("VOUCH_C11_TRAP"))
        );
        assert!(
            clean
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("Bool (`bool`)"))
        );

        // Route B v1 accepted module: Int (BigInt) + CheckedI64 + read-only List<T> + ForList/Break/Continue + fixed-value InOutMut.
        let v1_supported = VirModule::new(
            vec![VirStructDecl {
                is_pub: true,
                name: "Acc".to_string(),
                fields: vec![("sum".to_string(), VirType::big_int())],
            }],
            vec![],
            vec![
                VirFn {
                    is_pub: true,
                    name: "scan_list".to_string(),
                    params: vec![
                        VirParam {
                            name: "xs".to_string(),
                            ty: VirType::List(Box::new(VirType::big_int())),
                            mode: VirPassMode::ByRef,
                        },
                        VirParam {
                            name: "acc".to_string(),
                            ty: VirType::Struct("Acc".to_string()),
                            mode: VirPassMode::InOutMut,
                        },
                        VirParam {
                            name: "bias".to_string(),
                            ty: VirType::i64(),
                            mode: VirPassMode::ByVal,
                        },
                    ],
                    ret_ty: VirType::big_int(),
                    body: VirExpr::Block {
                        stmts: vec![VirStmt::ForList {
                            elem_pat: VirPattern::Bind("x".to_string()),
                            list: VirExpr::Var("xs".to_string()),
                            body: vec![VirStmt::Expr(VirExpr::If {
                                cond: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Lt,
                                    operand_ty: VirType::big_int(),
                                    lhs: Box::new(VirExpr::Var("x".to_string())),
                                    rhs: Box::new(VirExpr::IntLit("0".to_string())),
                                }),
                                then_branch: Box::new(VirExpr::Block {
                                    stmts: vec![VirStmt::Continue],
                                    tail: None,
                                }),
                                else_branch: Some(Box::new(VirExpr::Block {
                                    stmts: vec![VirStmt::Break],
                                    tail: None,
                                })),
                            })],
                        }],
                        tail: Some(Box::new(VirExpr::Binary {
                            op: VirBinOp::Add,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListSumInt(
                                Box::new(VirExpr::Var("xs".to_string())),
                            ))),
                            rhs: Box::new(VirExpr::Unary {
                                op: VirUnaryOp::Neg,
                                operand_ty: VirType::i64(),
                                expr: Box::new(VirExpr::Var("bias".to_string())),
                            }),
                        })),
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "empty_slice_ok".to_string(),
                    params: vec![],
                    ret_ty: VirType::List(Box::new(VirType::big_int())),
                    body: VirExpr::ListLit {
                        elem_ty: VirType::big_int(),
                        items: vec![],
                    },
                },
            ],
        );
        let v1_report = check_backend_boundary(&v1_supported, VirBackendTarget::C11);
        assert!(
            v1_report.non_abi_items.is_empty(),
            "Route B v1 supported module must have empty non_abi_items, got: {:?}",
            v1_report.non_abi_items
        );
        assert!(
            v1_report
                .execution_dependencies
                .iter()
                .any(|d| d.contains("finite-width boundary") && d.contains("VOUCH_C11_TRAP"))
        );
        assert!(
            v1_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("BigInt (`Int`)") && n.contains("IntOutOfI64Range"))
        );
        assert!(
            v1_report
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("CheckedI64 (`i64`)") && n.contains("VOUCH_C11_TRAP"))
        );

        // Module containing Route B v1 fail-closed rejected (v2-deferred / unsupported) constructs.
        let mixed = VirModule::with_wrappers(
            vec![],
            vec![],
            vec![
                VirFn {
                    is_pub: true,
                    name: "uses_huge_int_lit".to_string(),
                    params: vec![],
                    ret_ty: VirType::big_int(),
                    body: VirExpr::IntLit("9223372036854775808".to_string()),
                },
                VirFn {
                    is_pub: true,
                    name: "uses_i128".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::i128(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::i128(),
                    body: VirExpr::Var("x".to_string()),
                },
                VirFn {
                    is_pub: true,
                    name: "uses_inout_list_and_push".to_string(),
                    params: vec![VirParam {
                        name: "xs".to_string(),
                        ty: VirType::List(Box::new(VirType::u64())),
                        mode: VirPassMode::InOutMut,
                    }],
                    ret_ty: VirType::Unit,
                    body: VirExpr::Block {
                        stmts: vec![VirStmt::ListPush {
                            target: "xs".to_string(),
                            elem: VirExpr::U64Lit(1),
                        }],
                        tail: None,
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "uses_nonempty_list_and_concat".to_string(),
                    params: vec![VirParam {
                        name: "xs".to_string(),
                        ty: VirType::List(Box::new(VirType::u64())),
                        mode: VirPassMode::ByRef,
                    }],
                    ret_ty: VirType::List(Box::new(VirType::u64())),
                    body: VirExpr::ContainerOp(VirContainerOp::ListConcat {
                        lhs: Box::new(VirExpr::Var("xs".to_string())),
                        rhs: Box::new(VirExpr::ListLit {
                            elem_ty: VirType::u64(),
                            items: vec![VirExpr::U64Lit(1)],
                        }),
                    }),
                },
                VirFn {
                    is_pub: true,
                    name: "uses_map_container".to_string(),
                    params: vec![VirParam {
                        name: "m".to_string(),
                        ty: VirType::Map(Box::new(VirType::u64()), Box::new(VirType::u64())),
                        mode: VirPassMode::DeltaMapMut,
                    }],
                    ret_ty: VirType::Bool,
                    body: VirExpr::ContainerOp(VirContainerOp::MapIsEmpty(Box::new(VirExpr::Var(
                        "m".to_string(),
                    )))),
                },
                VirFn {
                    is_pub: false,
                    name: "body_only_unsupported".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::CowStageMut,
                    }],
                    ret_ty: VirType::u64(),
                    body: VirExpr::Block {
                        stmts: vec![VirStmt::Expr(VirExpr::OldBase("x".to_string()))],
                        tail: Some(Box::new(VirExpr::Var("x".to_string()))),
                    },
                },
                VirFn {
                    is_pub: false,
                    name: "wrapped_fn__raw".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    }],
                    ret_ty: VirType::u64(),
                    body: VirExpr::Var("x".to_string()),
                },
            ],
            vec![VirWitnessWrapper {
                is_pub: true,
                name: "wrapped_fn".to_string(),
                params: vec![VirParam {
                    name: "x".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::u64(),
                raw_fn_name: "wrapped_fn__raw".to_string(),
                fallback_fn_name: "wrapped_fn_fb".to_string(),
                fallback_staged_fn_name: None,
                witness_fn_name: "wrapped_fn_w".to_string(),
                witness_param_modes: vec![VirPassMode::ByVal, VirPassMode::ByVal],
                staged_params: vec![],
                candidate_via: None,
                fallback_via: None,
            }],
        );

        let rejected = check_backend_boundary(&mixed, VirBackendTarget::C11);
        assert!(
            !rejected
                .execution_dependencies
                .iter()
                .any(|d| d.contains("Checked<T, P> encapsulation")),
            "module without Checked should not report Checked encapsulation note"
        );
        assert!(
            rejected
                .integer_representation_notes
                .iter()
                .any(|n| n.contains("CheckedI128") && n.contains("fail-closed"))
        );

        let by_name: std::collections::BTreeMap<&str, &str> = rejected
            .non_abi_items
            .iter()
            .map(|i| (i.name.as_str(), i.reason.as_str()))
            .collect();
        assert!(by_name["uses_huge_int_lit"].contains("IntOutOfI64Range"));
        assert!(by_name["uses_i128"].contains("CheckedI128"));
        assert!(by_name["uses_inout_list_and_push"].contains("InOutMut"));
        assert!(by_name["uses_inout_list_and_push"].contains("ListPush"));
        assert!(by_name["uses_nonempty_list_and_concat"].contains("ListConcat"));
        assert!(by_name["uses_nonempty_list_and_concat"].contains("ListLit"));
        assert!(by_name["uses_map_container"].contains("DeltaMapMut"));
        assert!(by_name["uses_map_container"].contains("Map<K, V>"));
        assert!(by_name["uses_map_container"].contains("ContainerOp"));
        assert!(by_name["body_only_unsupported"].contains("CowStageMut"));
        assert!(by_name["body_only_unsupported"].contains("OldBase"));
        assert!(by_name["wrapped_fn"].contains("@verify witness wrapper"));
        assert!(by_name["wrapped_fn__raw"].contains("wrapped_fn"));
    }
}

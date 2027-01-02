use std::collections::BTreeMap;
use std::fmt;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

pub const VCL_VERSION: &str = "vcl-k3-v0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VarId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StructId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct EnumId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SourceOrigin {
    pub file: String,
    pub start: u32,
    pub end: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclType {
    Unit,
    Bool,
    Int,
    I64,
    U64,
    U32,
    U8,
    Bytes,
    Tuple(Vec<VclType>),
    Option(Box<VclType>),
    List(Box<VclType>),
    Map(Box<VclType>, Box<VclType>),
    Struct(StructId),
    Enum(EnumId),
    Step {
        ret_ty: Box<VclType>,
        state_ty: Box<VclType>,
    },
    Checked {
        inner: Box<VclType>,
        pred: DefId,
    },
}

impl VclType {
    pub fn is_valid_map_key(&self) -> bool {
        matches!(
            self,
            VclType::I64 | VclType::U64 | VclType::U32 | VclType::U8 | VclType::Int | VclType::Bool
        )
    }
}

impl fmt::Display for VclType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclType::Unit => write!(f, "()"),
            VclType::Bool => write!(f, "Bool"),
            VclType::Int => write!(f, "Int"),
            VclType::I64 => write!(f, "i64"),
            VclType::U64 => write!(f, "u64"),
            VclType::U32 => write!(f, "u32"),
            VclType::U8 => write!(f, "u8"),
            VclType::Bytes => write!(f, "Bytes"),
            VclType::Tuple(ts) => {
                let s: Vec<String> = ts.iter().map(ToString::to_string).collect();
                write!(f, "({})", s.join(", "))
            }
            VclType::Option(t) => write!(f, "Option<{t}>"),
            VclType::List(t) => write!(f, "List<{t}>"),
            VclType::Map(k, v) => write!(f, "Map<{k}, {v}>"),
            VclType::Struct(id) => write!(f, "Struct#{}", id.0),
            VclType::Enum(id) => write!(f, "Enum#{}", id.0),
            VclType::Step { ret_ty, state_ty } => write!(f, "Step<{ret_ty}, {state_ty}>"),
            VclType::Checked { inner, pred } => write!(f, "Checked<{inner}, Def#{}>", pred.0),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclStructDecl {
    pub id: StructId,
    pub name: String,
    pub fields: Vec<(String, VclType)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclEnumDecl {
    pub id: EnumId,
    pub name: String,
    pub variants: Vec<(String, Option<VclType>)>,
}

/// Canonical, orderable closed first-order values in VCL.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclValue {
    Unit,
    Bool(bool),
    Int(BigInt),
    I64(i64),
    U64(u64),
    U32(u32),
    U8(u8),
    Bytes(Vec<u8>),
    Tuple(Vec<VclValue>),
    Option {
        elem_ty: VclType,
        value: Option<Box<VclValue>>,
    },
    List {
        elem_ty: VclType,
        items: Vec<VclValue>,
    },
    /// Stored in `BTreeMap` to guarantee canonical ascending key iteration order.
    Map {
        key_ty: VclType,
        val_ty: VclType,
        #[serde(with = "vcl_map_entries_serde")]
        entries: BTreeMap<VclValue, VclValue>,
    },
    Struct {
        id: StructId,
        fields: Vec<VclValue>,
    },
    Enum {
        id: EnumId,
        variant_idx: usize,
        payload: Option<Box<VclValue>>,
    },
    Step {
        ret_ty: VclType,
        state_ty: VclType,
        is_return: bool,
        payload: Box<VclValue>,
    },
    Checked {
        inner_ty: VclType,
        pred: DefId,
        value: Box<VclValue>,
    },
}

mod vcl_map_entries_serde {
    use super::VclValue;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<S>(
        map: &BTreeMap<VclValue, VclValue>,
        serializer: S,
    ) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let vec: Vec<(&VclValue, &VclValue)> = map.iter().collect();
        vec.serialize(serializer)
    }

    pub fn deserialize<'de, D>(deserializer: D) -> Result<BTreeMap<VclValue, VclValue>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let vec = Vec::<(VclValue, VclValue)>::deserialize(deserializer)?;
        Ok(vec.into_iter().collect())
    }
}

impl VclValue {
    pub fn ty(&self) -> VclType {
        match self {
            VclValue::Unit => VclType::Unit,
            VclValue::Bool(_) => VclType::Bool,
            VclValue::Int(_) => VclType::Int,
            VclValue::I64(_) => VclType::I64,
            VclValue::U64(_) => VclType::U64,
            VclValue::U32(_) => VclType::U32,
            VclValue::U8(_) => VclType::U8,
            VclValue::Bytes(_) => VclType::Bytes,
            VclValue::Tuple(vs) => VclType::Tuple(vs.iter().map(VclValue::ty).collect()),
            VclValue::Option { elem_ty, .. } => VclType::Option(Box::new(elem_ty.clone())),
            VclValue::List { elem_ty, .. } => VclType::List(Box::new(elem_ty.clone())),
            VclValue::Map { key_ty, val_ty, .. } => {
                VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()))
            }
            VclValue::Struct { id, .. } => VclType::Struct(*id),
            VclValue::Enum { id, .. } => VclType::Enum(*id),
            VclValue::Step {
                ret_ty, state_ty, ..
            } => VclType::Step {
                ret_ty: Box::new(ret_ty.clone()),
                state_ty: Box::new(state_ty.clone()),
            },
            VclValue::Checked { inner_ty, pred, .. } => VclType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred: *pred,
            },
        }
    }
}

impl fmt::Display for VclValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclValue::Unit => write!(f, "()"),
            VclValue::Bool(b) => write!(f, "{b}"),
            VclValue::Int(n) => write!(f, "{n}"),
            VclValue::I64(i) => write!(f, "{i}i64"),
            VclValue::U64(u) => write!(f, "{u}u64"),
            VclValue::U32(u) => write!(f, "{u}u32"),
            VclValue::U8(u) => write!(f, "{u}u8"),
            VclValue::Bytes(bs) => {
                write!(f, "b\"")?;
                for &b in bs {
                    match b {
                        b'\n' => write!(f, "\\n")?,
                        b'\r' => write!(f, "\\r")?,
                        b'\t' => write!(f, "\\t")?,
                        0 => write!(f, "\\0")?,
                        b'\\' => write!(f, "\\\\")?,
                        b'"' => write!(f, "\\\"")?,
                        0x20..=0x7e => write!(f, "{}", b as char)?,
                        _ => write!(f, "\\x{b:02x}")?,
                    }
                }
                write!(f, "\"")
            }
            VclValue::Tuple(vs) => {
                let s: Vec<String> = vs.iter().map(ToString::to_string).collect();
                write!(f, "({})", s.join(", "))
            }
            VclValue::Option {
                value: Some(inner), ..
            } => write!(f, "Some({inner})"),
            VclValue::Option { value: None, .. } => write!(f, "None"),
            VclValue::List { items, .. } => {
                let s: Vec<String> = items.iter().map(ToString::to_string).collect();
                write!(f, "[{}]", s.join(", "))
            }
            VclValue::Map { entries, .. } => {
                let s: Vec<String> = entries.iter().map(|(k, v)| format!("{k}: {v}")).collect();
                write!(f, "{{{}}}", s.join(", "))
            }
            VclValue::Struct { id, fields } => {
                let s: Vec<String> = fields.iter().map(ToString::to_string).collect();
                write!(f, "Struct#{}({})", id.0, s.join(", "))
            }
            VclValue::Enum {
                id,
                variant_idx,
                payload: Some(p),
            } => write!(f, "Enum#{}::{variant_idx}({p})", id.0),
            VclValue::Enum {
                id,
                variant_idx,
                payload: None,
            } => write!(f, "Enum#{}::{variant_idx}", id.0),
            VclValue::Step {
                is_return: true,
                payload,
                ..
            } => write!(f, "Return({payload})"),
            VclValue::Step {
                is_return: false,
                payload,
                ..
            } => write!(f, "Continue({payload})"),
            VclValue::Checked {
                inner_ty,
                pred,
                value,
            } => write!(f, "Checked<{inner_ty}, Def#{}>({value})", pred.0),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclUnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclBinOp {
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VclPattern {
    Wildcard,
    Bind(VarId),
    Lit(VclValue),
    Tuple(Vec<VclPattern>),
    OptionSome(Box<VclPattern>),
    OptionNone,
    EnumVariant {
        enum_id: EnumId,
        variant_idx: usize,
        payload: Option<Box<VclPattern>>,
    },
    StepContinue(Box<VclPattern>),
    StepReturn(Box<VclPattern>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclMatchArm {
    pub pattern: VclPattern,
    pub guard: Option<VclTerm>,
    pub body: VclTerm,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VclContainerOp {
    ListConcat {
        lhs: Box<VclTerm>,
        rhs: Box<VclTerm>,
    },
    ListLen {
        list: Box<VclTerm>,
    },
    ListGet {
        list: Box<VclTerm>,
        index: Box<VclTerm>,
    },
    ListContains {
        list: Box<VclTerm>,
        elem: Box<VclTerm>,
    },
    ListPush {
        list: Box<VclTerm>,
        elem: Box<VclTerm>,
    },
    ListSumInt {
        list: Box<VclTerm>,
    },
    MapLen {
        map: Box<VclTerm>,
    },
    MapContains {
        map: Box<VclTerm>,
        key: Box<VclTerm>,
    },
    MapGet {
        map: Box<VclTerm>,
        key: Box<VclTerm>,
    },
    MapSet {
        map: Box<VclTerm>,
        key: Box<VclTerm>,
        val: Box<VclTerm>,
    },
    MapRemove {
        map: Box<VclTerm>,
        key: Box<VclTerm>,
    },
    MapKeys {
        map: Box<VclTerm>,
    },
    MapValues {
        map: Box<VclTerm>,
    },
    BytesLen {
        bytes: Box<VclTerm>,
    },
    BytesIsEmpty {
        bytes: Box<VclTerm>,
    },
    BytesGet {
        bytes: Box<VclTerm>,
        index: Box<VclTerm>,
    },
    BytesSlice {
        bytes: Box<VclTerm>,
        start: Box<VclTerm>,
        end: Box<VclTerm>,
    },
    BytesToList {
        bytes: Box<VclTerm>,
    },
    BytesFromList {
        list: Box<VclTerm>,
    },
}

pub fn is_valid_int_cast(from_ty: &VclType, to_ty: &VclType, checked: bool) -> bool {
    if !checked {
        matches!(
            (from_ty, to_ty),
            (
                VclType::U8,
                VclType::U32 | VclType::U64 | VclType::I64 | VclType::Int
            ) | (VclType::U32, VclType::U64 | VclType::I64 | VclType::Int)
                | (VclType::U64, VclType::Int)
                | (VclType::I64, VclType::Int)
        )
    } else {
        matches!(
            (from_ty, to_ty),
            (
                VclType::Int,
                VclType::I64 | VclType::U64 | VclType::U32 | VclType::U8
            ) | (VclType::I64, VclType::U64 | VclType::U32 | VclType::U8)
                | (VclType::U64, VclType::I64 | VclType::U32 | VclType::U8)
                | (VclType::U32, VclType::U8)
        )
    }
}

#[derive(Debug, Eq, Serialize, Deserialize)]
pub enum VclTerm {
    Lit {
        value: VclValue,
        origin: Option<SourceOrigin>,
    },
    Var {
        id: VarId,
        origin: Option<SourceOrigin>,
    },
    Let {
        var: VarId,
        ty: VclType,
        val: Box<VclTerm>,
        body: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    Unary {
        op: VclUnaryOp,
        expr: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    Binary {
        op: VclBinOp,
        lhs: Box<VclTerm>,
        rhs: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    If {
        cond: Box<VclTerm>,
        then_branch: Box<VclTerm>,
        else_branch: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    Call {
        callee: DefId,
        args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    TupleLit {
        items: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    TupleProj {
        tuple: Box<VclTerm>,
        index: usize,
        origin: Option<SourceOrigin>,
    },
    SomeLit {
        elem_ty: VclType,
        value: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    NoneLit {
        elem_ty: VclType,
        origin: Option<SourceOrigin>,
    },
    ListLit {
        elem_ty: VclType,
        items: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    ListCons {
        head: Box<VclTerm>,
        tail: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    MapLit {
        key_ty: VclType,
        val_ty: VclType,
        entries: Vec<(VclTerm, VclTerm)>,
        origin: Option<SourceOrigin>,
    },
    StructLit {
        id: StructId,
        fields: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    FieldProj {
        base: Box<VclTerm>,
        field_idx: usize,
        origin: Option<SourceOrigin>,
    },
    EnumLit {
        id: EnumId,
        variant_idx: usize,
        payload: Option<Box<VclTerm>>,
        origin: Option<SourceOrigin>,
    },
    StepContinue {
        ret_ty: VclType,
        state_ty: VclType,
        state: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    StepReturn {
        ret_ty: VclType,
        state_ty: VclType,
        value: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    Match {
        scrutinee: Box<VclTerm>,
        arms: Vec<VclMatchArm>,
        origin: Option<SourceOrigin>,
    },
    Container {
        op: VclContainerOp,
        origin: Option<SourceOrigin>,
    },
    /// First-order early-exit structural fold over `List<E>` or `Map<K, V>` (in canonical key order).
    /// `step_def` has signature `(env..., state: S, elem: E) -> Step<R, S>`.
    FoldUntil {
        coll: Box<VclTerm>,
        init: Box<VclTerm>,
        step_def: DefId,
        env_args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// First-order total fold over `List<E>` or `Map<K, V>`: `step_def(env..., acc: A, elem: E) -> A`.
    ListFold {
        coll: Box<VclTerm>,
        init: Box<VclTerm>,
        step_def: DefId,
        env_args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// First-order map over `List<E>`: `map_def(env..., elem: E) -> B`.
    ListMap {
        list: Box<VclTerm>,
        map_def: DefId,
        env_args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// First-order filter over `List<E>`: `pred_def(env..., elem: E) -> Bool`.
    ListFilter {
        list: Box<VclTerm>,
        pred_def: DefId,
        env_args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// First-order value map over `Map<K, V>` in canonical key order: `map_def(env..., k: K, v: V) -> V2`.
    MapMapValues {
        map: Box<VclTerm>,
        map_def: DefId,
        env_args: Vec<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// Runtime checked witness construction `Checked::<T, P>::check(expr) -> Option<Checked<T, P>>`.
    CheckedCheck {
        inner_ty: VclType,
        pred: DefId,
        expr: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// Statically verified witness construction `Checked::<T, P>::from_proved(expr) -> Checked<T, P>`.
    CheckedFromProved {
        site_id: u32,
        inner_ty: VclType,
        pred: DefId,
        expr: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// Witness projection `.value() -> T` on `Checked<T, P>`.
    CheckedValue {
        expr: Box<VclTerm>,
        origin: Option<SourceOrigin>,
    },
    /// Explicit fixed-width integer widening or checked narrowing/sign cast.
    IntCast {
        expr: Box<VclTerm>,
        from_ty: VclType,
        to_ty: VclType,
        checked: bool,
        origin: Option<SourceOrigin>,
    },
}

impl VclTerm {
    pub fn unit_lit() -> Self {
        VclTerm::Lit {
            value: VclValue::Unit,
            origin: None,
        }
    }

    pub fn bool_lit(b: bool) -> Self {
        VclTerm::Lit {
            value: VclValue::Bool(b),
            origin: None,
        }
    }

    pub fn int_lit(n: impl Into<BigInt>) -> Self {
        VclTerm::Lit {
            value: VclValue::Int(n.into()),
            origin: None,
        }
    }

    pub fn u64_lit(u: u64) -> Self {
        VclTerm::Lit {
            value: VclValue::U64(u),
            origin: None,
        }
    }

    pub fn i64_lit(i: i64) -> Self {
        VclTerm::Lit {
            value: VclValue::I64(i),
            origin: None,
        }
    }

    pub fn u32_lit(u: u32) -> Self {
        VclTerm::Lit {
            value: VclValue::U32(u),
            origin: None,
        }
    }

    pub fn u8_lit(u: u8) -> Self {
        VclTerm::Lit {
            value: VclValue::U8(u),
            origin: None,
        }
    }

    pub fn bytes_lit(bs: Vec<u8>) -> Self {
        VclTerm::Lit {
            value: VclValue::Bytes(bs),
            origin: None,
        }
    }

    pub fn var(id: VarId) -> Self {
        VclTerm::Var { id, origin: None }
    }

    pub fn list_cons(head: VclTerm, tail: VclTerm) -> Self {
        VclTerm::ListCons {
            head: Box::new(head),
            tail: Box::new(tail),
            origin: None,
        }
    }

    pub fn and_short_circuit(lhs: VclTerm, rhs: VclTerm, origin: Option<SourceOrigin>) -> Self {
        VclTerm::If {
            cond: Box::new(lhs),
            then_branch: Box::new(rhs),
            else_branch: Box::new(VclTerm::bool_lit(false)),
            origin,
        }
    }

    pub fn or_short_circuit(lhs: VclTerm, rhs: VclTerm, origin: Option<SourceOrigin>) -> Self {
        VclTerm::If {
            cond: Box::new(lhs),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(rhs),
            origin,
        }
    }

    pub fn origin(&self) -> Option<&SourceOrigin> {
        match self {
            VclTerm::Lit { origin, .. }
            | VclTerm::Var { origin, .. }
            | VclTerm::Let { origin, .. }
            | VclTerm::Unary { origin, .. }
            | VclTerm::Binary { origin, .. }
            | VclTerm::If { origin, .. }
            | VclTerm::Call { origin, .. }
            | VclTerm::TupleLit { origin, .. }
            | VclTerm::TupleProj { origin, .. }
            | VclTerm::SomeLit { origin, .. }
            | VclTerm::NoneLit { origin, .. }
            | VclTerm::ListLit { origin, .. }
            | VclTerm::ListCons { origin, .. }
            | VclTerm::MapLit { origin, .. }
            | VclTerm::StructLit { origin, .. }
            | VclTerm::FieldProj { origin, .. }
            | VclTerm::EnumLit { origin, .. }
            | VclTerm::StepContinue { origin, .. }
            | VclTerm::StepReturn { origin, .. }
            | VclTerm::Match { origin, .. }
            | VclTerm::Container { origin, .. }
            | VclTerm::FoldUntil { origin, .. }
            | VclTerm::ListFold { origin, .. }
            | VclTerm::ListMap { origin, .. }
            | VclTerm::ListFilter { origin, .. }
            | VclTerm::MapMapValues { origin, .. }
            | VclTerm::CheckedCheck { origin, .. }
            | VclTerm::CheckedFromProved { origin, .. }
            | VclTerm::CheckedValue { origin, .. }
            | VclTerm::IntCast { origin, .. } => origin.as_ref(),
        }
    }
}

#[inline(never)]
fn clone_container_op_build(op: &VclContainerOp, results: &mut Vec<VclTerm>) -> VclContainerOp {
    match op {
        VclContainerOp::ListConcat { .. } => {
            let rhs = Box::new(results.pop().unwrap());
            let lhs = Box::new(results.pop().unwrap());
            VclContainerOp::ListConcat { lhs, rhs }
        }
        VclContainerOp::ListLen { .. } => VclContainerOp::ListLen {
            list: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::ListGet { .. } => {
            let index = Box::new(results.pop().unwrap());
            let list = Box::new(results.pop().unwrap());
            VclContainerOp::ListGet { list, index }
        }
        VclContainerOp::ListContains { .. } => {
            let elem = Box::new(results.pop().unwrap());
            let list = Box::new(results.pop().unwrap());
            VclContainerOp::ListContains { list, elem }
        }
        VclContainerOp::ListPush { .. } => {
            let elem = Box::new(results.pop().unwrap());
            let list = Box::new(results.pop().unwrap());
            VclContainerOp::ListPush { list, elem }
        }
        VclContainerOp::ListSumInt { .. } => VclContainerOp::ListSumInt {
            list: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::MapLen { .. } => VclContainerOp::MapLen {
            map: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::MapContains { .. } => {
            let key = Box::new(results.pop().unwrap());
            let map = Box::new(results.pop().unwrap());
            VclContainerOp::MapContains { map, key }
        }
        VclContainerOp::MapGet { .. } => {
            let key = Box::new(results.pop().unwrap());
            let map = Box::new(results.pop().unwrap());
            VclContainerOp::MapGet { map, key }
        }
        VclContainerOp::MapSet { .. } => {
            let val = Box::new(results.pop().unwrap());
            let key = Box::new(results.pop().unwrap());
            let map = Box::new(results.pop().unwrap());
            VclContainerOp::MapSet { map, key, val }
        }
        VclContainerOp::MapRemove { .. } => {
            let key = Box::new(results.pop().unwrap());
            let map = Box::new(results.pop().unwrap());
            VclContainerOp::MapRemove { map, key }
        }
        VclContainerOp::MapKeys { .. } => VclContainerOp::MapKeys {
            map: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::MapValues { .. } => VclContainerOp::MapValues {
            map: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::BytesLen { .. } => VclContainerOp::BytesLen {
            bytes: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::BytesIsEmpty { .. } => VclContainerOp::BytesIsEmpty {
            bytes: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::BytesGet { .. } => {
            let index = Box::new(results.pop().unwrap());
            let bytes = Box::new(results.pop().unwrap());
            VclContainerOp::BytesGet { bytes, index }
        }
        VclContainerOp::BytesSlice { .. } => {
            let end = Box::new(results.pop().unwrap());
            let start = Box::new(results.pop().unwrap());
            let bytes = Box::new(results.pop().unwrap());
            VclContainerOp::BytesSlice { bytes, start, end }
        }
        VclContainerOp::BytesToList { .. } => VclContainerOp::BytesToList {
            bytes: Box::new(results.pop().unwrap()),
        },
        VclContainerOp::BytesFromList { .. } => VclContainerOp::BytesFromList {
            list: Box::new(results.pop().unwrap()),
        },
    }
}

impl Clone for VclTerm {
    /// Explicit-heap-stack post-order clone so arbitrarily deep `Let`/`Match`/`If` chains
    /// never overflow the Rust call stack in debug builds.
    fn clone(&self) -> Self {
        match self {
            VclTerm::Lit { value, origin } => {
                return VclTerm::Lit {
                    value: value.clone(),
                    origin: origin.clone(),
                };
            }
            VclTerm::Var { id, origin } => {
                return VclTerm::Var {
                    id: *id,
                    origin: origin.clone(),
                };
            }
            VclTerm::NoneLit { elem_ty, origin } => {
                return VclTerm::NoneLit {
                    elem_ty: elem_ty.clone(),
                    origin: origin.clone(),
                };
            }
            _ => {}
        }

        enum Task<'a> {
            Visit(&'a VclTerm),
            Build(&'a VclTerm),
        }

        let mut work: Vec<Task<'_>> = vec![Task::Visit(self)];
        let mut results: Vec<VclTerm> = Vec::new();

        while let Some(task) = work.pop() {
            match task {
                Task::Visit(term) => match term {
                    VclTerm::Lit { value, origin } => results.push(VclTerm::Lit {
                        value: value.clone(),
                        origin: origin.clone(),
                    }),
                    VclTerm::Var { id, origin } => results.push(VclTerm::Var {
                        id: *id,
                        origin: origin.clone(),
                    }),
                    VclTerm::NoneLit { elem_ty, origin } => results.push(VclTerm::NoneLit {
                        elem_ty: elem_ty.clone(),
                        origin: origin.clone(),
                    }),
                    VclTerm::Let { val, body, .. } => {
                        work.push(Task::Build(term));
                        work.push(Task::Visit(body));
                        work.push(Task::Visit(val));
                    }
                    VclTerm::Unary { expr, .. }
                    | VclTerm::TupleProj { tuple: expr, .. }
                    | VclTerm::SomeLit { value: expr, .. }
                    | VclTerm::FieldProj { base: expr, .. }
                    | VclTerm::StepContinue { state: expr, .. }
                    | VclTerm::StepReturn { value: expr, .. }
                    | VclTerm::CheckedCheck { expr, .. }
                    | VclTerm::CheckedFromProved { expr, .. }
                    | VclTerm::CheckedValue { expr, .. }
                    | VclTerm::IntCast { expr, .. } => {
                        work.push(Task::Build(term));
                        work.push(Task::Visit(expr));
                    }
                    VclTerm::Binary { lhs, rhs, .. }
                    | VclTerm::ListCons {
                        head: lhs,
                        tail: rhs,
                        ..
                    } => {
                        work.push(Task::Build(term));
                        work.push(Task::Visit(rhs));
                        work.push(Task::Visit(lhs));
                    }
                    VclTerm::If {
                        cond,
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        work.push(Task::Build(term));
                        work.push(Task::Visit(else_branch));
                        work.push(Task::Visit(then_branch));
                        work.push(Task::Visit(cond));
                    }
                    VclTerm::Call { args, .. }
                    | VclTerm::TupleLit { items: args, .. }
                    | VclTerm::ListLit { items: args, .. }
                    | VclTerm::StructLit { fields: args, .. } => {
                        work.push(Task::Build(term));
                        for a in args.iter().rev() {
                            work.push(Task::Visit(a));
                        }
                    }
                    VclTerm::MapLit { entries, .. } => {
                        work.push(Task::Build(term));
                        for (k, v) in entries.iter().rev() {
                            work.push(Task::Visit(v));
                            work.push(Task::Visit(k));
                        }
                    }
                    VclTerm::EnumLit { payload, .. } => {
                        work.push(Task::Build(term));
                        if let Some(p) = payload {
                            work.push(Task::Visit(p));
                        }
                    }
                    VclTerm::Match {
                        scrutinee, arms, ..
                    } => {
                        work.push(Task::Build(term));
                        for arm in arms.iter().rev() {
                            work.push(Task::Visit(&arm.body));
                            if let Some(g) = &arm.guard {
                                work.push(Task::Visit(g));
                            }
                        }
                        work.push(Task::Visit(scrutinee));
                    }
                    VclTerm::Container { op, .. } => {
                        work.push(Task::Build(term));
                        match op {
                            VclContainerOp::ListLen { list: a }
                            | VclContainerOp::ListSumInt { list: a }
                            | VclContainerOp::MapLen { map: a }
                            | VclContainerOp::MapKeys { map: a }
                            | VclContainerOp::MapValues { map: a }
                            | VclContainerOp::BytesLen { bytes: a }
                            | VclContainerOp::BytesIsEmpty { bytes: a }
                            | VclContainerOp::BytesToList { bytes: a }
                            | VclContainerOp::BytesFromList { list: a } => {
                                work.push(Task::Visit(a))
                            }
                            VclContainerOp::ListConcat { lhs: a, rhs: b }
                            | VclContainerOp::ListGet { list: a, index: b }
                            | VclContainerOp::ListContains { list: a, elem: b }
                            | VclContainerOp::ListPush { list: a, elem: b }
                            | VclContainerOp::MapContains { map: a, key: b }
                            | VclContainerOp::MapGet { map: a, key: b }
                            | VclContainerOp::MapRemove { map: a, key: b }
                            | VclContainerOp::BytesGet { bytes: a, index: b } => {
                                work.push(Task::Visit(b));
                                work.push(Task::Visit(a));
                            }
                            VclContainerOp::MapSet { map, key, val }
                            | VclContainerOp::BytesSlice {
                                bytes: map,
                                start: key,
                                end: val,
                            } => {
                                work.push(Task::Visit(val));
                                work.push(Task::Visit(key));
                                work.push(Task::Visit(map));
                            }
                        }
                    }
                    VclTerm::FoldUntil {
                        coll,
                        init,
                        env_args,
                        ..
                    }
                    | VclTerm::ListFold {
                        coll,
                        init,
                        env_args,
                        ..
                    } => {
                        work.push(Task::Build(term));
                        for a in env_args.iter().rev() {
                            work.push(Task::Visit(a));
                        }
                        work.push(Task::Visit(init));
                        work.push(Task::Visit(coll));
                    }
                    VclTerm::ListMap { list, env_args, .. }
                    | VclTerm::ListFilter { list, env_args, .. } => {
                        work.push(Task::Build(term));
                        for a in env_args.iter().rev() {
                            work.push(Task::Visit(a));
                        }
                        work.push(Task::Visit(list));
                    }
                    VclTerm::MapMapValues { map, env_args, .. } => {
                        work.push(Task::Build(term));
                        for a in env_args.iter().rev() {
                            work.push(Task::Visit(a));
                        }
                        work.push(Task::Visit(map));
                    }
                },
                Task::Build(term) => {
                    let built = match term {
                        VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {
                            unreachable!("leaf terms are cloned directly in Task::Visit")
                        }
                        VclTerm::Let {
                            var, ty, origin, ..
                        } => {
                            let body = Box::new(results.pop().unwrap());
                            let val = Box::new(results.pop().unwrap());
                            VclTerm::Let {
                                var: *var,
                                ty: ty.clone(),
                                val,
                                body,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::Unary { op, origin, .. } => VclTerm::Unary {
                            op: *op,
                            expr: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::Binary { op, origin, .. } => {
                            let rhs = Box::new(results.pop().unwrap());
                            let lhs = Box::new(results.pop().unwrap());
                            VclTerm::Binary {
                                op: *op,
                                lhs,
                                rhs,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::If { origin, .. } => {
                            let else_branch = Box::new(results.pop().unwrap());
                            let then_branch = Box::new(results.pop().unwrap());
                            let cond = Box::new(results.pop().unwrap());
                            VclTerm::If {
                                cond,
                                then_branch,
                                else_branch,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::Call {
                            callee,
                            args,
                            origin,
                        } => {
                            let start = results.len() - args.len();
                            let new_args = results.drain(start..).collect();
                            VclTerm::Call {
                                callee: *callee,
                                args: new_args,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::TupleLit { items, origin } => {
                            let start = results.len() - items.len();
                            let new_items = results.drain(start..).collect();
                            VclTerm::TupleLit {
                                items: new_items,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::TupleProj { index, origin, .. } => VclTerm::TupleProj {
                            tuple: Box::new(results.pop().unwrap()),
                            index: *index,
                            origin: origin.clone(),
                        },
                        VclTerm::SomeLit {
                            elem_ty, origin, ..
                        } => VclTerm::SomeLit {
                            elem_ty: elem_ty.clone(),
                            value: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::ListLit {
                            elem_ty,
                            items,
                            origin,
                        } => {
                            let start = results.len() - items.len();
                            let new_items = results.drain(start..).collect();
                            VclTerm::ListLit {
                                elem_ty: elem_ty.clone(),
                                items: new_items,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::ListCons { origin, .. } => {
                            let tail = Box::new(results.pop().unwrap());
                            let head = Box::new(results.pop().unwrap());
                            VclTerm::ListCons {
                                head,
                                tail,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::MapLit {
                            key_ty,
                            val_ty,
                            entries,
                            origin,
                        } => {
                            let start = results.len() - entries.len() * 2;
                            let mut iter = results.drain(start..);
                            let mut new_entries = Vec::with_capacity(entries.len());
                            for _ in 0..entries.len() {
                                let k = iter.next().unwrap();
                                let v = iter.next().unwrap();
                                new_entries.push((k, v));
                            }
                            drop(iter);
                            VclTerm::MapLit {
                                key_ty: key_ty.clone(),
                                val_ty: val_ty.clone(),
                                entries: new_entries,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::StructLit { id, fields, origin } => {
                            let start = results.len() - fields.len();
                            let new_fields = results.drain(start..).collect();
                            VclTerm::StructLit {
                                id: *id,
                                fields: new_fields,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::FieldProj {
                            field_idx, origin, ..
                        } => VclTerm::FieldProj {
                            base: Box::new(results.pop().unwrap()),
                            field_idx: *field_idx,
                            origin: origin.clone(),
                        },
                        VclTerm::EnumLit {
                            id,
                            variant_idx,
                            payload,
                            origin,
                        } => VclTerm::EnumLit {
                            id: *id,
                            variant_idx: *variant_idx,
                            payload: payload.as_ref().map(|_| Box::new(results.pop().unwrap())),
                            origin: origin.clone(),
                        },
                        VclTerm::StepContinue {
                            ret_ty,
                            state_ty,
                            origin,
                            ..
                        } => VclTerm::StepContinue {
                            ret_ty: ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            state: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::StepReturn {
                            ret_ty,
                            state_ty,
                            origin,
                            ..
                        } => VclTerm::StepReturn {
                            ret_ty: ret_ty.clone(),
                            state_ty: state_ty.clone(),
                            value: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::Match { arms, origin, .. } => {
                            let total: usize = 1 + arms
                                .iter()
                                .map(|a| 1 + usize::from(a.guard.is_some()))
                                .sum::<usize>();
                            let start = results.len() - total;
                            let mut iter = results.drain(start..);
                            let scrutinee = Box::new(iter.next().unwrap());
                            let mut new_arms = Vec::with_capacity(arms.len());
                            for arm in arms {
                                let guard = arm.guard.as_ref().map(|_| iter.next().unwrap());
                                let body = iter.next().unwrap();
                                new_arms.push(VclMatchArm {
                                    pattern: arm.pattern.clone(),
                                    guard,
                                    body,
                                });
                            }
                            drop(iter);
                            VclTerm::Match {
                                scrutinee,
                                arms: new_arms,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::Container { op, origin } => {
                            let new_op = clone_container_op_build(op, &mut results);
                            VclTerm::Container {
                                op: new_op,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::FoldUntil {
                            step_def,
                            env_args,
                            origin,
                            ..
                        } => {
                            let start = results.len() - (2 + env_args.len());
                            let mut iter = results.drain(start..);
                            let coll = Box::new(iter.next().unwrap());
                            let init = Box::new(iter.next().unwrap());
                            let new_env = iter.collect();
                            VclTerm::FoldUntil {
                                coll,
                                init,
                                step_def: *step_def,
                                env_args: new_env,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::ListFold {
                            step_def,
                            env_args,
                            origin,
                            ..
                        } => {
                            let start = results.len() - (2 + env_args.len());
                            let mut iter = results.drain(start..);
                            let coll = Box::new(iter.next().unwrap());
                            let init = Box::new(iter.next().unwrap());
                            let new_env = iter.collect();
                            VclTerm::ListFold {
                                coll,
                                init,
                                step_def: *step_def,
                                env_args: new_env,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::ListMap {
                            map_def,
                            env_args,
                            origin,
                            ..
                        } => {
                            let start = results.len() - (1 + env_args.len());
                            let mut iter = results.drain(start..);
                            let list = Box::new(iter.next().unwrap());
                            let new_env = iter.collect();
                            VclTerm::ListMap {
                                list,
                                map_def: *map_def,
                                env_args: new_env,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::ListFilter {
                            pred_def,
                            env_args,
                            origin,
                            ..
                        } => {
                            let start = results.len() - (1 + env_args.len());
                            let mut iter = results.drain(start..);
                            let list = Box::new(iter.next().unwrap());
                            let new_env = iter.collect();
                            VclTerm::ListFilter {
                                list,
                                pred_def: *pred_def,
                                env_args: new_env,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::MapMapValues {
                            map_def,
                            env_args,
                            origin,
                            ..
                        } => {
                            let start = results.len() - (1 + env_args.len());
                            let mut iter = results.drain(start..);
                            let map = Box::new(iter.next().unwrap());
                            let new_env = iter.collect();
                            VclTerm::MapMapValues {
                                map,
                                map_def: *map_def,
                                env_args: new_env,
                                origin: origin.clone(),
                            }
                        }
                        VclTerm::CheckedCheck {
                            inner_ty,
                            pred,
                            origin,
                            ..
                        } => VclTerm::CheckedCheck {
                            inner_ty: inner_ty.clone(),
                            pred: *pred,
                            expr: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::CheckedFromProved {
                            site_id,
                            inner_ty,
                            pred,
                            origin,
                            ..
                        } => VclTerm::CheckedFromProved {
                            site_id: *site_id,
                            inner_ty: inner_ty.clone(),
                            pred: *pred,
                            expr: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::CheckedValue { origin, .. } => VclTerm::CheckedValue {
                            expr: Box::new(results.pop().unwrap()),
                            origin: origin.clone(),
                        },
                        VclTerm::IntCast {
                            from_ty,
                            to_ty,
                            checked,
                            origin,
                            ..
                        } => VclTerm::IntCast {
                            expr: Box::new(results.pop().unwrap()),
                            from_ty: from_ty.clone(),
                            to_ty: to_ty.clone(),
                            checked: *checked,
                            origin: origin.clone(),
                        },
                    };
                    results.push(built);
                }
            }
        }
        debug_assert_eq!(results.len(), 1);
        results.pop().unwrap()
    }
}

impl PartialEq for VclTerm {
    /// Explicit-heap-stack structural equality so arbitrarily deep terms never overflow the stack.
    fn eq(&self, other: &Self) -> bool {
        let mut stack: Vec<(&VclTerm, &VclTerm)> = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (
                    VclTerm::Lit {
                        value: v1,
                        origin: o1,
                    },
                    VclTerm::Lit {
                        value: v2,
                        origin: o2,
                    },
                ) => {
                    if v1 != v2 || o1 != o2 {
                        return false;
                    }
                }
                (VclTerm::Var { id: i1, origin: o1 }, VclTerm::Var { id: i2, origin: o2 }) => {
                    if i1 != i2 || o1 != o2 {
                        return false;
                    }
                }
                (
                    VclTerm::Let {
                        var: v1,
                        ty: t1,
                        val: val1,
                        body: b1,
                        origin: o1,
                    },
                    VclTerm::Let {
                        var: v2,
                        ty: t2,
                        val: val2,
                        body: b2,
                        origin: o2,
                    },
                ) => {
                    if v1 != v2 || t1 != t2 || o1 != o2 {
                        return false;
                    }
                    stack.push((b1, b2));
                    stack.push((val1, val2));
                }
                (
                    VclTerm::Unary {
                        op: op1,
                        expr: e1,
                        origin: o1,
                    },
                    VclTerm::Unary {
                        op: op2,
                        expr: e2,
                        origin: o2,
                    },
                ) => {
                    if op1 != op2 || o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                }
                (
                    VclTerm::Binary {
                        op: op1,
                        lhs: l1,
                        rhs: r1,
                        origin: o1,
                    },
                    VclTerm::Binary {
                        op: op2,
                        lhs: l2,
                        rhs: r2,
                        origin: o2,
                    },
                ) => {
                    if op1 != op2 || o1 != o2 {
                        return false;
                    }
                    stack.push((r1, r2));
                    stack.push((l1, l2));
                }
                (
                    VclTerm::If {
                        cond: c1,
                        then_branch: t1,
                        else_branch: e1,
                        origin: o1,
                    },
                    VclTerm::If {
                        cond: c2,
                        then_branch: t2,
                        else_branch: e2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                    stack.push((t1, t2));
                    stack.push((c1, c2));
                }
                (
                    VclTerm::Call {
                        callee: c1,
                        args: a1,
                        origin: o1,
                    },
                    VclTerm::Call {
                        callee: c2,
                        args: a2,
                        origin: o2,
                    },
                ) => {
                    if c1 != c2 || o1 != o2 || a1.len() != a2.len() {
                        return false;
                    }
                    for (x, y) in a1.iter().zip(a2.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (
                    VclTerm::TupleLit {
                        items: a1,
                        origin: o1,
                    },
                    VclTerm::TupleLit {
                        items: a2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 || a1.len() != a2.len() {
                        return false;
                    }
                    for (x, y) in a1.iter().zip(a2.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (
                    VclTerm::TupleProj {
                        tuple: t1,
                        index: i1,
                        origin: o1,
                    },
                    VclTerm::TupleProj {
                        tuple: t2,
                        index: i2,
                        origin: o2,
                    },
                ) => {
                    if i1 != i2 || o1 != o2 {
                        return false;
                    }
                    stack.push((t1, t2));
                }
                (
                    VclTerm::SomeLit {
                        elem_ty: t1,
                        value: v1,
                        origin: o1,
                    },
                    VclTerm::SomeLit {
                        elem_ty: t2,
                        value: v2,
                        origin: o2,
                    },
                ) => {
                    if t1 != t2 || o1 != o2 {
                        return false;
                    }
                    stack.push((v1, v2));
                }
                (
                    VclTerm::NoneLit {
                        elem_ty: t1,
                        origin: o1,
                    },
                    VclTerm::NoneLit {
                        elem_ty: t2,
                        origin: o2,
                    },
                ) => {
                    if t1 != t2 || o1 != o2 {
                        return false;
                    }
                }
                (
                    VclTerm::ListLit {
                        elem_ty: t1,
                        items: a1,
                        origin: o1,
                    },
                    VclTerm::ListLit {
                        elem_ty: t2,
                        items: a2,
                        origin: o2,
                    },
                ) => {
                    if t1 != t2 || o1 != o2 || a1.len() != a2.len() {
                        return false;
                    }
                    for (x, y) in a1.iter().zip(a2.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (
                    VclTerm::ListCons {
                        head: h1,
                        tail: t1,
                        origin: o1,
                    },
                    VclTerm::ListCons {
                        head: h2,
                        tail: t2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 {
                        return false;
                    }
                    stack.push((t1, t2));
                    stack.push((h1, h2));
                }
                (
                    VclTerm::MapLit {
                        key_ty: k1,
                        val_ty: v1,
                        entries: e1,
                        origin: o1,
                    },
                    VclTerm::MapLit {
                        key_ty: k2,
                        val_ty: v2,
                        entries: e2,
                        origin: o2,
                    },
                ) => {
                    if k1 != k2 || v1 != v2 || o1 != o2 || e1.len() != e2.len() {
                        return false;
                    }
                    for ((ek1, ev1), (ek2, ev2)) in e1.iter().zip(e2.iter()).rev() {
                        stack.push((ev1, ev2));
                        stack.push((ek1, ek2));
                    }
                }
                (
                    VclTerm::StructLit {
                        id: id1,
                        fields: f1,
                        origin: o1,
                    },
                    VclTerm::StructLit {
                        id: id2,
                        fields: f2,
                        origin: o2,
                    },
                ) => {
                    if id1 != id2 || o1 != o2 || f1.len() != f2.len() {
                        return false;
                    }
                    for (x, y) in f1.iter().zip(f2.iter()).rev() {
                        stack.push((x, y));
                    }
                }
                (
                    VclTerm::FieldProj {
                        base: b1,
                        field_idx: i1,
                        origin: o1,
                    },
                    VclTerm::FieldProj {
                        base: b2,
                        field_idx: i2,
                        origin: o2,
                    },
                ) => {
                    if i1 != i2 || o1 != o2 {
                        return false;
                    }
                    stack.push((b1, b2));
                }
                (
                    VclTerm::EnumLit {
                        id: id1,
                        variant_idx: v1,
                        payload: p1,
                        origin: o1,
                    },
                    VclTerm::EnumLit {
                        id: id2,
                        variant_idx: v2,
                        payload: p2,
                        origin: o2,
                    },
                ) => {
                    if id1 != id2 || v1 != v2 || o1 != o2 {
                        return false;
                    }
                    match (p1, p2) {
                        (None, None) => {}
                        (Some(x), Some(y)) => stack.push((x, y)),
                        _ => return false,
                    }
                }
                (
                    VclTerm::StepContinue {
                        ret_ty: r1,
                        state_ty: s1,
                        state: st1,
                        origin: o1,
                    },
                    VclTerm::StepContinue {
                        ret_ty: r2,
                        state_ty: s2,
                        state: st2,
                        origin: o2,
                    },
                ) => {
                    if r1 != r2 || s1 != s2 || o1 != o2 {
                        return false;
                    }
                    stack.push((st1, st2));
                }
                (
                    VclTerm::StepReturn {
                        ret_ty: r1,
                        state_ty: s1,
                        value: v1,
                        origin: o1,
                    },
                    VclTerm::StepReturn {
                        ret_ty: r2,
                        state_ty: s2,
                        value: v2,
                        origin: o2,
                    },
                ) => {
                    if r1 != r2 || s1 != s2 || o1 != o2 {
                        return false;
                    }
                    stack.push((v1, v2));
                }
                (
                    VclTerm::Match {
                        scrutinee: s1,
                        arms: arms1,
                        origin: o1,
                    },
                    VclTerm::Match {
                        scrutinee: s2,
                        arms: arms2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 || arms1.len() != arms2.len() {
                        return false;
                    }
                    for (arm1, arm2) in arms1.iter().zip(arms2.iter()).rev() {
                        if arm1.pattern != arm2.pattern {
                            return false;
                        }
                        stack.push((&arm1.body, &arm2.body));
                        match (&arm1.guard, &arm2.guard) {
                            (None, None) => {}
                            (Some(g1), Some(g2)) => stack.push((g1, g2)),
                            _ => return false,
                        }
                    }
                    stack.push((s1, s2));
                }
                (
                    VclTerm::Container {
                        op: op1,
                        origin: o1,
                    },
                    VclTerm::Container {
                        op: op2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 {
                        return false;
                    }
                    match (op1, op2) {
                        (
                            VclContainerOp::ListConcat { lhs: l1, rhs: r1 },
                            VclContainerOp::ListConcat { lhs: l2, rhs: r2 },
                        )
                        | (
                            VclContainerOp::ListGet {
                                list: l1,
                                index: r1,
                            },
                            VclContainerOp::ListGet {
                                list: l2,
                                index: r2,
                            },
                        )
                        | (
                            VclContainerOp::ListContains { list: l1, elem: r1 },
                            VclContainerOp::ListContains { list: l2, elem: r2 },
                        )
                        | (
                            VclContainerOp::ListPush { list: l1, elem: r1 },
                            VclContainerOp::ListPush { list: l2, elem: r2 },
                        )
                        | (
                            VclContainerOp::MapContains { map: l1, key: r1 },
                            VclContainerOp::MapContains { map: l2, key: r2 },
                        )
                        | (
                            VclContainerOp::MapGet { map: l1, key: r1 },
                            VclContainerOp::MapGet { map: l2, key: r2 },
                        )
                        | (
                            VclContainerOp::MapRemove { map: l1, key: r1 },
                            VclContainerOp::MapRemove { map: l2, key: r2 },
                        ) => {
                            stack.push((r1, r2));
                            stack.push((l1, l2));
                        }
                        (
                            VclContainerOp::ListLen { list: a1 },
                            VclContainerOp::ListLen { list: a2 },
                        )
                        | (
                            VclContainerOp::ListSumInt { list: a1 },
                            VclContainerOp::ListSumInt { list: a2 },
                        )
                        | (
                            VclContainerOp::MapLen { map: a1 },
                            VclContainerOp::MapLen { map: a2 },
                        )
                        | (
                            VclContainerOp::MapKeys { map: a1 },
                            VclContainerOp::MapKeys { map: a2 },
                        )
                        | (
                            VclContainerOp::MapValues { map: a1 },
                            VclContainerOp::MapValues { map: a2 },
                        ) => {
                            stack.push((a1, a2));
                        }
                        (
                            VclContainerOp::MapSet {
                                map: m1,
                                key: k1,
                                val: v1,
                            },
                            VclContainerOp::MapSet {
                                map: m2,
                                key: k2,
                                val: v2,
                            },
                        ) => {
                            stack.push((v1, v2));
                            stack.push((k1, k2));
                            stack.push((m1, m2));
                        }
                        _ => return false,
                    }
                }
                (
                    VclTerm::FoldUntil {
                        coll: c1,
                        init: i1,
                        step_def: d1,
                        env_args: e1,
                        origin: o1,
                    },
                    VclTerm::FoldUntil {
                        coll: c2,
                        init: i2,
                        step_def: d2,
                        env_args: e2,
                        origin: o2,
                    },
                )
                | (
                    VclTerm::ListFold {
                        coll: c1,
                        init: i1,
                        step_def: d1,
                        env_args: e1,
                        origin: o1,
                    },
                    VclTerm::ListFold {
                        coll: c2,
                        init: i2,
                        step_def: d2,
                        env_args: e2,
                        origin: o2,
                    },
                ) => {
                    if d1 != d2 || o1 != o2 || e1.len() != e2.len() {
                        return false;
                    }
                    for (x, y) in e1.iter().zip(e2.iter()).rev() {
                        stack.push((x, y));
                    }
                    stack.push((i1, i2));
                    stack.push((c1, c2));
                }
                (
                    VclTerm::ListMap {
                        list: l1,
                        map_def: d1,
                        env_args: e1,
                        origin: o1,
                    },
                    VclTerm::ListMap {
                        list: l2,
                        map_def: d2,
                        env_args: e2,
                        origin: o2,
                    },
                )
                | (
                    VclTerm::ListFilter {
                        list: l1,
                        pred_def: d1,
                        env_args: e1,
                        origin: o1,
                    },
                    VclTerm::ListFilter {
                        list: l2,
                        pred_def: d2,
                        env_args: e2,
                        origin: o2,
                    },
                )
                | (
                    VclTerm::MapMapValues {
                        map: l1,
                        map_def: d1,
                        env_args: e1,
                        origin: o1,
                    },
                    VclTerm::MapMapValues {
                        map: l2,
                        map_def: d2,
                        env_args: e2,
                        origin: o2,
                    },
                ) => {
                    if d1 != d2 || o1 != o2 || e1.len() != e2.len() {
                        return false;
                    }
                    for (x, y) in e1.iter().zip(e2.iter()).rev() {
                        stack.push((x, y));
                    }
                    stack.push((l1, l2));
                }
                (
                    VclTerm::CheckedCheck {
                        inner_ty: t1,
                        pred: p1,
                        expr: e1,
                        origin: o1,
                    },
                    VclTerm::CheckedCheck {
                        inner_ty: t2,
                        pred: p2,
                        expr: e2,
                        origin: o2,
                    },
                ) => {
                    if t1 != t2 || p1 != p2 || o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                }
                (
                    VclTerm::CheckedFromProved {
                        site_id: s1,
                        inner_ty: t1,
                        pred: p1,
                        expr: e1,
                        origin: o1,
                    },
                    VclTerm::CheckedFromProved {
                        site_id: s2,
                        inner_ty: t2,
                        pred: p2,
                        expr: e2,
                        origin: o2,
                    },
                ) => {
                    if s1 != s2 || t1 != t2 || p1 != p2 || o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                }
                (
                    VclTerm::CheckedValue {
                        expr: e1,
                        origin: o1,
                    },
                    VclTerm::CheckedValue {
                        expr: e2,
                        origin: o2,
                    },
                ) => {
                    if o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                }
                (
                    VclTerm::IntCast {
                        expr: e1,
                        from_ty: f1,
                        to_ty: t1,
                        checked: c1,
                        origin: o1,
                    },
                    VclTerm::IntCast {
                        expr: e2,
                        from_ty: f2,
                        to_ty: t2,
                        checked: c2,
                        origin: o2,
                    },
                ) => {
                    if f1 != f2 || t1 != t2 || c1 != c2 || o1 != o2 {
                        return false;
                    }
                    stack.push((e1, e2));
                }
                _ => return false,
            }
        }
        true
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclDef {
    pub id: DefId,
    pub name: String,
    pub version: Option<String>,
    pub params: Vec<(VarId, String, VclType)>,
    pub ret_ty: VclType,
    pub requires: Option<VclTerm>,
    pub body: VclTerm,
    pub origin: Option<SourceOrigin>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclEnv {
    /// Opaque source-level policy binding. This contributes to certificate identity
    /// only, never to admission facts, computation, or proof rules.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_policy_digest: Option<String>,
    pub structs: Vec<VclStructDecl>,
    pub enums: Vec<VclEnumDecl>,
    pub defs: Vec<VclDef>,
}

#[derive(Debug, Clone)]
pub struct AdmittedDef {
    pub def: VclDef,
    pub digest: String,
}

#[derive(Debug, Clone)]
pub struct AdmittedEnv {
    pub(crate) source_policy_digest: Option<String>,
    pub(crate) structs: BTreeMap<StructId, VclStructDecl>,
    pub(crate) enums: BTreeMap<EnumId, VclEnumDecl>,
    pub(crate) defs: BTreeMap<DefId, AdmittedDef>,
    pub(crate) env_digest: String,
}

impl AdmittedEnv {
    pub fn get(&self, id: DefId) -> Option<&AdmittedDef> {
        self.defs.get(&id)
    }

    pub fn get_struct(&self, id: StructId) -> Option<&VclStructDecl> {
        self.structs.get(&id)
    }

    pub fn get_enum(&self, id: EnumId) -> Option<&VclEnumDecl> {
        self.enums.get(&id)
    }

    pub fn env_digest(&self) -> &str {
        &self.env_digest
    }

    pub fn iter(&self) -> impl Iterator<Item = (&DefId, &AdmittedDef)> {
        self.defs.iter()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclGoal {
    pub goal_id: String,
    pub target_def: DefId,
    pub expected_target_version: Option<String>,
    pub expected_target_digest: Option<String>,
    pub lhs: VclTerm,
    pub rhs: VclTerm,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclPredGoal {
    pub goal_id: String,
    pub target_def: DefId,
    pub expected_target_version: Option<String>,
    pub expected_target_digest: Option<String>,
    pub lhs: VclTerm,
    pub result_var: VarId,
    pub predicate: VclTerm,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VclCertificate {
    pub vcl_version: String,
    pub goal_id: String,
    pub target_def: DefId,
    pub target_name: String,
    pub target_version: Option<String>,
    pub target_digest: String,
    pub env_digest: String,
    pub canonical_value: VclValue,
    pub lhs_steps: u64,
    pub rhs_steps: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum KernelError {
    DuplicateTypeDecl {
        kind: &'static str,
        id: u32,
    },
    UnknownTypeDecl {
        kind: &'static str,
        id: u32,
    },
    InvalidMapKeyType {
        ty: String,
    },
    DuplicateDefId {
        id: DefId,
    },
    DuplicateParamVar {
        def: String,
        var: VarId,
    },
    DuplicatePatternVar {
        context: String,
        var: VarId,
    },
    NonExhaustiveMatch {
        context: String,
        origin: Option<SourceOrigin>,
    },
    UnknownDefinition {
        id: DefId,
    },
    UnboundVariable {
        context: String,
        var: VarId,
    },
    ArityMismatch {
        callee: String,
        expected: usize,
        actual: usize,
    },
    TypeMismatch {
        context: String,
        expected: String,
        actual: String,
        origin: Option<SourceOrigin>,
    },
    CyclicDefinition {
        cycle: Vec<String>,
    },
    UnresolvedDomainCheck {
        def: String,
        op: &'static str,
        origin: Option<SourceOrigin>,
    },
    UnresolvedCalleePrecondition {
        caller: String,
        callee: String,
        origin: Option<SourceOrigin>,
    },
    UnresolvedCheckedConstruct {
        def: String,
        pred: String,
        site_id: u32,
        origin: Option<SourceOrigin>,
    },
    PreconditionViolated {
        callee: String,
        origin: Option<SourceOrigin>,
    },
    StuckDomainError {
        op: &'static str,
        origin: Option<SourceOrigin>,
    },
    BudgetExhausted {
        limit: u64,
    },
    GoalBindingMismatch {
        reason: String,
    },
    EvalNotEqual {
        goal_id: String,
        lhs_value: Box<VclValue>,
        rhs_value: Box<VclValue>,
    },
    ProofRejected {
        theorem: String,
        reason: String,
    },
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KernelError::DuplicateTypeDecl { kind, id } => {
                write!(f, "duplicate VCL {kind} declaration id {id}")
            }
            KernelError::UnknownTypeDecl { kind, id } => {
                write!(f, "unknown VCL {kind} declaration id {id}")
            }
            KernelError::InvalidMapKeyType { ty } => {
                write!(
                    f,
                    "invalid Map key type '{ty}'; K0 requires ordered scalar keys"
                )
            }
            KernelError::DuplicateDefId { id } => write!(f, "duplicate VCL definition id {}", id.0),
            KernelError::DuplicateParamVar { def, var } => {
                write!(f, "duplicate parameter VarId({}) in '{}'", var.0, def)
            }
            KernelError::DuplicatePatternVar { context, var } => {
                write!(
                    f,
                    "duplicate pattern binding VarId({}) in {}",
                    var.0, context
                )
            }
            KernelError::NonExhaustiveMatch { context, .. } => {
                write!(f, "non-exhaustive `match` expression in {context}")
            }
            KernelError::UnknownDefinition { id } => {
                write!(f, "unknown VCL definition id {}", id.0)
            }
            KernelError::UnboundVariable { context, var } => {
                write!(f, "unbound variable VarId({}) in {}", var.0, context)
            }
            KernelError::ArityMismatch {
                callee,
                expected,
                actual,
            } => write!(
                f,
                "arity mismatch calling '{}': expected {}, got {}",
                callee, expected, actual
            ),
            KernelError::TypeMismatch {
                context,
                expected,
                actual,
                ..
            } => write!(
                f,
                "type mismatch in {}: expected {}, got {}",
                context, expected, actual
            ),
            KernelError::CyclicDefinition { cycle } => {
                write!(f, "cyclic VCL definition rejected: {}", cycle.join(" -> "))
            }
            KernelError::UnresolvedDomainCheck { def, op, .. } => {
                write!(f, "unresolved domain obligation for '{}' in '{}'", op, def)
            }
            KernelError::UnresolvedCalleePrecondition { caller, callee, .. } => write!(
                f,
                "cannot discharge precondition of '{}' inside total definition '{}'",
                callee, caller
            ),
            KernelError::UnresolvedCheckedConstruct {
                def, pred, site_id, ..
            } => write!(
                f,
                "unresolved Checked::from_proved obligation (site #{site_id}, predicate '{pred}') in '{def}'"
            ),
            KernelError::PreconditionViolated { callee, .. } => {
                write!(f, "precondition violated when calling '{}'", callee)
            }
            KernelError::StuckDomainError { op, .. } => {
                write!(f, "stuck partial operation '{}' out of domain", op)
            }
            KernelError::BudgetExhausted { limit } => {
                write!(f, "VCL evaluation step budget ({limit}) exhausted")
            }
            KernelError::GoalBindingMismatch { reason } => {
                write!(f, "VCL goal binding mismatch: {reason}")
            }
            KernelError::EvalNotEqual {
                goal_id,
                lhs_value,
                rhs_value,
            } => write!(
                f,
                "EvalEq failed for '{}': lhs = {}, rhs = {}",
                goal_id, lhs_value, rhs_value
            ),
            KernelError::ProofRejected { theorem, reason } => {
                write!(f, "proof rejected for '{theorem}': {reason}")
            }
        }
    }
}

impl std::error::Error for KernelError {}

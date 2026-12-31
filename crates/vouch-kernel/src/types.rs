use std::collections::BTreeMap;
use std::fmt;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

pub const VCL_VERSION: &str = "vcl-k1-v2";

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
    U64,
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
}

impl VclType {
    pub fn is_valid_map_key(&self) -> bool {
        matches!(self, VclType::U64 | VclType::Int | VclType::Bool)
    }
}

impl fmt::Display for VclType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclType::Unit => write!(f, "()"),
            VclType::Bool => write!(f, "Bool"),
            VclType::Int => write!(f, "Int"),
            VclType::U64 => write!(f, "u64"),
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
    U64(u64),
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
            VclValue::U64(_) => VclType::U64,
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
        }
    }
}

impl fmt::Display for VclValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclValue::Unit => write!(f, "()"),
            VclValue::Bool(b) => write!(f, "{b}"),
            VclValue::Int(n) => write!(f, "{n}"),
            VclValue::U64(u) => write!(f, "{u}u64"),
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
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
            | VclTerm::MapMapValues { origin, .. } => origin.as_ref(),
        }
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

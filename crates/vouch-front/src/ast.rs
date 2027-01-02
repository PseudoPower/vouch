use std::fmt;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

use crate::span::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StructId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct EnumId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FnId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Determinism {
    Deterministic,
    Nondet,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Visibility {
    Private,
    Public,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum FnFlavor {
    Plain,
    Pure,
    Total,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum QuantifierKind {
    Forall,
    Exists,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ValType {
    Bool,
    Int,
    I64,
    U64,
    U32,
    U8,
    Bytes,
    Tuple(Vec<ValType>),
    Option(Box<ValType>),
    List(Box<ValType>),
    Map(Box<ValType>, Box<ValType>),
    Struct(StructId, String),
    Enum(EnumId, String),
    Checked {
        inner: Box<ValType>,
        pred_id: FnId,
        pred_name: String,
    },
}

impl fmt::Display for ValType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ValType::Bool => write!(f, "Bool"),
            ValType::Int => write!(f, "Int"),
            ValType::I64 => write!(f, "i64"),
            ValType::U64 => write!(f, "u64"),
            ValType::U32 => write!(f, "u32"),
            ValType::U8 => write!(f, "u8"),
            ValType::Bytes => write!(f, "Bytes"),
            ValType::Tuple(ts) => {
                let s: Vec<String> = ts.iter().map(ToString::to_string).collect();
                write!(f, "({})", s.join(", "))
            }
            ValType::Option(t) => write!(f, "Option<{t}>"),
            ValType::List(t) => write!(f, "List<{t}>"),
            ValType::Map(k, v) => write!(f, "Map<{k}, {v}>"),
            ValType::Struct(_, name) | ValType::Enum(_, name) => write!(f, "{name}"),
            ValType::Checked {
                inner, pred_name, ..
            } => write!(f, "Checked<{inner}, {pred_name}>"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeAst {
    Named {
        module_path: Vec<String>,
        name: String,
        args: Vec<TypeAst>,
        span: Span,
    },
    Tuple {
        elems: Vec<TypeAst>,
        span: Span,
    },
}

impl TypeAst {
    pub fn span(&self) -> Span {
        match self {
            TypeAst::Named { span, .. } | TypeAst::Tuple { span, .. } => *span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAliasAst {
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    pub target: TypeAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDeclAst {
    pub name: String,
    pub name_span: Span,
    pub ty: TypeAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDeclAst {
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<FieldDeclAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantDeclAst {
    pub name: String,
    pub name_span: Span,
    pub payload: Option<TypeAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDeclAst {
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    pub variants: Vec<VariantDeclAst>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ParamMode {
    In,
    InOut,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamAst {
    pub mode: ParamMode,
    pub name: String,
    pub name_span: Span,
    pub ty: TypeAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnsuresAst {
    pub binder: String,
    pub binder_span: Span,
    pub expr: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViaClauseAst {
    pub ret_binder: String,
    pub ret_binder_span: Span,
    pub arms: Vec<MatchArmAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplementsAst {
    pub contract_path: Vec<String>,
    pub contract_name: String,
    pub contract_span: Span,
    pub version: Option<String>,
    pub contract_args: Option<Vec<ExprAst>>,
    pub via: Option<ViaClauseAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractAst {
    pub determinism: Determinism,
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    pub version: Option<String>,
    pub params: Vec<ParamAst>,
    pub ret_ty: TypeAst,
    pub requires: Vec<ExprAst>,
    pub ensures: Vec<EnsuresAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecAst {
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    pub version: Option<String>,
    pub params: Vec<ParamAst>,
    pub ret_ty: TypeAst,
    pub requires: Vec<ExprAst>,
    pub body: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyAttrEntryAst {
    pub key: String,
    pub key_span: Span,
    pub value: String,
    pub value_span: Span,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyAttrAst {
    pub entries: Vec<VerifyAttrEntryAst>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnAst {
    pub verify: Option<VerifyAttrAst>,
    pub vis: Visibility,
    pub flavor: FnFlavor,
    pub name: String,
    pub name_span: Span,
    pub version: Option<String>,
    pub params: Vec<ParamAst>,
    pub ret_ty: TypeAst,
    pub implements: Option<ImplementsAst>,
    pub requires: Vec<ExprAst>,
    pub body: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawAst {
    pub name: String,
    pub name_span: Span,
    pub params: Vec<ParamAst>,
    pub target_path: Vec<String>,
    pub target_contract: String,
    pub target_version: Option<String>,
    pub target_span: Span,
    pub requires: Vec<ExprAst>,
    pub body: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecisionExpectAst {
    Exact(ExprAst),
    Where {
        binder: String,
        binder_span: Span,
        predicate: ExprAst,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionAst {
    pub name: String,
    pub name_span: Span,
    pub target_path: Vec<String>,
    pub target_contract: String,
    pub target_version: Option<String>,
    pub target_span: Span,
    pub inputs: Vec<ExprAst>,
    pub expect: DecisionExpectAst,
    pub rationale: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModDeclAst {
    pub vis: Visibility,
    pub name: String,
    pub name_span: Span,
    /// `Some(items)` for inline `mod foo { ... }`; `None` for out-of-line `mod foo;`.
    pub items: Option<Vec<ItemAst>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseItemAst {
    pub name: String,
    pub name_span: Span,
    pub alias: Option<(String, Span)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UseTreeAst {
    Single {
        path: Vec<(String, Span)>,
        alias: Option<(String, Span)>,
    },
    Group {
        prefix: Vec<(String, Span)>,
        items: Vec<UseItemAst>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseDeclAst {
    pub vis: Visibility,
    pub tree: UseTreeAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum ItemAst {
    Mod(ModDeclAst),
    Use(UseDeclAst),
    TypeAlias(TypeAliasAst),
    Struct(StructDeclAst),
    Enum(EnumDeclAst),
    Contract(ContractAst),
    Spec(SpecAst),
    Function(FnAst),
    Law(LawAst),
    Decision(DecisionAst),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileAst {
    pub items: Vec<ItemAst>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Concat, // `++`
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternAst {
    Wildcard(Span),
    BoolLit(bool, Span),
    IntLit(BigInt, Span),
    I64Lit(i64, Span),
    U64Lit(u64, Span),
    U32Lit(u32, Span),
    U8Lit(u8, Span),
    BytesLit(Vec<u8>, Span),
    Tuple(Vec<PatternAst>, Span),
    /// Matches either a local variable binding `x`, a unit enum variant `Reject` / `None`,
    /// or a payload variant `Commit(p)` / `Outcome::Commit(p)` / `m::Outcome::Commit(p)`.
    Path {
        qualifier: Vec<String>,
        name: String,
        payload: Option<Box<PatternAst>>,
        span: Span,
    },
}

impl PatternAst {
    pub fn span(&self) -> Span {
        match self {
            PatternAst::Wildcard(s)
            | PatternAst::BoolLit(_, s)
            | PatternAst::IntLit(_, s)
            | PatternAst::I64Lit(_, s)
            | PatternAst::U64Lit(_, s)
            | PatternAst::U32Lit(_, s)
            | PatternAst::U8Lit(_, s)
            | PatternAst::BytesLit(_, s)
            | PatternAst::Tuple(_, s)
            | PatternAst::Path { span: s, .. } => *s,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArmAst {
    pub pattern: PatternAst,
    pub guard: Option<ExprAst>,
    pub body: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosureParamAst {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StmtAst {
    Let {
        mutable: bool,
        name: String,
        name_span: Span,
        ty: Option<TypeAst>,
        value: ExprAst,
        span: Span,
    },
    Assign {
        name: String,
        name_span: Span,
        value: ExprAst,
        span: Span,
    },
    For {
        pattern: PatternAst,
        iter: ExprAst,
        body: Vec<StmtAst>,
        span: Span,
    },
    Expr {
        expr: ExprAst,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallArgAst {
    pub is_inout: bool,
    pub expr: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprAst {
    IntLit {
        value: BigInt,
        span: Span,
    },
    I64Lit {
        value: i64,
        span: Span,
    },
    U64Lit {
        value: u64,
        span: Span,
    },
    U32Lit {
        value: u32,
        span: Span,
    },
    U8Lit {
        value: u8,
        span: Span,
    },
    BytesLit {
        value: Vec<u8>,
        span: Span,
    },
    BoolLit {
        value: bool,
        span: Span,
    },
    Var {
        name: String,
        span: Span,
    },
    Old {
        expr: Box<ExprAst>,
        span: Span,
    },
    PathCall {
        qualifier: Vec<String>,
        type_args: Vec<TypeAst>,
        name: String,
        name_span: Span,
        args: Vec<CallArgAst>,
        span: Span,
    },
    PathUnit {
        qualifier: Vec<String>,
        name: String,
        span: Span,
    },
    Tuple {
        items: Vec<ExprAst>,
        span: Span,
    },
    ListLit {
        items: Vec<ExprAst>,
        span: Span,
    },
    /// Either `[mod::]StructName { field: expr, ... }` or `[mod::]MapTypeName { key_expr: val_expr, ... }`.
    BraceInit {
        module_path: Vec<String>,
        type_name: String,
        type_span: Span,
        entries: Vec<(ExprAst, ExprAst)>,
        span: Span,
    },
    Field {
        base: Box<ExprAst>,
        field: String,
        field_span: Span,
        span: Span,
    },
    TupleIndex {
        base: Box<ExprAst>,
        index: usize,
        span: Span,
    },
    MethodCall {
        receiver: Box<ExprAst>,
        method: String,
        method_span: Span,
        args: Vec<ExprAst>,
        span: Span,
    },
    Closure {
        params: Vec<ClosureParamAst>,
        body: Box<ExprAst>,
        span: Span,
    },
    Quantifier {
        kind: QuantifierKind,
        pattern: PatternAst,
        coll: Box<ExprAst>,
        body: Box<ExprAst>,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        expr: Box<ExprAst>,
        span: Span,
    },
    Binary {
        op: BinOp,
        lhs: Box<ExprAst>,
        rhs: Box<ExprAst>,
        span: Span,
    },
    If {
        cond: Box<ExprAst>,
        then_branch: Box<ExprAst>,
        else_branch: Option<Box<ExprAst>>,
        span: Span,
    },
    Match {
        scrutinee: Box<ExprAst>,
        arms: Vec<MatchArmAst>,
        span: Span,
    },
    Return {
        value: Box<ExprAst>,
        span: Span,
    },
    Try {
        expr: Box<ExprAst>,
        span: Span,
    },
    Block {
        stmts: Vec<StmtAst>,
        tail: Option<Box<ExprAst>>,
        span: Span,
    },
}

impl ExprAst {
    pub fn span(&self) -> Span {
        match self {
            ExprAst::IntLit { span, .. }
            | ExprAst::I64Lit { span, .. }
            | ExprAst::U64Lit { span, .. }
            | ExprAst::U32Lit { span, .. }
            | ExprAst::U8Lit { span, .. }
            | ExprAst::BytesLit { span, .. }
            | ExprAst::BoolLit { span, .. }
            | ExprAst::Var { span, .. }
            | ExprAst::Old { span, .. }
            | ExprAst::PathCall { span, .. }
            | ExprAst::PathUnit { span, .. }
            | ExprAst::Tuple { span, .. }
            | ExprAst::ListLit { span, .. }
            | ExprAst::BraceInit { span, .. }
            | ExprAst::Field { span, .. }
            | ExprAst::TupleIndex { span, .. }
            | ExprAst::MethodCall { span, .. }
            | ExprAst::Closure { span, .. }
            | ExprAst::Quantifier { span, .. }
            | ExprAst::Unary { span, .. }
            | ExprAst::Binary { span, .. }
            | ExprAst::If { span, .. }
            | ExprAst::Match { span, .. }
            | ExprAst::Return { span, .. }
            | ExprAst::Try { span, .. }
            | ExprAst::Block { span, .. } => *span,
        }
    }
}

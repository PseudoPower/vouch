use std::fmt;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

use crate::span::Span;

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

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ValType {
    Bool,
    Int,
    U64,
}

impl fmt::Display for ValType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ValType::Bool => write!(f, "Bool"),
            ValType::Int => write!(f, "Int"),
            ValType::U64 => write!(f, "u64"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAst {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParamAst {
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
pub struct ImplementsAst {
    pub contract_name: String,
    pub version: Option<String>,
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
pub struct FnAst {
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
    pub target_contract: String,
    pub target_version: Option<String>,
    pub target_span: Span,
    pub requires: Vec<ExprAst>,
    pub body: ExprAst,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionAst {
    pub name: String,
    pub name_span: Span,
    pub target_contract: String,
    pub target_version: Option<String>,
    pub target_span: Span,
    pub inputs: Vec<ExprAst>,
    pub expect: ExprAst,
    pub rationale: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ItemAst {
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
    Expr {
        expr: ExprAst,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprAst {
    IntLit {
        value: BigInt,
        span: Span,
    },
    U64Lit {
        value: u64,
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
    Call {
        callee: String,
        callee_span: Span,
        args: Vec<ExprAst>,
        span: Span,
    },
    Return {
        value: Box<ExprAst>,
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
            | ExprAst::U64Lit { span, .. }
            | ExprAst::BoolLit { span, .. }
            | ExprAst::Var { span, .. }
            | ExprAst::Unary { span, .. }
            | ExprAst::Binary { span, .. }
            | ExprAst::If { span, .. }
            | ExprAst::Call { span, .. }
            | ExprAst::Return { span, .. }
            | ExprAst::Block { span, .. } => *span,
        }
    }
}

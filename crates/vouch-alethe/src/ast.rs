use num_bigint::BigInt;

/// 1-based source location in an Alethe proof text.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

/// SMT-LIB2 / Alethe 2.0 S-expression node.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Symbol(String),
    Numeral(BigInt),
    Rational(BigInt, BigInt),
    StringLit(String),
    List(Vec<SExpr>),
}

impl SExpr {
    pub fn as_symbol(&self) -> Option<&str> {
        match self {
            SExpr::Symbol(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            SExpr::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }
}

/// Argument item inside `(anchor :step id :args (...))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AnchorArg {
    /// `(:= var term)` local substitution binding.
    Assign { var: String, term: SExpr },
    /// `(var Sort)` local typed variable declaration.
    VarDecl { var: String, sort: SExpr },
}

/// Parsed Alethe 2.0 proof command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AletheCommand {
    DefineFun {
        name: String,
        params: Vec<(String, SExpr)>,
        ret_sort: SExpr,
        body: SExpr,
    },
    Assume {
        id: String,
        term: SExpr,
    },
    Step {
        id: String,
        clause: Vec<SExpr>,
        rule: String,
        premises: Vec<String>,
        args: Vec<SExpr>,
    },
    Anchor {
        step_id: String,
        args: Vec<AnchorArg>,
    },
}

/// Parsed and structurally scope-validated Alethe 2.0 proof command stream.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AletheProof {
    pub commands: Vec<AletheCommand>,
}

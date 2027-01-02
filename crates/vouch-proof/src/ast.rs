use num_bigint::BigInt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpanPos {
    pub line: usize,
    pub column: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VpfModule {
    pub module_name: String,
    pub target_name: String,
    pub type_aliases: Vec<TypeAliasDecl>,
    pub helper_defs: Vec<HelperDefDecl>,
    pub lemmas: Vec<LemmaAst>,
    pub theorems: Vec<TheoremAst>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAliasDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HelperDefDecl {
    pub name: String,
    pub params: Vec<(String, TypeExpr)>,
    pub ret_ty: TypeExpr,
    pub body: TermExpr,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LemmaAst {
    pub name: String,
    pub params: Vec<(String, TypeExpr)>,
    pub statement: PropExpr,
    pub tactics: Vec<Tactic>,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoremAst {
    pub name: String,
    pub theorem_id: String,
    pub params: Vec<(String, TypeExpr)>,
    pub statement: PropExpr,
    pub tactics: Vec<Tactic>,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    Unit,
    Bool,
    Int,
    I64,
    U64,
    U32,
    U8,
    Bytes,
    Tuple(Vec<TypeExpr>),
    Option(Box<TypeExpr>),
    List(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Step(Box<TypeExpr>, Box<TypeExpr>),
    Checked {
        inner: Box<TypeExpr>,
        pred: String,
        pos: SpanPos,
    },
    Named(String, SpanPos),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckedTargetAst {
    Inferred,
    Explicit {
        inner: Box<TypeExpr>,
        pred: String,
        pos: SpanPos,
    },
    Alias(String, SpanPos),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CalleeRef {
    Named(String, SpanPos),
    Lifted {
        kind: String,
        index: usize,
        pos: SpanPos,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Concat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PatternExpr {
    Wildcard,
    Bind(String),
    UnitLit,
    BoolLit(bool),
    IntLit(BigInt),
    I64Lit(i64),
    U64Lit(u64),
    U32Lit(u32),
    U8Lit(u8),
    BytesLit(Vec<u8>),
    Tuple(Vec<PatternExpr>),
    OptionSome(Box<PatternExpr>),
    OptionNone,
    StepContinue(Box<PatternExpr>),
    StepReturn(Box<PatternExpr>),
    EnumVariant {
        enum_name: Option<String>,
        variant_name: String,
        payload: Option<Box<PatternExpr>>,
        pos: SpanPos,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchArmExpr {
    pub pattern: PatternExpr,
    pub body: TermExpr,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermExpr {
    pub kind: TermKind,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TermKind {
    Unit,
    Bool(bool),
    Int(BigInt),
    I64(i64),
    U64(u64),
    U32(u32),
    U8(u8),
    Bytes(Vec<u8>),
    PathCall {
        ns: String,
        method: String,
        args: Vec<TermExpr>,
    },
    Var(String),
    Typed(Box<TermExpr>, TypeExpr),
    Let {
        name: String,
        ty: TypeExpr,
        val: Box<TermExpr>,
        body: Box<TermExpr>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<TermExpr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<TermExpr>,
        rhs: Box<TermExpr>,
    },
    If {
        cond: Box<TermExpr>,
        then_branch: Box<TermExpr>,
        else_branch: Box<TermExpr>,
    },
    Call {
        callee: CalleeRef,
        args: Vec<TermExpr>,
    },
    MethodCall {
        receiver: Box<TermExpr>,
        method: String,
        args: Vec<TermExpr>,
    },
    FieldIndex {
        base: Box<TermExpr>,
        index: usize,
    },
    FieldName {
        base: Box<TermExpr>,
        field: String,
    },
    TupleProj {
        tuple: Box<TermExpr>,
        index: usize,
    },
    TupleLit(Vec<TermExpr>),
    SomeLit(Box<TermExpr>),
    NoneLit,
    ListLit(Vec<TermExpr>),
    ListCons {
        head: Box<TermExpr>,
        tail: Box<TermExpr>,
    },
    MapLit(Vec<(TermExpr, TermExpr)>),
    StructLit {
        name: String,
        fields: Vec<(String, TermExpr)>,
    },
    EnumLit {
        enum_name: Option<String>,
        variant_name: String,
        payload: Option<Box<TermExpr>>,
    },
    CheckedConstruct {
        target: CheckedTargetAst,
        is_check: bool,
        arg: Box<TermExpr>,
    },
    StepContinue(Box<TermExpr>),
    StepReturn(Box<TermExpr>),
    Match {
        scrutinee: Box<TermExpr>,
        arms: Vec<MatchArmExpr>,
    },
    // First-order VCL combinators
    FoldUntil {
        coll: Box<TermExpr>,
        init: Box<TermExpr>,
        step_callee: CalleeRef,
        env_args: Vec<TermExpr>,
    },
    ListFold {
        coll: Box<TermExpr>,
        init: Box<TermExpr>,
        step_callee: CalleeRef,
        env_args: Vec<TermExpr>,
    },
    ListMap {
        list: Box<TermExpr>,
        map_callee: CalleeRef,
        env_args: Vec<TermExpr>,
    },
    ListFilter {
        list: Box<TermExpr>,
        pred_callee: CalleeRef,
        env_args: Vec<TermExpr>,
    },
    MapMapValues {
        map: Box<TermExpr>,
        map_callee: CalleeRef,
        env_args: Vec<TermExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PropExpr {
    pub kind: PropKind,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropKind {
    Eq(TermExpr, TermExpr),
    BoolTrue(TermExpr),
    Not(Box<PropExpr>),
    And(Box<PropExpr>, Box<PropExpr>),
    Implies(Box<PropExpr>, Box<PropExpr>),
    Forall {
        params: Vec<(String, TypeExpr)>,
        body: Box<PropExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchSplitArmAst {
    pub pattern: PatternExpr,
    pub eq_hyp_name: String,
    pub tactics: Vec<Tactic>,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tactic {
    pub kind: TacticKind,
    pub pos: SpanPos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TacticKind {
    Assume(String),
    Refl,
    EvalEq,
    Intro(Vec<String>),
    SplitAnd {
        left: Vec<Tactic>,
        right: Vec<Tactic>,
    },
    DestructAnd {
        hyp: String,
        left_name: String,
        right_name: String,
    },
    Have {
        name: String,
        prop: PropExpr,
        proof: Vec<Tactic>,
    },
    Specialize {
        hyp: String,
        args: Vec<TermExpr>,
        as_name: Option<String>,
    },
    Mp {
        imp_hyp: String,
        ant_hyp: String,
        as_name: Option<String>,
    },
    UseLemma {
        name: String,
        args: Vec<TermExpr>,
        as_name: Option<String>,
    },
    ApplyLemma {
        name: String,
        args: Vec<TermExpr>,
    },
    Unfold {
        callee: CalleeRef,
        args: Vec<TermExpr>,
        precond_hyps: Vec<String>,
        as_name: Option<String>,
        in_hyp: Option<String>,
    },
    Reduce {
        fresh_hyps: Vec<String>,
    },
    ReduceHyp {
        hyp: String,
        fresh_hyps: Vec<String>,
    },
    Rewrite {
        hyp: String,
        reverse: bool,
        in_hyp: Option<String>,
    },
    BoolEqElim {
        hyp: String,
        as_name: Option<String>,
    },
    InjectCtor {
        hyp: String,
        as_name: Option<String>,
    },
    CaseSplit {
        cond: TermExpr,
        true_hyp: String,
        then_tactics: Vec<Tactic>,
        false_hyp: String,
        else_tactics: Vec<Tactic>,
    },
    MatchSplit {
        scrutinee: TermExpr,
        arms: Vec<MatchSplitArmAst>,
    },
    ListInduct {
        var: String,
        base: Vec<Tactic>,
        head_name: String,
        tail_name: String,
        ih_name: String,
        step: Vec<Tactic>,
    },
    MapInduct {
        var: String,
        base: Vec<Tactic>,
        rest_name: String,
        key_name: String,
        val_name: String,
        fresh_name: String,
        ih_name: String,
        step: Vec<Tactic>,
    },
    Lia {
        explicit_weights: Option<Vec<(String, BigInt)>>,
    },
    Contradiction {
        hyp_a: String,
        hyp_b: Option<String>,
    },
    CheckedPred {
        term: TermExpr,
        as_name: Option<String>,
    },
}

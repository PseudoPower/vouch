use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub const VCL_VERSION: &str = "vcl-k0-v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VarId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct DefId(pub u32);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SourceOrigin {
    pub file: String,
    pub start: u32,
    pub end: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclType {
    Bool,
    Int,
    U64,
}

impl fmt::Display for VclType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclType::Bool => write!(f, "Bool"),
            VclType::Int => write!(f, "Int"),
            VclType::U64 => write!(f, "u64"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VclValue {
    Bool(bool),
    Int(BigInt),
    U64(u64),
}

impl VclValue {
    pub fn ty(&self) -> VclType {
        match self {
            VclValue::Bool(_) => VclType::Bool,
            VclValue::Int(_) => VclType::Int,
            VclValue::U64(_) => VclType::U64,
        }
    }
}

impl fmt::Display for VclValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VclValue::Bool(b) => write!(f, "{b}"),
            VclValue::Int(n) => write!(f, "{n}"),
            VclValue::U64(u) => write!(f, "{u}u64"),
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
}

impl VclTerm {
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

    /// Lower `lhs && rhs` to `if lhs then rhs else false`.
    pub fn and_short_circuit(lhs: VclTerm, rhs: VclTerm, origin: Option<SourceOrigin>) -> Self {
        VclTerm::If {
            cond: Box::new(lhs),
            then_branch: Box::new(rhs),
            else_branch: Box::new(VclTerm::bool_lit(false)),
            origin,
        }
    }

    /// Lower `lhs || rhs` to `if lhs then true else rhs`.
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
            | VclTerm::Call { origin, .. } => origin.as_ref(),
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
    pub defs: Vec<VclDef>,
}

#[derive(Debug, Clone)]
pub struct AdmittedDef {
    pub def: VclDef,
    pub digest: String,
}

#[derive(Debug, Clone)]
pub struct AdmittedEnv {
    defs: BTreeMap<DefId, AdmittedDef>,
    env_digest: String,
}

impl AdmittedEnv {
    pub fn get(&self, id: DefId) -> Option<&AdmittedDef> {
        self.defs.get(&id)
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
    DuplicateDefId {
        id: DefId,
    },
    DuplicateParamVar {
        def: String,
        var: VarId,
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
        lhs_value: VclValue,
        rhs_value: VclValue,
    },
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KernelError::DuplicateDefId { id } => write!(f, "duplicate VCL definition id {}", id.0),
            KernelError::DuplicateParamVar { def, var } => {
                write!(f, "duplicate parameter VarId({}) in '{}'", var.0, def)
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
        }
    }
}

impl std::error::Error for KernelError {}

/// Canonical origin-free term representation used for path-sensitive domain checks.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CanonTerm {
    Lit(VclValue),
    Var(VarId),
    Let(VarId, VclType, Box<CanonTerm>, Box<CanonTerm>),
    Unary(VclUnaryOp, Box<CanonTerm>),
    Binary(VclBinOp, Box<CanonTerm>, Box<CanonTerm>),
    If(Box<CanonTerm>, Box<CanonTerm>, Box<CanonTerm>),
    Call(DefId, Vec<CanonTerm>),
}

impl CanonTerm {
    fn from_term(term: &VclTerm, alias_env: &BTreeMap<VarId, CanonTerm>) -> Self {
        match term {
            VclTerm::Lit { value, .. } => CanonTerm::Lit(value.clone()),
            VclTerm::Var { id, .. } => alias_env.get(id).cloned().unwrap_or(CanonTerm::Var(*id)),
            VclTerm::Let {
                var, ty, val, body, ..
            } => {
                let c_val = CanonTerm::from_term(val, alias_env);
                let mut inner_alias = alias_env.clone();
                inner_alias.insert(*var, c_val.clone());
                let c_body = CanonTerm::from_term(body, &inner_alias);
                CanonTerm::Let(*var, ty.clone(), Box::new(c_val), Box::new(c_body))
            }
            VclTerm::Unary { op, expr, .. } => {
                CanonTerm::Unary(*op, Box::new(CanonTerm::from_term(expr, alias_env)))
            }
            VclTerm::Binary { op, lhs, rhs, .. } => CanonTerm::Binary(
                *op,
                Box::new(CanonTerm::from_term(lhs, alias_env)),
                Box::new(CanonTerm::from_term(rhs, alias_env)),
            ),
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => CanonTerm::If(
                Box::new(CanonTerm::from_term(cond, alias_env)),
                Box::new(CanonTerm::from_term(then_branch, alias_env)),
                Box::new(CanonTerm::from_term(else_branch, alias_env)),
            ),
            VclTerm::Call { callee, args, .. } => CanonTerm::Call(
                *callee,
                args.iter()
                    .map(|a| CanonTerm::from_term(a, alias_env))
                    .collect(),
            ),
        }
    }
}

#[derive(Debug, Clone, Default)]
struct PathFacts {
    nonzero: BTreeSet<CanonTerm>,
    alias_env: BTreeMap<VarId, CanonTerm>,
}

impl PathFacts {
    fn is_nonzero(&self, term: &VclTerm) -> bool {
        let canon = CanonTerm::from_term(term, &self.alias_env);
        if let CanonTerm::Lit(VclValue::Int(n)) = &canon {
            return !n.is_zero();
        }
        self.nonzero.contains(&canon)
    }

    fn with_true_cond(&self, cond: &VclTerm) -> Self {
        let mut next = self.clone();
        extract_facts(cond, true, &self.alias_env, &mut next.nonzero);
        next
    }

    fn with_false_cond(&self, cond: &VclTerm) -> Self {
        let mut next = self.clone();
        extract_facts(cond, false, &self.alias_env, &mut next.nonzero);
        next
    }
}

fn is_zero_int_term(term: &CanonTerm) -> bool {
    matches!(term, CanonTerm::Lit(VclValue::Int(n)) if n.is_zero())
}

fn extract_facts(
    cond: &VclTerm,
    when_true: bool,
    alias_env: &BTreeMap<VarId, CanonTerm>,
    nonzero_out: &mut BTreeSet<CanonTerm>,
) {
    match cond {
        VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr,
            ..
        } => extract_facts(expr, !when_true, alias_env, nonzero_out),
        VclTerm::Binary { op, lhs, rhs, .. } => {
            let cl = CanonTerm::from_term(lhs, alias_env);
            let cr = CanonTerm::from_term(rhs, alias_env);
            match (op, when_true) {
                (VclBinOp::Ne, true) | (VclBinOp::Eq, false) => {
                    if is_zero_int_term(&cr) {
                        nonzero_out.insert(cl);
                    } else if is_zero_int_term(&cl) {
                        nonzero_out.insert(cr);
                    }
                }
                (VclBinOp::Lt | VclBinOp::Gt, true) => {
                    if is_zero_int_term(&cr) {
                        nonzero_out.insert(cl);
                    } else if is_zero_int_term(&cl) {
                        nonzero_out.insert(cr);
                    }
                }
                _ => {}
            }
        }
        VclTerm::If {
            cond: inner_c,
            then_branch,
            else_branch,
            ..
        } => {
            let t_canon = CanonTerm::from_term(then_branch, alias_env);
            let e_canon = CanonTerm::from_term(else_branch, alias_env);
            if when_true && e_canon == CanonTerm::Lit(VclValue::Bool(false)) {
                // `(inner_c && then_branch)` is true => both are true.
                extract_facts(inner_c, true, alias_env, nonzero_out);
                extract_facts(then_branch, true, alias_env, nonzero_out);
            } else if !when_true && t_canon == CanonTerm::Lit(VclValue::Bool(true)) {
                // `(inner_c || else_branch)` is false => both are false.
                extract_facts(inner_c, false, alias_env, nonzero_out);
                extract_facts(else_branch, false, alias_env, nonzero_out);
            } else if t_canon == CanonTerm::Lit(VclValue::Bool(false))
                && e_canon == CanonTerm::Lit(VclValue::Bool(true))
            {
                extract_facts(inner_c, !when_true, alias_env, nonzero_out);
            }
        }
        _ => {}
    }
}

/// Independently type-check, cycle-check, domain-check, and digest a VCL environment.
pub fn admit_env(env: &VclEnv) -> Result<AdmittedEnv, KernelError> {
    let mut raw_defs = BTreeMap::new();
    for def in &env.defs {
        if raw_defs.insert(def.id, def).is_some() {
            return Err(KernelError::DuplicateDefId { id: def.id });
        }
    }

    // 1. Check call-graph acyclicity via 3-color DFS and obtain topological order.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        White,
        Gray,
        Black,
    }
    let mut colors: BTreeMap<DefId, Color> = raw_defs.keys().map(|&k| (k, Color::White)).collect();
    let mut stack: Vec<DefId> = Vec::new();
    let mut topo_order: Vec<DefId> = Vec::with_capacity(raw_defs.len());

    fn collect_callees(term: &VclTerm, out: &mut Vec<DefId>) {
        match term {
            VclTerm::Lit { .. } | VclTerm::Var { .. } => {}
            VclTerm::Let { val, body, .. } => {
                collect_callees(val, out);
                collect_callees(body, out);
            }
            VclTerm::Unary { expr, .. } => collect_callees(expr, out),
            VclTerm::Binary { lhs, rhs, .. } => {
                collect_callees(lhs, out);
                collect_callees(rhs, out);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                collect_callees(cond, out);
                collect_callees(then_branch, out);
                collect_callees(else_branch, out);
            }
            VclTerm::Call { callee, args, .. } => {
                out.push(*callee);
                for a in args {
                    collect_callees(a, out);
                }
            }
        }
    }

    fn dfs(
        u: DefId,
        raw_defs: &BTreeMap<DefId, &VclDef>,
        colors: &mut BTreeMap<DefId, Color>,
        stack: &mut Vec<DefId>,
        topo_order: &mut Vec<DefId>,
    ) -> Result<(), KernelError> {
        colors.insert(u, Color::Gray);
        stack.push(u);
        let def = raw_defs
            .get(&u)
            .ok_or(KernelError::UnknownDefinition { id: u })?;
        let mut callees = Vec::new();
        if let Some(req) = &def.requires {
            collect_callees(req, &mut callees);
        }
        collect_callees(&def.body, &mut callees);
        for v in callees {
            if !raw_defs.contains_key(&v) {
                return Err(KernelError::UnknownDefinition { id: v });
            }
            match colors[&v] {
                Color::White => dfs(v, raw_defs, colors, stack, topo_order)?,
                Color::Gray => {
                    let pos = stack.iter().position(|&x| x == v).unwrap_or(0);
                    let mut cycle: Vec<String> = stack[pos..]
                        .iter()
                        .map(|id| raw_defs[id].name.clone())
                        .collect();
                    cycle.push(raw_defs[&v].name.clone());
                    return Err(KernelError::CyclicDefinition { cycle });
                }
                Color::Black => {}
            }
        }
        stack.pop();
        colors.insert(u, Color::Black);
        topo_order.push(u);
        Ok(())
    }

    for &id in raw_defs.keys() {
        if colors[&id] == Color::White {
            dfs(id, &raw_defs, &mut colors, &mut stack, &mut topo_order)?;
        }
    }

    // 2. Type-check, domain-check, and compute transitive digests in topological order.
    let mut admitted = BTreeMap::new();
    for id in topo_order {
        let def = raw_defs[&id];
        let mut scope = BTreeMap::new();
        for (var_id, _, ty) in &def.params {
            if scope.insert(*var_id, ty.clone()).is_some() {
                return Err(KernelError::DuplicateParamVar {
                    def: def.name.clone(),
                    var: *var_id,
                });
            }
        }

        let mut base_facts = PathFacts::default();
        if let Some(req) = &def.requires {
            let req_ty = typecheck_term(req, &scope, &raw_defs, &def.name)?;
            if req_ty != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("requires of '{}'", def.name),
                    expected: "Bool".to_string(),
                    actual: req_ty.to_string(),
                    origin: req.origin().cloned(),
                });
            }
            check_domain(&def.name, req, &base_facts, &raw_defs)?;
            base_facts = base_facts.with_true_cond(req);
        }

        let body_ty = typecheck_term(&def.body, &scope, &raw_defs, &def.name)?;
        if body_ty != def.ret_ty {
            return Err(KernelError::TypeMismatch {
                context: format!("body of '{}'", def.name),
                expected: def.ret_ty.to_string(),
                actual: body_ty.to_string(),
                origin: def.body.origin().cloned(),
            });
        }
        check_domain(&def.name, &def.body, &base_facts, &raw_defs)?;

        let digest = compute_def_digest(def, &admitted);
        admitted.insert(
            id,
            AdmittedDef {
                def: (*def).clone(),
                digest,
            },
        );
    }

    let mut env_hasher = Sha256::new();
    env_hasher.update(VCL_VERSION.as_bytes());
    for (id, adef) in &admitted {
        env_hasher.update(id.0.to_le_bytes());
        env_hasher.update(adef.digest.as_bytes());
    }
    let env_digest = hex_encode(&env_hasher.finalize());

    Ok(AdmittedEnv {
        defs: admitted,
        env_digest,
    })
}

fn typecheck_term(
    term: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    defs: &BTreeMap<DefId, &VclDef>,
    context: &str,
) -> Result<VclType, KernelError> {
    match term {
        VclTerm::Lit { value, .. } => Ok(value.ty()),
        VclTerm::Var { id, .. } => {
            scope
                .get(id)
                .cloned()
                .ok_or_else(|| KernelError::UnboundVariable {
                    context: context.to_string(),
                    var: *id,
                })
        }
        VclTerm::Let {
            var,
            ty,
            val,
            body,
            origin,
        } => {
            let val_ty = typecheck_term(val, scope, defs, context)?;
            if &val_ty != ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("let binding in {context}"),
                    expected: ty.to_string(),
                    actual: val_ty.to_string(),
                    origin: origin.clone(),
                });
            }
            let mut next_scope = scope.clone();
            next_scope.insert(*var, ty.clone());
            typecheck_term(body, &next_scope, defs, context)
        }
        VclTerm::Unary { op, expr, origin } => {
            let inner = typecheck_term(expr, scope, defs, context)?;
            match op {
                VclUnaryOp::Neg => {
                    if inner != VclType::Int {
                        return Err(KernelError::TypeMismatch {
                            context: format!("unary '-' in {context}"),
                            expected: "Int".to_string(),
                            actual: inner.to_string(),
                            origin: origin.clone(),
                        });
                    }
                    Ok(VclType::Int)
                }
                VclUnaryOp::Not => {
                    if inner != VclType::Bool {
                        return Err(KernelError::TypeMismatch {
                            context: format!("unary '!' in {context}"),
                            expected: "Bool".to_string(),
                            actual: inner.to_string(),
                            origin: origin.clone(),
                        });
                    }
                    Ok(VclType::Bool)
                }
            }
        }
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            let lt = typecheck_term(lhs, scope, defs, context)?;
            let rt = typecheck_term(rhs, scope, defs, context)?;
            match op {
                VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul | VclBinOp::Div | VclBinOp::Mod => {
                    if lt != VclType::Int || rt != VclType::Int {
                        return Err(KernelError::TypeMismatch {
                            context: format!("arithmetic op in {context}"),
                            expected: "(Int, Int)".to_string(),
                            actual: format!("({lt}, {rt})"),
                            origin: origin.clone(),
                        });
                    }
                    Ok(VclType::Int)
                }
                VclBinOp::Eq | VclBinOp::Ne => {
                    if lt != rt {
                        return Err(KernelError::TypeMismatch {
                            context: format!("equality comparison in {context}"),
                            expected: lt.to_string(),
                            actual: rt.to_string(),
                            origin: origin.clone(),
                        });
                    }
                    Ok(VclType::Bool)
                }
                VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge => {
                    let valid = (lt == VclType::Int && rt == VclType::Int)
                        || (lt == VclType::U64 && rt == VclType::U64);
                    if !valid {
                        return Err(KernelError::TypeMismatch {
                            context: format!("ordering comparison in {context}"),
                            expected: "(Int, Int) or (u64, u64)".to_string(),
                            actual: format!("({lt}, {rt})"),
                            origin: origin.clone(),
                        });
                    }
                    Ok(VclType::Bool)
                }
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => {
            let ct = typecheck_term(cond, scope, defs, context)?;
            if ct != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("if condition in {context}"),
                    expected: "Bool".to_string(),
                    actual: ct.to_string(),
                    origin: cond.origin().cloned().or_else(|| origin.clone()),
                });
            }
            let tt = typecheck_term(then_branch, scope, defs, context)?;
            let et = typecheck_term(else_branch, scope, defs, context)?;
            if tt != et {
                return Err(KernelError::TypeMismatch {
                    context: format!("if branches in {context}"),
                    expected: tt.to_string(),
                    actual: et.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(tt)
        }
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            let def = defs
                .get(callee)
                .ok_or(KernelError::UnknownDefinition { id: *callee })?;
            if args.len() != def.params.len() {
                return Err(KernelError::ArityMismatch {
                    callee: def.name.clone(),
                    expected: def.params.len(),
                    actual: args.len(),
                });
            }
            for (arg, (_, pname, pty)) in args.iter().zip(&def.params) {
                let aty = typecheck_term(arg, scope, defs, context)?;
                if &aty != pty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("argument '{}' to '{}' in {}", pname, def.name, context),
                        expected: pty.to_string(),
                        actual: aty.to_string(),
                        origin: arg.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            Ok(def.ret_ty.clone())
        }
    }
}

fn check_domain(
    def_name: &str,
    term: &VclTerm,
    facts: &PathFacts,
    defs: &BTreeMap<DefId, &VclDef>,
) -> Result<(), KernelError> {
    match term {
        VclTerm::Lit { .. } | VclTerm::Var { .. } => Ok(()),
        VclTerm::Let { var, val, body, .. } => {
            check_domain(def_name, val, facts, defs)?;
            let mut inner_facts = facts.clone();
            let c_val = CanonTerm::from_term(val, &facts.alias_env);
            inner_facts.alias_env.insert(*var, c_val);
            check_domain(def_name, body, &inner_facts, defs)
        }
        VclTerm::Unary { expr, .. } => check_domain(def_name, expr, facts, defs),
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            check_domain(def_name, lhs, facts, defs)?;
            check_domain(def_name, rhs, facts, defs)?;
            match op {
                VclBinOp::Div => {
                    if !facts.is_nonzero(rhs) {
                        return Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "div",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    Ok(())
                }
                VclBinOp::Mod => {
                    if !facts.is_nonzero(rhs) {
                        return Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "mod",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    Ok(())
                }
                _ => Ok(()),
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            check_domain(def_name, cond, facts, defs)?;
            let then_facts = facts.with_true_cond(cond);
            let else_facts = facts.with_false_cond(cond);
            check_domain(def_name, then_branch, &then_facts, defs)?;
            check_domain(def_name, else_branch, &else_facts, defs)
        }
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            for a in args {
                check_domain(def_name, a, facts, defs)?;
            }
            let target = defs[callee];
            if let Some(req) = &target.requires
                && !can_discharge_callee_req(req, &target.params, args, facts)
            {
                return Err(KernelError::UnresolvedCalleePrecondition {
                    caller: def_name.to_string(),
                    callee: target.name.clone(),
                    origin: origin.clone(),
                });
            }
            Ok(())
        }
    }
}

fn can_discharge_callee_req(
    req: &VclTerm,
    params: &[(VarId, String, VclType)],
    args: &[VclTerm],
    caller_facts: &PathFacts,
) -> bool {
    let mut sub_alias = BTreeMap::new();
    for ((vid, _, _), arg) in params.iter().zip(args) {
        sub_alias.insert(*vid, CanonTerm::from_term(arg, &caller_facts.alias_env));
    }
    is_provably_true(req, &sub_alias, &caller_facts.nonzero)
}

fn is_provably_true(
    cond: &VclTerm,
    alias_env: &BTreeMap<VarId, CanonTerm>,
    nonzero: &BTreeSet<CanonTerm>,
) -> bool {
    match cond {
        VclTerm::Lit {
            value: VclValue::Bool(b),
            ..
        } => *b,
        VclTerm::Binary {
            op: VclBinOp::Ne,
            lhs,
            rhs,
            ..
        } => {
            let cl = CanonTerm::from_term(lhs, alias_env);
            let cr = CanonTerm::from_term(rhs, alias_env);
            if is_zero_int_term(&cr) {
                matches!(&cl, CanonTerm::Lit(VclValue::Int(n)) if !n.is_zero())
                    || nonzero.contains(&cl)
            } else if is_zero_int_term(&cl) {
                matches!(&cr, CanonTerm::Lit(VclValue::Int(n)) if !n.is_zero())
                    || nonzero.contains(&cr)
            } else {
                cl == cr && matches!(cl, CanonTerm::Lit(_))
            }
        }
        VclTerm::If {
            cond: c,
            then_branch,
            else_branch,
            ..
        } => {
            let e_canon = CanonTerm::from_term(else_branch, alias_env);
            let t_canon = CanonTerm::from_term(then_branch, alias_env);
            if e_canon == CanonTerm::Lit(VclValue::Bool(false)) {
                is_provably_true(c, alias_env, nonzero)
                    && is_provably_true(then_branch, alias_env, nonzero)
            } else if t_canon == CanonTerm::Lit(VclValue::Bool(true)) {
                is_provably_true(c, alias_env, nonzero)
                    || is_provably_true(else_branch, alias_env, nonzero)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Evaluate a closed VCL term under an admitted environment and step budget.
pub fn eval_closed(
    env: &AdmittedEnv,
    term: &VclTerm,
    max_steps: u64,
) -> Result<(VclValue, u64), KernelError> {
    let raw_defs: BTreeMap<DefId, &VclDef> =
        env.defs.iter().map(|(&id, ad)| (id, &ad.def)).collect();
    let _ = typecheck_term(term, &BTreeMap::new(), &raw_defs, "closed term")?;
    let mut fuel = max_steps;
    let val = eval_term(env, term, &BTreeMap::new(), &mut fuel, max_steps)?;
    Ok((val, max_steps - fuel))
}

fn eval_term(
    env: &AdmittedEnv,
    term: &VclTerm,
    locals: &BTreeMap<VarId, VclValue>,
    fuel: &mut u64,
    limit: u64,
) -> Result<VclValue, KernelError> {
    if *fuel == 0 {
        return Err(KernelError::BudgetExhausted { limit });
    }
    *fuel -= 1;

    match term {
        VclTerm::Lit { value, .. } => Ok(value.clone()),
        VclTerm::Var { id, .. } => {
            locals
                .get(id)
                .cloned()
                .ok_or_else(|| KernelError::UnboundVariable {
                    context: "evaluation".to_string(),
                    var: *id,
                })
        }
        VclTerm::Let { var, val, body, .. } => {
            let v = eval_term(env, val, locals, fuel, limit)?;
            let mut inner = locals.clone();
            inner.insert(*var, v);
            eval_term(env, body, &inner, fuel, limit)
        }
        VclTerm::Unary { op, expr, origin } => {
            let v = eval_term(env, expr, locals, fuel, limit)?;
            match (op, v) {
                (VclUnaryOp::Neg, VclValue::Int(n)) => Ok(VclValue::Int(-n)),
                (VclUnaryOp::Not, VclValue::Bool(b)) => Ok(VclValue::Bool(!b)),
                (_, other) => Err(KernelError::TypeMismatch {
                    context: "unary evaluation".to_string(),
                    expected: "matching operand".to_string(),
                    actual: other.ty().to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            let lv = eval_term(env, lhs, locals, fuel, limit)?;
            let rv = eval_term(env, rhs, locals, fuel, limit)?;
            match (op, lv, rv) {
                (VclBinOp::Add, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a + b)),
                (VclBinOp::Sub, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a - b)),
                (VclBinOp::Mul, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Int(a * b)),
                (VclBinOp::Div, VclValue::Int(a), VclValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(KernelError::StuckDomainError {
                            op: "div",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    // BigInt `/` truncates toward zero.
                    Ok(VclValue::Int(a / b))
                }
                (VclBinOp::Mod, VclValue::Int(a), VclValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(KernelError::StuckDomainError {
                            op: "mod",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    // BigInt `%` satisfies `a = (a / b) * b + (a % b)`.
                    Ok(VclValue::Int(a % b))
                }
                (VclBinOp::Eq, a, b) if a.ty() == b.ty() => Ok(VclValue::Bool(a == b)),
                (VclBinOp::Ne, a, b) if a.ty() == b.ty() => Ok(VclValue::Bool(a != b)),
                (VclBinOp::Lt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a < b)),
                (VclBinOp::Le, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a <= b)),
                (VclBinOp::Gt, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a > b)),
                (VclBinOp::Ge, VclValue::Int(a), VclValue::Int(b)) => Ok(VclValue::Bool(a >= b)),
                (VclBinOp::Lt, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a < b)),
                (VclBinOp::Le, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a <= b)),
                (VclBinOp::Gt, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a > b)),
                (VclBinOp::Ge, VclValue::U64(a), VclValue::U64(b)) => Ok(VclValue::Bool(a >= b)),
                (_, l, r) => Err(KernelError::TypeMismatch {
                    context: "binary evaluation".to_string(),
                    expected: "compatible operands".to_string(),
                    actual: format!("({}, {})", l.ty(), r.ty()),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => {
            let cv = eval_term(env, cond, locals, fuel, limit)?;
            match cv {
                VclValue::Bool(true) => eval_term(env, then_branch, locals, fuel, limit),
                VclValue::Bool(false) => eval_term(env, else_branch, locals, fuel, limit),
                other => Err(KernelError::TypeMismatch {
                    context: "if condition evaluation".to_string(),
                    expected: "Bool".to_string(),
                    actual: other.ty().to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            let adef = env
                .get(*callee)
                .ok_or(KernelError::UnknownDefinition { id: *callee })?;
            let mut callee_locals = BTreeMap::new();
            for ((vid, _, _), arg) in adef.def.params.iter().zip(args) {
                let v = eval_term(env, arg, locals, fuel, limit)?;
                callee_locals.insert(*vid, v);
            }
            if let Some(req) = &adef.def.requires {
                let rv = eval_term(env, req, &callee_locals, fuel, limit)?;
                if rv != VclValue::Bool(true) {
                    return Err(KernelError::PreconditionViolated {
                        callee: adef.def.name.clone(),
                        origin: origin.clone(),
                    });
                }
            }
            eval_term(env, &adef.def.body, &callee_locals, fuel, limit)
        }
    }
}

fn term_mentions_def(term: &VclTerm, target: DefId) -> bool {
    match term {
        VclTerm::Lit { .. } | VclTerm::Var { .. } => false,
        VclTerm::Let { val, body, .. } => {
            term_mentions_def(val, target) || term_mentions_def(body, target)
        }
        VclTerm::Unary { expr, .. } => term_mentions_def(expr, target),
        VclTerm::Binary { lhs, rhs, .. } => {
            term_mentions_def(lhs, target) || term_mentions_def(rhs, target)
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            term_mentions_def(cond, target)
                || term_mentions_def(then_branch, target)
                || term_mentions_def(else_branch, target)
        }
        VclTerm::Call { callee, args, .. } => {
            *callee == target || args.iter().any(|a| term_mentions_def(a, target))
        }
    }
}

/// Check a closed `EvalEq(lhs, rhs)` goal and emit a kernel certificate if verified.
pub fn check_eval_eq(
    env: &AdmittedEnv,
    goal: &VclGoal,
    max_steps: u64,
) -> Result<VclCertificate, KernelError> {
    let adef = env
        .get(goal.target_def)
        .ok_or(KernelError::UnknownDefinition {
            id: goal.target_def,
        })?;

    if let Some(expected_ver) = &goal.expected_target_version
        && adef.def.version.as_ref() != Some(expected_ver)
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' version {:?} does not match requested version '{}'",
                adef.def.name, adef.def.version, expected_ver
            ),
        });
    }

    if let Some(expected_digest) = &goal.expected_target_digest
        && &adef.digest != expected_digest
    {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "target '{}' digest '{}' does not match expected '{}'",
                adef.def.name, adef.digest, expected_digest
            ),
        });
    }

    // LHS must actually invoke the target definition, and RHS must not invoke it.
    match &goal.lhs {
        VclTerm::Call { callee, .. } if *callee == goal.target_def => {}
        _ => {
            return Err(KernelError::GoalBindingMismatch {
                reason: format!(
                    "goal '{}' lhs must be a direct call to target '{}'",
                    goal.goal_id, adef.def.name
                ),
            });
        }
    }
    if term_mentions_def(&goal.rhs, goal.target_def) {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "goal '{}' rhs cannot reference target '{}' under test",
                goal.goal_id, adef.def.name
            ),
        });
    }

    let raw_defs: BTreeMap<DefId, &VclDef> =
        env.defs.iter().map(|(&id, ad)| (id, &ad.def)).collect();
    let empty_scope = BTreeMap::new();
    let lhs_ty = typecheck_term(&goal.lhs, &empty_scope, &raw_defs, "goal lhs")?;
    let rhs_ty = typecheck_term(&goal.rhs, &empty_scope, &raw_defs, "goal rhs")?;
    if lhs_ty != rhs_ty {
        return Err(KernelError::TypeMismatch {
            context: format!("EvalEq goal '{}'", goal.goal_id),
            expected: lhs_ty.to_string(),
            actual: rhs_ty.to_string(),
            origin: goal.rhs.origin().cloned(),
        });
    }

    let (lhs_val, lhs_steps) = eval_closed(env, &goal.lhs, max_steps)?;
    let (rhs_val, rhs_steps) = eval_closed(env, &goal.rhs, max_steps)?;

    if lhs_val != rhs_val {
        return Err(KernelError::EvalNotEqual {
            goal_id: goal.goal_id.clone(),
            lhs_value: lhs_val,
            rhs_value: rhs_val,
        });
    }

    Ok(VclCertificate {
        vcl_version: VCL_VERSION.to_string(),
        goal_id: goal.goal_id.clone(),
        target_def: goal.target_def,
        target_name: adef.def.name.clone(),
        target_version: adef.def.version.clone(),
        target_digest: adef.digest.clone(),
        env_digest: env.env_digest.clone(),
        canonical_value: lhs_val,
        lhs_steps,
        rhs_steps,
    })
}

fn compute_def_digest(def: &VclDef, admitted: &BTreeMap<DefId, AdmittedDef>) -> String {
    let mut hasher = Sha256::new();
    hasher.update(VCL_VERSION.as_bytes());
    hasher.update(b":def:");
    if let Some(ver) = &def.version {
        hasher.update(b"ver=");
        hasher.update(ver.as_bytes());
    }
    hasher.update(b":params:");
    let mut var_indices = BTreeMap::new();
    for (idx, (vid, _, ty)) in def.params.iter().enumerate() {
        var_indices.insert(*vid, idx as u32);
        hasher.update(ty.to_string().as_bytes());
        hasher.update(b",");
    }
    hasher.update(b"->");
    hasher.update(def.ret_ty.to_string().as_bytes());
    let mut next_idx = def.params.len() as u32;
    if let Some(req) = &def.requires {
        hasher.update(b":req:");
        hash_term(req, &var_indices, &mut next_idx, admitted, &mut hasher);
    }
    hasher.update(b":body:");
    hash_term(
        &def.body,
        &var_indices,
        &mut next_idx,
        admitted,
        &mut hasher,
    );
    hex_encode(&hasher.finalize())
}

fn hash_term(
    term: &VclTerm,
    var_indices: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    admitted: &BTreeMap<DefId, AdmittedDef>,
    hasher: &mut Sha256,
) {
    match term {
        VclTerm::Lit { value, .. } => {
            hasher.update(b"L(");
            hasher.update(value.to_string().as_bytes());
            hasher.update(b")");
        }
        VclTerm::Var { id, .. } => {
            hasher.update(b"V(");
            let idx = var_indices.get(id).copied().unwrap_or(u32::MAX);
            hasher.update(idx.to_le_bytes());
            hasher.update(b")");
        }
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            hasher.update(b"Let(");
            hasher.update(ty.to_string().as_bytes());
            hasher.update(b"=");
            hash_term(val, var_indices, next_idx, admitted, hasher);
            let idx = *next_idx;
            *next_idx += 1;
            let mut inner = var_indices.clone();
            inner.insert(*var, idx);
            hasher.update(b"in:");
            hash_term(body, &inner, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Unary { op, expr, .. } => {
            hasher.update(format!("U({op:?},").as_bytes());
            hash_term(expr, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            hasher.update(format!("B({op:?},").as_bytes());
            hash_term(lhs, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(rhs, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            hasher.update(b"If(");
            hash_term(cond, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(then_branch, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(else_branch, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Call { callee, args, .. } => {
            hasher.update(b"Call(");
            if let Some(adef) = admitted.get(callee) {
                hasher.update(adef.digest.as_bytes());
            } else {
                hasher.update(callee.0.to_le_bytes());
            }
            for a in args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

/// Format an admitted VCL term from the kernel's actual AST (for `audit --show`).
pub fn format_term(term: &VclTerm, env: &VclEnv, var_names: &BTreeMap<VarId, String>) -> String {
    match term {
        VclTerm::Lit { value, .. } => value.to_string(),
        VclTerm::Var { id, .. } => var_names
            .get(id)
            .cloned()
            .unwrap_or_else(|| format!("v${}", id.0)),
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            let name = var_names
                .get(var)
                .cloned()
                .unwrap_or_else(|| format!("v${}", var.0));
            let mut inner = var_names.clone();
            inner.insert(*var, name.clone());
            format!(
                "(let {name}: {ty} = {} in {})",
                format_term(val, env, var_names),
                format_term(body, env, &inner)
            )
        }
        VclTerm::Unary { op, expr, .. } => {
            let sym = match op {
                VclUnaryOp::Neg => "-",
                VclUnaryOp::Not => "!",
            };
            format!("({sym}{})", format_term(expr, env, var_names))
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            let sym = match op {
                VclBinOp::Add => "+",
                VclBinOp::Sub => "-",
                VclBinOp::Mul => "*",
                VclBinOp::Div => "/",
                VclBinOp::Mod => "%",
                VclBinOp::Eq => "==",
                VclBinOp::Ne => "!=",
                VclBinOp::Lt => "<",
                VclBinOp::Le => "<=",
                VclBinOp::Gt => ">",
                VclBinOp::Ge => ">=",
            };
            format!(
                "({} {sym} {})",
                format_term(lhs, env, var_names),
                format_term(rhs, env, var_names)
            )
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => format!(
            "(if {} then {} else {})",
            format_term(cond, env, var_names),
            format_term(then_branch, env, var_names),
            format_term(else_branch, env, var_names)
        ),
        VclTerm::Call { callee, args, .. } => {
            let name = env
                .defs
                .iter()
                .find(|d| d.id == *callee)
                .map(|d| d.name.as_str())
                .unwrap_or("<unknown>");
            let rendered_args: Vec<String> = args
                .iter()
                .map(|a| format_term(a, env, var_names))
                .collect();
            format!("{name}({})", rendered_args.join(", "))
        }
    }
}

pub fn format_def(def: &VclDef, env: &VclEnv) -> String {
    let mut var_names = BTreeMap::new();
    let mut params_rendered = Vec::new();
    for (vid, name, ty) in &def.params {
        var_names.insert(*vid, name.clone());
        params_rendered.push(format!("{name}: {ty}"));
    }
    let req_str = def
        .requires
        .as_ref()
        .map(|r| format!(" requires {}", format_term(r, env, &var_names)))
        .unwrap_or_default();
    format!(
        "def {}({}) -> {}{} := {}",
        def.name,
        params_rendered.join(", "),
        def.ret_ty,
        req_str,
        format_term(&def.body, env, &var_names)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bin(op: VclBinOp, lhs: VclTerm, rhs: VclTerm) -> VclTerm {
        VclTerm::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            origin: None,
        }
    }

    #[test]
    fn rejects_direct_and_mutual_cyclic_definitions() {
        // f(x) = f(x) + 1
        let f = VclDef {
            id: DefId(0),
            name: "f".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(
                VclBinOp::Add,
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(VarId(0))],
                    origin: None,
                },
                VclTerm::int_lit(1),
            ),
            origin: None,
        };
        let err = admit_env(&VclEnv { defs: vec![f] }).unwrap_err();
        assert!(matches!(err, KernelError::CyclicDefinition { .. }));

        // f(x) = g(x), g(x) = f(x)
        let f2 = VclDef {
            id: DefId(0),
            name: "f".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::var(VarId(0))],
                origin: None,
            },
            origin: None,
        };
        let g2 = VclDef {
            id: DefId(1),
            name: "g".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(VarId(0))],
                origin: None,
            },
            origin: None,
        };
        let err2 = admit_env(&VclEnv { defs: vec![f2, g2] }).unwrap_err();
        assert!(matches!(err2, KernelError::CyclicDefinition { .. }));
    }

    #[test]
    fn short_circuit_four_cases_t06() {
        let x = VclTerm::var(VarId(0));
        let div_gt_zero = || {
            bin(
                VclBinOp::Gt,
                bin(VclBinOp::Div, VclTerm::int_lit(100), x.clone()),
                VclTerm::int_lit(0),
            )
        };

        // 1. x != 0 && 100 / x > 0 -> SAFE
        let safe_and = VclTerm::and_short_circuit(
            bin(VclBinOp::Ne, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        // 2. x == 0 || 100 / x > 0 -> SAFE
        let safe_or = VclTerm::or_short_circuit(
            bin(VclBinOp::Eq, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        // 3. x == 0 && 100 / x > 0 -> UNSAFE
        let bad_and = VclTerm::and_short_circuit(
            bin(VclBinOp::Eq, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        // 4. x != 0 || 100 / x > 0 -> UNSAFE
        let bad_or = VclTerm::or_short_circuit(
            bin(VclBinOp::Ne, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );

        let make_def = |body: VclTerm| VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "guard_test".to_string(),
                version: None,
                params: vec![(VarId(0), "x".to_string(), VclType::Int)],
                ret_ty: VclType::Bool,
                requires: None,
                body,
                origin: None,
            }],
        };

        let admitted_and = admit_env(&make_def(safe_and)).expect("x != 0 && 100/x > 0 is safe");
        let (v1, _) = eval_closed(
            &admitted_and,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(0)],
                origin: None,
            },
            100,
        )
        .expect("short-circuits at x = 0");
        assert_eq!(v1, VclValue::Bool(false));

        let admitted_or = admit_env(&make_def(safe_or)).expect("x == 0 || 100/x > 0 is safe");
        let (v2, _) = eval_closed(
            &admitted_or,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(0)],
                origin: None,
            },
            100,
        )
        .expect("short-circuits at x = 0");
        assert_eq!(v2, VclValue::Bool(true));

        assert!(matches!(
            admit_env(&make_def(bad_and)).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));
        assert!(matches!(
            admit_env(&make_def(bad_or)).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));
    }

    #[test]
    fn rejects_stuck_closed_terms_even_when_syntactically_identical() {
        let abs_def = VclDef {
            id: DefId(0),
            name: "id".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::var(VarId(0)),
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![abs_def],
        })
        .unwrap();

        let stuck_div = bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::int_lit(0));
        assert!(matches!(
            eval_closed(&env, &stuck_div, 50).unwrap_err(),
            KernelError::StuckDomainError { op: "div", .. }
        ));

        // Goal `id(1 / 0) == 1 / 0` must fail with StuckDomainError, NOT succeed by reflexivity.
        let goal = VclGoal {
            goal_id: "stuck_goal".to_string(),
            target_def: DefId(0),
            expected_target_version: None,
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: DefId(0),
                args: vec![stuck_div.clone()],
                origin: None,
            },
            rhs: stuck_div,
        };
        assert!(matches!(
            check_eval_eq(&env, &goal, 50).unwrap_err(),
            KernelError::StuckDomainError { op: "div", .. }
        ));
    }

    #[test]
    fn eval_eq_certificate_and_tamper_rejection() {
        let x = VclTerm::var(VarId(0));
        let abs_ok = VclDef {
            id: DefId(0),
            name: "abs_ok".to_string(),
            version: Some("v1".to_string()),
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(VclBinOp::Lt, x.clone(), VclTerm::int_lit(0))),
                then_branch: Box::new(VclTerm::Unary {
                    op: VclUnaryOp::Neg,
                    expr: Box::new(x.clone()),
                    origin: None,
                }),
                else_branch: Box::new(x),
                origin: None,
            },
            origin: None,
        };
        let env = admit_env(&VclEnv { defs: vec![abs_ok] }).unwrap();

        let valid_goal = VclGoal {
            goal_id: "abs_ok::neg5".to_string(),
            target_def: DefId(0),
            expected_target_version: Some("v1".to_string()),
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(-5)],
                origin: None,
            },
            rhs: VclTerm::int_lit(5),
        };
        let cert = check_eval_eq(&env, &valid_goal, 100).expect("valid EvalEq");
        assert_eq!(cert.canonical_value, VclValue::Int(BigInt::from(5)));

        // Tampered expected value -> EvalNotEqual
        let mut wrong_expect = valid_goal.clone();
        wrong_expect.rhs = VclTerm::int_lit(4);
        assert!(matches!(
            check_eval_eq(&env, &wrong_expect, 100).unwrap_err(),
            KernelError::EvalNotEqual { .. }
        ));

        // Wrong version -> GoalBindingMismatch
        let mut wrong_ver = valid_goal.clone();
        wrong_ver.expected_target_version = Some("v2".to_string());
        assert!(matches!(
            check_eval_eq(&env, &wrong_ver, 100).unwrap_err(),
            KernelError::GoalBindingMismatch { .. }
        ));

        // Spoofed LHS (not calling target_def) -> GoalBindingMismatch
        let mut spoofed_lhs = valid_goal.clone();
        spoofed_lhs.lhs = VclTerm::int_lit(5);
        assert!(matches!(
            check_eval_eq(&env, &spoofed_lhs, 100).unwrap_err(),
            KernelError::GoalBindingMismatch { .. }
        ));

        // Fuel budget exhaustion
        assert!(matches!(
            check_eval_eq(&env, &valid_goal, 1).unwrap_err(),
            KernelError::BudgetExhausted { limit: 1 }
        ));
    }

    #[test]
    fn truncating_division_and_remainder_identity() {
        let a_var = VclTerm::var(VarId(0));
        let q = VclDef {
            id: DefId(0),
            name: "quot_neg".to_string(),
            version: None,
            params: vec![(VarId(0), "a".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Div, a_var.clone(), VclTerm::int_lit(2)),
            origin: None,
        };
        let r = VclDef {
            id: DefId(1),
            name: "rem_neg".to_string(),
            version: None,
            params: vec![(VarId(0), "a".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Mod, a_var, VclTerm::int_lit(2)),
            origin: None,
        };
        let env = admit_env(&VclEnv { defs: vec![q, r] }).unwrap();
        let (qv, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(-7)],
                origin: None,
            },
            50,
        )
        .unwrap();
        let (rv, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::int_lit(-7)],
                origin: None,
            },
            50,
        )
        .unwrap();
        assert_eq!(qv, VclValue::Int(BigInt::from(-3)));
        assert_eq!(rv, VclValue::Int(BigInt::from(-1)));
    }
}

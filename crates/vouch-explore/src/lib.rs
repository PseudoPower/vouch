use std::collections::BTreeMap;
use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::ser::{SerializeMap, SerializeSeq, Serializer};
use serde::{Deserialize, Serialize};

use vouch_front::ast::{BinOp, Determinism, EnumId, QuantifierKind, StructId, UnaryOp, ValType};
use vouch_front::sema::{
    CallTarget, ContractId, FnId, FnRole, LocalId, TypedContainerOp, TypedExprKind, TypedPattern,
    TypedStmt,
};
use vouch_front::span::Span;
use vouch_sir::{
    DecisionCase, NormalizedLawKind, SirContract, SirExpr, SirFunction, SirLaw, SirModule,
    SlotPattern,
};

/// Canonical runtime value of the independent SIR interpreter (`vouch-explore`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
pub enum SirValue {
    Bool(bool),
    Int(BigInt),
    U64(u64),
    Tuple(Vec<SirValue>),
    Option(Option<Box<SirValue>>),
    List(Vec<SirValue>),
    Map(BTreeMap<SirValue, SirValue>),
    Struct {
        id: StructId,
        name: String,
        fields: Vec<(String, SirValue)>,
    },
    Enum {
        id: EnumId,
        enum_name: String,
        variant_idx: usize,
        variant_name: String,
        payload: Option<Box<SirValue>>,
    },
}

impl fmt::Display for SirValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SirValue::Bool(b) => write!(f, "{b}"),
            SirValue::Int(n) => write!(f, "{n}"),
            SirValue::U64(u) => write!(f, "{u}"),
            SirValue::Tuple(vs) => {
                let s: Vec<String> = vs.iter().map(ToString::to_string).collect();
                write!(f, "({})", s.join(", "))
            }
            SirValue::Option(Some(v)) => write!(f, "Some({v})"),
            SirValue::Option(None) => write!(f, "None"),
            SirValue::List(vs) => {
                let s: Vec<String> = vs.iter().map(ToString::to_string).collect();
                write!(f, "[{}]", s.join(", "))
            }
            SirValue::Map(entries) => {
                let s: Vec<String> = entries.iter().map(|(k, v)| format!("{k}: {v}")).collect();
                write!(f, "{{{}}}", s.join(", "))
            }
            SirValue::Struct { name, fields, .. } => {
                let s: Vec<String> = fields
                    .iter()
                    .map(|(fnm, fv)| format!("{fnm}: {fv}"))
                    .collect();
                write!(f, "{name} {{ {} }}", s.join(", "))
            }
            SirValue::Enum {
                variant_name,
                payload: Some(p),
                ..
            } => write!(f, "{variant_name}({p})"),
            SirValue::Enum {
                variant_name,
                payload: None,
                ..
            } => write!(f, "{variant_name}"),
        }
    }
}

impl Serialize for SirValue {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            SirValue::Bool(b) => serializer.serialize_bool(*b),
            SirValue::Int(n) => {
                if let Some(i) = n.to_i64() {
                    serializer.serialize_i64(i)
                } else {
                    serializer.serialize_str(&n.to_string())
                }
            }
            SirValue::U64(u) => serializer.serialize_u64(*u),
            SirValue::Tuple(vs) | SirValue::List(vs) => {
                let mut seq = serializer.serialize_seq(Some(vs.len()))?;
                for v in vs {
                    seq.serialize_element(v)?;
                }
                seq.end()
            }
            SirValue::Option(Some(v)) => {
                let mut m = serializer.serialize_map(Some(1))?;
                m.serialize_entry("Some", v)?;
                m.end()
            }
            SirValue::Option(None) => serializer.serialize_none(),
            SirValue::Map(entries) => {
                let mut m = serializer.serialize_map(Some(entries.len()))?;
                for (k, v) in entries {
                    m.serialize_entry(&k.to_string(), v)?;
                }
                m.end()
            }
            SirValue::Struct { fields, .. } => {
                let mut m = serializer.serialize_map(Some(fields.len()))?;
                for (fname, fval) in fields {
                    m.serialize_entry(fname, fval)?;
                }
                m.end()
            }
            SirValue::Enum {
                variant_name,
                payload: Some(p),
                ..
            } => {
                let mut m = serializer.serialize_map(Some(1))?;
                m.serialize_entry(variant_name, p)?;
                m.end()
            }
            SirValue::Enum {
                variant_name,
                payload: None,
                ..
            } => serializer.serialize_str(variant_name),
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SearchBudget {
    pub max_inputs: u64,
    pub max_outputs_per_input: u64,
    pub max_total_pairs: u64,
    pub fuel_per_eval: u64,
}

impl Default for SearchBudget {
    fn default() -> Self {
        Self {
            max_inputs: 100_000,
            max_outputs_per_input: 100_000,
            max_total_pairs: 10_000_000,
            fuel_per_eval: 20_000,
        }
    }
}

/// Type-directed sampling profile used by `check` to sample cross-input `SirLaw`s
/// whose parameter signature differs from the target contract (e.g. `split_two`, `swap_neighbors`).
#[derive(Debug, Clone)]
pub struct SamplingProfile {
    pub u64_keys: Vec<u64>,
    pub balance_min: i64,
    pub balance_max: i64,
    pub tx_amounts: Vec<i64>,
    pub list_max_len: usize,
}

impl Default for SamplingProfile {
    fn default() -> Self {
        Self {
            u64_keys: vec![1, 2],
            balance_min: 0,
            balance_max: 2,
            tx_amounts: vec![1, 2],
            list_max_len: 1,
        }
    }
}

impl SamplingProfile {
    pub fn sample_type(&self, module: &SirModule, ty: &ValType, max_items: usize) -> Vec<SirValue> {
        match ty {
            ValType::Bool => vec![SirValue::Bool(false), SirValue::Bool(true)],
            ValType::U64 => self.u64_keys.iter().copied().map(SirValue::U64).collect(),
            ValType::Int => (self.balance_min..=self.balance_max)
                .map(|i| SirValue::Int(BigInt::from(i)))
                .collect(),
            ValType::Map(k, v) if **k == ValType::U64 && **v == ValType::Int => {
                let mut maps = vec![BTreeMap::new()];
                for &key in &self.u64_keys {
                    let mut next = Vec::new();
                    for base in &maps {
                        for bal in self.balance_min..=self.balance_max {
                            if next.len() >= max_items {
                                break;
                            }
                            let mut m = base.clone();
                            m.insert(SirValue::U64(key), SirValue::Int(BigInt::from(bal)));
                            next.push(m);
                        }
                    }
                    maps = next;
                }
                maps.into_iter().map(SirValue::Map).collect()
            }
            ValType::Struct(sid, sname) => {
                let Some(sdecl) = module.struct_decl(*sid) else {
                    return vec![];
                };
                // Specialize Transfer-like structs `(from: u64, to: u64, amount: Int)` cleanly!
                let mut acc: Vec<Vec<(String, SirValue)>> = vec![Vec::new()];
                for (fname, fty) in &sdecl.fields {
                    let fvals = if fname == "amount" && *fty == ValType::Int {
                        self.tx_amounts
                            .iter()
                            .copied()
                            .map(|n| SirValue::Int(BigInt::from(n)))
                            .collect()
                    } else {
                        self.sample_type(module, fty, 16)
                    };
                    let mut next = Vec::new();
                    for prefix in &acc {
                        for fv in &fvals {
                            if next.len() >= max_items {
                                break;
                            }
                            let mut row = prefix.clone();
                            row.push((fname.clone(), fv.clone()));
                            next.push(row);
                        }
                    }
                    acc = next;
                }
                acc.into_iter()
                    .filter(|fields| {
                        // Filter out trivial self-transfers during small auxiliary sampling if `from`/`to` exist
                        let from = fields.iter().find(|(n, _)| n == "from").map(|(_, v)| v);
                        let to = fields.iter().find(|(n, _)| n == "to").map(|(_, v)| v);
                        match (from, to) {
                            (Some(a), Some(b)) => a != b,
                            _ => true,
                        }
                    })
                    .map(|fields| SirValue::Struct {
                        id: *sid,
                        name: sname.clone(),
                        fields,
                    })
                    .collect()
            }
            ValType::List(elem_ty) => {
                let elems = self.sample_type(module, elem_ty, 8);
                let mut out = vec![SirValue::List(vec![])];
                let mut current_level: Vec<Vec<SirValue>> = vec![vec![]];
                for _len in 1..=self.list_max_len {
                    let mut next_level = Vec::new();
                    'lvl: for prefix in &current_level {
                        for e in &elems {
                            if out.len() + next_level.len() >= max_items {
                                break 'lvl;
                            }
                            let mut l = prefix.clone();
                            l.push(e.clone());
                            next_level.push(l);
                        }
                    }
                    for l in &next_level {
                        out.push(SirValue::List(l.clone()));
                    }
                    current_level = next_level;
                }
                out
            }
            _ => vec![],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarDomain {
    Bool {
        values: Vec<bool>,
        exhausts_type: bool,
        display: String,
    },
    IntRange {
        min: BigInt,
        max: BigInt,
        display: String,
    },
    U64Range {
        min: u64,
        max: u64,
        exhausts_type: bool,
        display: String,
    },
}

impl ScalarDomain {
    pub fn bool_full() -> Self {
        ScalarDomain::Bool {
            values: vec![false, true],
            exhausts_type: true,
            display: "false..=true".to_string(),
        }
    }

    pub fn bool_single(b: bool) -> Self {
        ScalarDomain::Bool {
            values: vec![b],
            exhausts_type: false,
            display: b.to_string(),
        }
    }

    pub fn int_range(min: BigInt, max: BigInt, display: impl Into<String>) -> Result<Self, String> {
        if min > max {
            return Err(format!("empty integer range: min ({min}) > max ({max})"));
        }
        Ok(ScalarDomain::IntRange {
            min,
            max,
            display: display.into(),
        })
    }

    pub fn u64_range(min: u64, max: u64, display: impl Into<String>) -> Result<Self, String> {
        if min > max {
            return Err(format!("empty u64 range: min ({min}) > max ({max})"));
        }
        Ok(ScalarDomain::U64Range {
            min,
            max,
            exhausts_type: min == 0 && max == u64::MAX,
            display: display.into(),
        })
    }

    pub fn ty(&self) -> ValType {
        match self {
            ScalarDomain::Bool { .. } => ValType::Bool,
            ScalarDomain::IntRange { .. } => ValType::Int,
            ScalarDomain::U64Range { .. } => ValType::U64,
        }
    }

    pub fn exhausts_type(&self) -> bool {
        match self {
            ScalarDomain::Bool { exhausts_type, .. } => *exhausts_type,
            ScalarDomain::IntRange { .. } => false,
            ScalarDomain::U64Range { exhausts_type, .. } => *exhausts_type,
        }
    }

    pub fn display_str(&self) -> &str {
        match self {
            ScalarDomain::Bool { display, .. }
            | ScalarDomain::IntRange { display, .. }
            | ScalarDomain::U64Range { display, .. } => display,
        }
    }

    pub fn iter_values(&self) -> ScalarDomainIter {
        match self {
            ScalarDomain::Bool { values, .. } => ScalarDomainIter::Bool {
                values: values.clone(),
                idx: 0,
            },
            ScalarDomain::IntRange { min, max, .. } => ScalarDomainIter::Int {
                cur: min.clone(),
                max: max.clone(),
                done: false,
            },
            ScalarDomain::U64Range { min, max, .. } => ScalarDomainIter::U64 {
                cur: *min,
                max: *max,
                done: false,
            },
        }
    }
}

pub enum ScalarDomainIter {
    Bool {
        values: Vec<bool>,
        idx: usize,
    },
    Int {
        cur: BigInt,
        max: BigInt,
        done: bool,
    },
    U64 {
        cur: u64,
        max: u64,
        done: bool,
    },
}

impl Iterator for ScalarDomainIter {
    type Item = SirValue;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            ScalarDomainIter::Bool { values, idx } => {
                if *idx < values.len() {
                    let b = values[*idx];
                    *idx += 1;
                    Some(SirValue::Bool(b))
                } else {
                    None
                }
            }
            ScalarDomainIter::Int { cur, max, done } => {
                if *done || *cur > *max {
                    *done = true;
                    None
                } else {
                    let out = cur.clone();
                    if &out == max {
                        *done = true;
                    } else {
                        *cur += 1;
                    }
                    Some(SirValue::Int(out))
                }
            }
            ScalarDomainIter::U64 { cur, max, done } => {
                if *done || *cur > *max {
                    *done = true;
                    None
                } else {
                    let out = *cur;
                    if out == *max {
                        *done = true;
                    } else {
                        *cur += 1;
                    }
                    Some(SirValue::U64(out))
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum OutputDomainSpec {
    Scalar(ScalarDomain),
    Explicit {
        values: Vec<SirValue>,
        exhausts_type: bool,
        display: String,
    },
}

impl OutputDomainSpec {
    pub fn exhausts_type(&self) -> bool {
        match self {
            OutputDomainSpec::Scalar(s) => s.exhausts_type(),
            OutputDomainSpec::Explicit { exhausts_type, .. } => *exhausts_type,
        }
    }

    pub fn display_str(&self) -> &str {
        match self {
            OutputDomainSpec::Scalar(s) => s.display_str(),
            OutputDomainSpec::Explicit { display, .. } => display,
        }
    }

    pub fn iter_values(&self) -> Box<dyn Iterator<Item = SirValue> + '_> {
        match self {
            OutputDomainSpec::Scalar(s) => Box::new(s.iter_values()),
            OutputDomainSpec::Explicit { values, .. } => Box::new(values.iter().cloned()),
        }
    }
}

#[derive(Debug, Clone)]
pub enum InputDomainSpec {
    Product {
        param_domains: Vec<(String, ScalarDomain)>,
    },
    ExplicitPoints {
        param_names: Vec<String>,
        points: Vec<Vec<SirValue>>,
        display: String,
    },
}

impl InputDomainSpec {
    pub fn exhausts_type(&self) -> bool {
        match self {
            InputDomainSpec::Product { param_domains } => {
                param_domains.iter().all(|(_, d)| d.exhausts_type())
            }
            InputDomainSpec::ExplicitPoints { .. } => false,
        }
    }

    pub fn display_summary(&self) -> String {
        match self {
            InputDomainSpec::Product { param_domains } => param_domains
                .iter()
                .map(|(n, d)| format!("{n}={}", d.display_str()))
                .collect::<Vec<_>>()
                .join(", "),
            InputDomainSpec::ExplicitPoints { display, .. } => display.clone(),
        }
    }

    pub fn enumerate_bounded(&self, limit: u64) -> (Vec<Vec<SirValue>>, bool) {
        match self {
            InputDomainSpec::ExplicitPoints { points, .. } => {
                if (points.len() as u64) > limit {
                    (points[..limit as usize].to_vec(), true)
                } else {
                    (points.clone(), false)
                }
            }
            InputDomainSpec::Product { param_domains } => {
                let mut acc: Vec<Vec<SirValue>> = vec![Vec::new()];
                let mut truncated = false;
                for (_, dom) in param_domains {
                    let mut next_acc = Vec::new();
                    'outer: for prefix in &acc {
                        for val in dom.iter_values() {
                            if (next_acc.len() as u64) >= limit {
                                truncated = true;
                                break 'outer;
                            }
                            let mut row = prefix.clone();
                            row.push(val);
                            next_acc.push(row);
                        }
                    }
                    acc = next_acc;
                }
                (acc, truncated)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SirEvalError {
    DomainError {
        op: &'static str,
        message: String,
        span: Span,
    },
    AbstractContractExecuted {
        contract: String,
        span: Span,
    },
    BudgetExhausted {
        limit: u64,
        span: Span,
    },
    InternalError {
        message: String,
        span: Span,
    },
}

impl fmt::Display for SirEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SirEvalError::DomainError { op, message, .. } => {
                write!(f, "domain error in '{op}': {message}")
            }
            SirEvalError::AbstractContractExecuted { contract, .. } => {
                write!(f, "cannot directly execute abstract contract '{contract}'")
            }
            SirEvalError::BudgetExhausted { limit, .. } => {
                write!(f, "SIR evaluation step budget ({limit}) exhausted")
            }
            SirEvalError::InternalError { message, .. } => {
                write!(f, "internal SIR interpreter error: {message}")
            }
        }
    }
}

#[derive(Debug, Clone)]
enum Control {
    Val(SirValue),
    Void,
    Return(SirValue),
}

/// Evaluate a `SirFunction` on closed arguments using the independent imperative SIR interpreter.
pub fn evaluate_function(
    module: &SirModule,
    fn_id: FnId,
    args: &[SirValue],
    fuel_limit: u64,
) -> Result<(SirValue, u64), SirEvalError> {
    let func = module
        .function(fn_id)
        .ok_or_else(|| SirEvalError::InternalError {
            message: format!("unknown FnId({})", fn_id.0),
            span: Span::new(vouch_front::span::FileId(0), 0, 0),
        })?;
    let mut env = BTreeMap::new();
    for (p, v) in func.params.iter().zip(args) {
        env.insert(p.id, v.clone());
    }
    let mut fuel = fuel_limit;
    let res = eval_expr_imp(module, &func.body, &mut env, &mut fuel, fuel_limit, None)?;
    let val = match res {
        Control::Val(v) | Control::Return(v) => v,
        Control::Void => {
            return Err(SirEvalError::InternalError {
                message: format!("function '{}' completed without value", func.name),
                span: func.span,
            });
        }
    };
    Ok((val, fuel_limit - fuel))
}

pub fn evaluate_expr_with_locals(
    module: &SirModule,
    expr: &SirExpr,
    locals: &BTreeMap<LocalId, SirValue>,
    fuel_limit: u64,
    contract_override: Option<(ContractId, FnId, &mut u64)>,
) -> Result<SirValue, SirEvalError> {
    let mut env = locals.clone();
    let mut fuel = fuel_limit;
    let res = eval_expr_imp(
        module,
        expr,
        &mut env,
        &mut fuel,
        fuel_limit,
        contract_override,
    )?;
    match res {
        Control::Val(v) | Control::Return(v) => Ok(v),
        Control::Void => Err(SirEvalError::InternalError {
            message: "expression produced no value".to_string(),
            span: expr.span,
        }),
    }
}

fn match_sir_pattern(
    pat: &TypedPattern,
    val: &SirValue,
    bindings: &mut BTreeMap<LocalId, SirValue>,
) -> bool {
    match (pat, val) {
        (TypedPattern::Wildcard(_), _) => true,
        (TypedPattern::Bind { id, .. }, v) => {
            bindings.insert(*id, v.clone());
            true
        }
        (TypedPattern::BoolLit(a, _), SirValue::Bool(b)) => a == b,
        (TypedPattern::IntLit(a, _), SirValue::Int(b)) => a == b,
        (TypedPattern::U64Lit(a, _), SirValue::U64(b)) => a == b,
        (TypedPattern::Tuple(ps, _), SirValue::Tuple(vs)) => {
            ps.len() == vs.len()
                && ps
                    .iter()
                    .zip(vs)
                    .all(|(p, v)| match_sir_pattern(p, v, bindings))
        }
        (TypedPattern::OptionSome(p, _), SirValue::Option(Some(inner))) => {
            match_sir_pattern(p, inner, bindings)
        }
        (TypedPattern::OptionNone(_), SirValue::Option(None)) => true,
        (
            TypedPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload: pat_p,
                ..
            },
            SirValue::Enum {
                id,
                variant_idx: val_idx,
                payload: val_p,
                ..
            },
        ) if enum_id == id && variant_idx == val_idx => match (pat_p, val_p) {
            (None, None) => true,
            (Some(p), Some(v)) => match_sir_pattern(p, v, bindings),
            _ => false,
        },
        _ => false,
    }
}

fn iter_sir_collection(val: &SirValue) -> Vec<SirValue> {
    match val {
        SirValue::List(items) => items.clone(),
        SirValue::Map(entries) => entries
            .iter()
            .map(|(k, v)| SirValue::Tuple(vec![k.clone(), v.clone()]))
            .collect(),
        _ => unreachable!("typechecked collection"),
    }
}

fn eval_expr_imp(
    module: &SirModule,
    expr: &SirExpr,
    env: &mut BTreeMap<LocalId, SirValue>,
    fuel: &mut u64,
    limit: u64,
    mut contract_override: Option<(ContractId, FnId, &mut u64)>,
) -> Result<Control, SirEvalError> {
    if *fuel == 0 {
        return Err(SirEvalError::BudgetExhausted {
            limit,
            span: expr.span,
        });
    }
    *fuel -= 1;

    match &expr.kind {
        TypedExprKind::IntLit(n) => Ok(Control::Val(SirValue::Int(n.clone()))),
        TypedExprKind::U64Lit(u) => Ok(Control::Val(SirValue::U64(*u))),
        TypedExprKind::BoolLit(b) => Ok(Control::Val(SirValue::Bool(*b))),
        TypedExprKind::Local { id, name } => {
            let v = env
                .get(id)
                .cloned()
                .ok_or_else(|| SirEvalError::InternalError {
                    message: format!("unbound local '{name}' ({})", id.0),
                    span: expr.span,
                })?;
            Ok(Control::Val(v))
        }
        TypedExprKind::TupleLit(items) => {
            let mut vs = Vec::with_capacity(items.len());
            for it in items {
                match eval_expr_imp(
                    module,
                    it,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => vs.push(v),
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                }
            }
            Ok(Control::Val(SirValue::Tuple(vs)))
        }
        TypedExprKind::TupleProj { tuple, index } => {
            match eval_expr_imp(module, tuple, env, fuel, limit, contract_override)? {
                Control::Val(SirValue::Tuple(vs)) => Ok(Control::Val(vs[*index].clone())),
                ret @ Control::Return(_) => Ok(ret),
                _ => unreachable!(),
            }
        }
        TypedExprKind::OptionSome { value, .. } => {
            match eval_expr_imp(module, value, env, fuel, limit, contract_override)? {
                Control::Val(v) => Ok(Control::Val(SirValue::Option(Some(Box::new(v))))),
                ret @ Control::Return(_) => Ok(ret),
                Control::Void => unreachable!(),
            }
        }
        TypedExprKind::OptionNone { .. } => Ok(Control::Val(SirValue::Option(None))),
        TypedExprKind::ListLit { items, .. } => {
            let mut vs = Vec::with_capacity(items.len());
            for it in items {
                match eval_expr_imp(
                    module,
                    it,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => vs.push(v),
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                }
            }
            Ok(Control::Val(SirValue::List(vs)))
        }
        TypedExprKind::MapLit { entries, .. } => {
            let mut map = BTreeMap::new();
            for (ke, ve) in entries {
                let kv = match eval_expr_imp(
                    module,
                    ke,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => v,
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                };
                let vv = match eval_expr_imp(
                    module,
                    ve,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => v,
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                };
                map.insert(kv, vv);
            }
            Ok(Control::Val(SirValue::Map(map)))
        }
        TypedExprKind::StructLit { id, fields } => {
            let sdecl = module.struct_decl(*id).unwrap();
            let mut fs = Vec::with_capacity(fields.len());
            for ((fname, _), fexpr) in sdecl.fields.iter().zip(fields) {
                match eval_expr_imp(
                    module,
                    fexpr,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => fs.push((fname.clone(), v)),
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                }
            }
            Ok(Control::Val(SirValue::Struct {
                id: *id,
                name: sdecl.name.clone(),
                fields: fs,
            }))
        }
        TypedExprKind::FieldProj {
            base, field_idx, ..
        } => match eval_expr_imp(module, base, env, fuel, limit, contract_override)? {
            Control::Val(SirValue::Struct { fields, .. }) => {
                Ok(Control::Val(fields[*field_idx].1.clone()))
            }
            ret @ Control::Return(_) => Ok(ret),
            _ => unreachable!(),
        },
        TypedExprKind::EnumLit {
            id,
            variant_idx,
            payload,
        } => {
            let edecl = module.enum_decl(*id).unwrap();
            let vname = edecl.variants[*variant_idx].0.clone();
            let pval = if let Some(pe) = payload {
                match eval_expr_imp(module, pe, env, fuel, limit, contract_override)? {
                    Control::Val(v) => Some(Box::new(v)),
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                }
            } else {
                None
            };
            Ok(Control::Val(SirValue::Enum {
                id: *id,
                enum_name: edecl.name.clone(),
                variant_idx: *variant_idx,
                variant_name: vname,
                payload: pval,
            }))
        }
        TypedExprKind::Unary { op, expr: inner } => {
            let ctrl = eval_expr_imp(module, inner, env, fuel, limit, contract_override)?;
            let v = match ctrl {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };
            match (op, v) {
                (UnaryOp::Neg, SirValue::Int(n)) => Ok(Control::Val(SirValue::Int(-n))),
                (UnaryOp::Not, SirValue::Bool(b)) => Ok(Control::Val(SirValue::Bool(!b))),
                _ => unreachable!(),
            }
        }
        TypedExprKind::Binary { op, lhs, rhs } => {
            let lctrl = eval_expr_imp(
                module,
                lhs,
                env,
                fuel,
                limit,
                contract_override.as_deref_mut(),
            )?;
            let lv = match lctrl {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };

            if *op == BinOp::And {
                return match lv {
                    SirValue::Bool(false) => Ok(Control::Val(SirValue::Bool(false))),
                    SirValue::Bool(true) => {
                        eval_expr_imp(module, rhs, env, fuel, limit, contract_override)
                    }
                    _ => unreachable!(),
                };
            }
            if *op == BinOp::Or {
                return match lv {
                    SirValue::Bool(true) => Ok(Control::Val(SirValue::Bool(true))),
                    SirValue::Bool(false) => {
                        eval_expr_imp(module, rhs, env, fuel, limit, contract_override)
                    }
                    _ => unreachable!(),
                };
            }

            let rctrl = eval_expr_imp(module, rhs, env, fuel, limit, contract_override)?;
            let rv = match rctrl {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };

            let out = match (op, lv, rv) {
                (BinOp::Add, SirValue::Int(a), SirValue::Int(b)) => SirValue::Int(a + b),
                (BinOp::Sub, SirValue::Int(a), SirValue::Int(b)) => SirValue::Int(a - b),
                (BinOp::Mul, SirValue::Int(a), SirValue::Int(b)) => SirValue::Int(a * b),
                (BinOp::Div, SirValue::Int(a), SirValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(SirEvalError::DomainError {
                            op: "div",
                            message: "division by zero".to_string(),
                            span: rhs.span,
                        });
                    }
                    SirValue::Int(a / b)
                }
                (BinOp::Mod, SirValue::Int(a), SirValue::Int(b)) => {
                    if b.is_zero() {
                        return Err(SirEvalError::DomainError {
                            op: "mod",
                            message: "modulo by zero".to_string(),
                            span: rhs.span,
                        });
                    }
                    SirValue::Int(a % b)
                }
                (BinOp::Concat, SirValue::List(mut a), SirValue::List(b)) => {
                    a.extend(b);
                    SirValue::List(a)
                }
                (BinOp::Eq, a, b) => SirValue::Bool(a == b),
                (BinOp::Ne, a, b) => SirValue::Bool(a != b),
                (BinOp::Lt, SirValue::Int(a), SirValue::Int(b)) => SirValue::Bool(a < b),
                (BinOp::Le, SirValue::Int(a), SirValue::Int(b)) => SirValue::Bool(a <= b),
                (BinOp::Gt, SirValue::Int(a), SirValue::Int(b)) => SirValue::Bool(a > b),
                (BinOp::Ge, SirValue::Int(a), SirValue::Int(b)) => SirValue::Bool(a >= b),
                (BinOp::Lt, SirValue::U64(a), SirValue::U64(b)) => SirValue::Bool(a < b),
                (BinOp::Le, SirValue::U64(a), SirValue::U64(b)) => SirValue::Bool(a <= b),
                (BinOp::Gt, SirValue::U64(a), SirValue::U64(b)) => SirValue::Bool(a > b),
                (BinOp::Ge, SirValue::U64(a), SirValue::U64(b)) => SirValue::Bool(a >= b),
                _ => unreachable!(),
            };
            Ok(Control::Val(out))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cctrl = eval_expr_imp(
                module,
                cond,
                env,
                fuel,
                limit,
                contract_override.as_deref_mut(),
            )?;
            let cv = match cctrl {
                Control::Val(SirValue::Bool(b)) => b,
                ret @ Control::Return(_) => return Ok(ret),
                _ => unreachable!(),
            };
            if cv {
                eval_expr_imp(module, then_branch, env, fuel, limit, contract_override)
            } else if let Some(eb) = else_branch {
                eval_expr_imp(module, eb, env, fuel, limit, contract_override)
            } else {
                Ok(Control::Void)
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            let sval = match eval_expr_imp(
                module,
                scrutinee,
                env,
                fuel,
                limit,
                contract_override.as_deref_mut(),
            )? {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };

            let outer_snapshot = env.clone();
            for arm in arms {
                let mut bound = BTreeMap::new();
                if match_sir_pattern(&arm.pattern, &sval, &mut bound) {
                    let mut arm_env = env.clone();
                    arm_env.extend(bound.clone());
                    if let Some(g) = &arm.guard {
                        match eval_expr_imp(
                            module,
                            g,
                            &mut arm_env,
                            fuel,
                            limit,
                            contract_override.as_deref_mut(),
                        )? {
                            Control::Val(SirValue::Bool(true)) => {}
                            Control::Val(SirValue::Bool(false)) => continue,
                            ret @ Control::Return(_) => return Ok(ret),
                            _ => unreachable!(),
                        }
                    }
                    let res = eval_expr_imp(
                        module,
                        &arm.body,
                        &mut arm_env,
                        fuel,
                        limit,
                        contract_override,
                    )?;
                    // Propagate mutations to outer locals (excluding arm-bound pattern vars)!
                    for k in outer_snapshot.keys() {
                        if !bound.contains_key(k)
                            && let Some(updated) = arm_env.get(k)
                        {
                            env.insert(*k, updated.clone());
                        }
                    }
                    return Ok(res);
                }
            }
            Err(SirEvalError::InternalError {
                message: "non-exhaustive match at runtime".to_string(),
                span: expr.span,
            })
        }
        TypedExprKind::Call {
            target,
            callee_name,
            args,
            ..
        } => {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                match eval_expr_imp(
                    module,
                    a,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => arg_vals.push(v),
                    ret @ Control::Return(_) => return Ok(ret),
                    Control::Void => unreachable!(),
                }
            }

            let resolved_fid = match target {
                CallTarget::Function(fid) => *fid,
                CallTarget::Contract(cid) => {
                    if let Some((ov_cid, ov_fid, counter)) = contract_override {
                        if ov_cid == *cid {
                            *counter += 1;
                            ov_fid
                        } else {
                            return Err(SirEvalError::AbstractContractExecuted {
                                contract: callee_name.clone(),
                                span: expr.span,
                            });
                        }
                    } else {
                        return Err(SirEvalError::AbstractContractExecuted {
                            contract: callee_name.clone(),
                            span: expr.span,
                        });
                    }
                }
            };

            let callee = module.function(resolved_fid).unwrap();
            let mut callee_env = BTreeMap::new();
            for (p, v) in callee.params.iter().zip(arg_vals) {
                callee_env.insert(p.id, v);
            }
            let res = eval_expr_imp(module, &callee.body, &mut callee_env, fuel, limit, None)?;
            match res {
                Control::Val(v) | Control::Return(v) => Ok(Control::Val(v)),
                Control::Void => unreachable!(),
            }
        }
        TypedExprKind::ContainerOp(cop) => {
            eval_container_op_imp(module, cop, env, fuel, limit, contract_override)
                .map(Control::Val)
        }
        TypedExprKind::Quantifier {
            kind,
            pattern,
            coll,
            body,
            ..
        } => {
            let cval = match eval_expr_imp(
                module,
                coll,
                env,
                fuel,
                limit,
                contract_override.as_deref_mut(),
            )? {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };
            for item in iter_sir_collection(&cval) {
                let mut q_env = env.clone();
                let mut bound = BTreeMap::new();
                assert!(match_sir_pattern(pattern, &item, &mut bound));
                q_env.extend(bound);
                let bval = match eval_expr_imp(
                    module,
                    body,
                    &mut q_env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(SirValue::Bool(b)) => b,
                    _ => unreachable!(),
                };
                match (kind, bval) {
                    (QuantifierKind::Forall, false) => {
                        return Ok(Control::Val(SirValue::Bool(false)));
                    }
                    (QuantifierKind::Exists, true) => {
                        return Ok(Control::Val(SirValue::Bool(true)));
                    }
                    _ => {}
                }
            }
            let default_res = matches!(kind, QuantifierKind::Forall);
            Ok(Control::Val(SirValue::Bool(default_res)))
        }
        TypedExprKind::Return { value } => {
            match eval_expr_imp(module, value, env, fuel, limit, contract_override)? {
                Control::Val(v) | Control::Return(v) => Ok(Control::Return(v)),
                Control::Void => unreachable!(),
            }
        }
        TypedExprKind::Block { stmts, tail } => {
            let outer_snapshot = env.clone();
            let mut block_declared = Vec::new();
            if let Some(ret) = eval_stmts_imp(
                module,
                stmts,
                env,
                &mut block_declared,
                fuel,
                limit,
                contract_override.as_deref_mut(),
            )? {
                restore_block_scope(env, &outer_snapshot, &block_declared);
                return Ok(Control::Return(ret));
            }
            let out = if let Some(t) = tail {
                eval_expr_imp(module, t, env, fuel, limit, contract_override)?
            } else {
                Control::Void
            };
            restore_block_scope(env, &outer_snapshot, &block_declared);
            Ok(out)
        }
    }
}

fn eval_stmts_imp(
    module: &SirModule,
    stmts: &[TypedStmt],
    env: &mut BTreeMap<LocalId, SirValue>,
    block_declared: &mut Vec<LocalId>,
    fuel: &mut u64,
    limit: u64,
    mut contract_override: Option<(ContractId, FnId, &mut u64)>,
) -> Result<Option<SirValue>, SirEvalError> {
    for s in stmts {
        match s {
            TypedStmt::Let { id, value, .. } => {
                match eval_expr_imp(
                    module,
                    value,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => {
                        block_declared.push(*id);
                        env.insert(*id, v);
                    }
                    Control::Return(r) => return Ok(Some(r)),
                    Control::Void => unreachable!(),
                }
            }
            TypedStmt::Assign { id, value, .. } => {
                match eval_expr_imp(
                    module,
                    value,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => {
                        env.insert(*id, v);
                    }
                    Control::Return(r) => return Ok(Some(r)),
                    Control::Void => unreachable!(),
                }
            }
            TypedStmt::For {
                pattern,
                iter,
                body,
                ..
            } => {
                let cval = match eval_expr_imp(
                    module,
                    iter,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    Control::Val(v) => v,
                    Control::Return(r) => return Ok(Some(r)),
                    Control::Void => unreachable!(),
                };
                for item in iter_sir_collection(&cval) {
                    let pre_iter_snapshot = env.clone();
                    let mut iter_declared = Vec::new();
                    let mut pat_bound = BTreeMap::new();
                    assert!(match_sir_pattern(pattern, &item, &mut pat_bound));
                    for (pid, pval) in pat_bound {
                        iter_declared.push(pid);
                        env.insert(pid, pval);
                    }
                    let early = eval_stmts_imp(
                        module,
                        body,
                        env,
                        &mut iter_declared,
                        fuel,
                        limit,
                        contract_override.as_deref_mut(),
                    )?;
                    restore_block_scope(env, &pre_iter_snapshot, &iter_declared);
                    if let Some(r) = early {
                        return Ok(Some(r));
                    }
                }
            }
            TypedStmt::Expr { expr: e, .. } => {
                if let Control::Return(r) = eval_expr_imp(
                    module,
                    e,
                    env,
                    fuel,
                    limit,
                    contract_override.as_deref_mut(),
                )? {
                    return Ok(Some(r));
                }
            }
        }
    }
    Ok(None)
}

fn restore_block_scope(
    env: &mut BTreeMap<LocalId, SirValue>,
    outer_snapshot: &BTreeMap<LocalId, SirValue>,
    declared_in_block: &[LocalId],
) {
    for id in declared_in_block {
        if let Some(orig) = outer_snapshot.get(id) {
            env.insert(*id, orig.clone());
        } else {
            env.remove(id);
        }
    }
}

fn eval_container_op_imp(
    module: &SirModule,
    cop: &TypedContainerOp,
    env: &mut BTreeMap<LocalId, SirValue>,
    fuel: &mut u64,
    limit: u64,
    mut contract_override: Option<(ContractId, FnId, &mut u64)>,
) -> Result<SirValue, SirEvalError> {
    let mut eval_val = |e: &SirExpr,
                        env: &mut BTreeMap<LocalId, SirValue>,
                        ov: Option<(ContractId, FnId, &mut u64)>|
     -> Result<SirValue, SirEvalError> {
        match eval_expr_imp(module, e, env, fuel, limit, ov)? {
            Control::Val(v) => Ok(v),
            _ => unreachable!("closures and pure container operands cannot early-return"),
        }
    };

    match cop {
        TypedContainerOp::ListLen(list) => {
            let SirValue::List(items) = eval_val(list, env, contract_override)? else {
                unreachable!()
            };
            Ok(SirValue::Int(BigInt::from(items.len())))
        }
        TypedContainerOp::ListIsEmpty(list) => {
            let SirValue::List(items) = eval_val(list, env, contract_override)? else {
                unreachable!()
            };
            Ok(SirValue::Bool(items.is_empty()))
        }
        TypedContainerOp::ListGet { list, index } => {
            let SirValue::List(items) = eval_val(list, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let SirValue::Int(idx) = eval_val(index, env, contract_override)? else {
                unreachable!()
            };
            let found = if idx.is_negative() {
                None
            } else {
                idx.to_usize().and_then(|i| items.get(i).cloned())
            };
            Ok(SirValue::Option(found.map(Box::new)))
        }
        TypedContainerOp::ListContains { list, elem } => {
            let SirValue::List(items) = eval_val(list, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let ev = eval_val(elem, env, contract_override)?;
            Ok(SirValue::Bool(items.contains(&ev)))
        }
        TypedContainerOp::ListSumInt(list) => {
            let SirValue::List(items) = eval_val(list, env, contract_override)? else {
                unreachable!()
            };
            let mut sum = BigInt::zero();
            for it in items {
                let SirValue::Int(n) = it else { unreachable!() };
                sum += n;
            }
            Ok(SirValue::Int(sum))
        }
        TypedContainerOp::ListMap { list, param, body } => {
            let SirValue::List(items) = eval_val(list, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(param.id, it);
                out.push(eval_val(body, &mut cenv, contract_override.as_deref_mut())?);
            }
            Ok(SirValue::List(out))
        }
        TypedContainerOp::ListFilter { list, param, body } => {
            let SirValue::List(items) = eval_val(list, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let mut out = Vec::new();
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(param.id, it.clone());
                if eval_val(body, &mut cenv, contract_override.as_deref_mut())?
                    == SirValue::Bool(true)
                {
                    out.push(it);
                }
            }
            Ok(SirValue::List(out))
        }
        TypedContainerOp::ListFold {
            list,
            init,
            acc_param,
            elem_param,
            body,
        } => {
            let SirValue::List(items) = eval_val(list, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let mut acc = eval_val(init, env, contract_override.as_deref_mut())?;
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(acc_param.id, acc);
                cenv.insert(elem_param.id, it);
                acc = eval_val(body, &mut cenv, contract_override.as_deref_mut())?;
            }
            Ok(acc)
        }
        TypedContainerOp::MapLen(map) => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override)? else {
                unreachable!()
            };
            Ok(SirValue::Int(BigInt::from(entries.len())))
        }
        TypedContainerOp::MapContains { map, key } => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let kv = eval_val(key, env, contract_override)?;
            Ok(SirValue::Bool(entries.contains_key(&kv)))
        }
        TypedContainerOp::MapGet { map, key } => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let kv = eval_val(key, env, contract_override)?;
            Ok(SirValue::Option(entries.get(&kv).cloned().map(Box::new)))
        }
        TypedContainerOp::MapInsert { map, key, val } => {
            let SirValue::Map(mut entries) = eval_val(map, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let kv = eval_val(key, env, contract_override.as_deref_mut())?;
            let vv = eval_val(val, env, contract_override)?;
            entries.insert(kv, vv);
            Ok(SirValue::Map(entries))
        }
        TypedContainerOp::MapKeys(map) => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override)? else {
                unreachable!()
            };
            Ok(SirValue::List(entries.keys().cloned().collect()))
        }
        TypedContainerOp::MapValues(map) => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override)? else {
                unreachable!()
            };
            Ok(SirValue::List(entries.values().cloned().collect()))
        }
        TypedContainerOp::MapMapValues {
            map,
            key_param,
            val_param,
            body,
        } => {
            let SirValue::Map(entries) = eval_val(map, env, contract_override.as_deref_mut())?
            else {
                unreachable!()
            };
            let mut out = BTreeMap::new();
            for (k, v) in entries {
                let mut cenv = env.clone();
                cenv.insert(key_param.id, k.clone());
                cenv.insert(val_param.id, v);
                let nv = eval_val(body, &mut cenv, contract_override.as_deref_mut())?;
                out.insert(k, nv);
            }
            Ok(SirValue::Map(out))
        }
    }
}

trait OptionMutTupleExt<'a> {
    fn as_deref_mut(&mut self) -> Option<(ContractId, FnId, &mut u64)>;
}

impl<'a> OptionMutTupleExt<'a> for Option<(ContractId, FnId, &'a mut u64)> {
    fn as_deref_mut(&mut self) -> Option<(ContractId, FnId, &mut u64)> {
        self.as_mut().map(|(c, f, cnt)| (*c, *f, &mut **cnt))
    }
}

// ============================================================================
// `probe` Engine
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProbeFinding {
    Ambiguous,
    LocalCandidate,
    Infeasible,
    NoResultInDomain,
    UnsatisfiablePrecondition,
    VacuousInputDomain,
    BoundedUnique,
    BoundedConsistentPartial,
    BoundedFeasibleNondet,
    BudgetExhausted,
    EvalError,
}

impl ProbeFinding {
    pub fn exit_code(&self) -> i32 {
        match self {
            ProbeFinding::BoundedUnique | ProbeFinding::BoundedFeasibleNondet => 0,
            ProbeFinding::Ambiguous
            | ProbeFinding::Infeasible
            | ProbeFinding::UnsatisfiablePrecondition => 1,
            ProbeFinding::EvalError => 2,
            ProbeFinding::LocalCandidate
            | ProbeFinding::NoResultInDomain
            | ProbeFinding::VacuousInputDomain
            | ProbeFinding::BoundedConsistentPartial
            | ProbeFinding::BudgetExhausted => 3,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct ProbeReport {
    pub command: &'static str,
    pub target: String,
    pub target_version: Option<String>,
    pub contract_digest: String,
    pub finding: ProbeFinding,
    pub input_domain: String,
    pub output_domain: String,
    pub input_exhausts_type: bool,
    pub output_exhausts_type: bool,
    pub inputs_tried: u64,
    pub valid_inputs: u64,
    pub outputs_tried: u64,
    pub pairs_checked: u64,
    pub exhausted: bool,
    pub active_rules: Vec<String>,
    pub omitted_laws: Vec<String>,
    pub input: Option<BTreeMap<String, SirValue>>,
    pub witnesses: Vec<SirValue>,
    pub error: Option<SirEvalError>,
    pub target_span: Span,
}

pub fn probe_contract(
    module: &SirModule,
    contract: &SirContract,
    input_domain: &InputDomainSpec,
    output_domain: &OutputDomainSpec,
    budget: SearchBudget,
) -> ProbeReport {
    let mut active_rules = Vec::new();
    for r in &contract.requires {
        active_rules.push(format!("requires {}", r.source_text));
    }
    for e in &contract.ensures {
        active_rules.push(format!("ensures |{}| {}", e.binder_name, e.source_text));
    }
    for &lid in &contract.pointwise_laws {
        if let Some(l) = module.law(lid) {
            active_rules.push(format!("law {}", l.name));
        }
    }
    for &did in &contract.decisions {
        if let Some(d) = module.decision(did) {
            active_rules.push(format!("decision {}", d.name));
        }
    }

    let omitted_laws: Vec<String> = contract
        .cross_input_laws
        .iter()
        .filter_map(|&lid| module.law(lid).map(|l| l.name.clone()))
        .collect();

    let make_report = |finding: ProbeFinding,
                       inputs_tried: u64,
                       valid_inputs: u64,
                       outputs_tried: u64,
                       pairs_checked: u64,
                       exhausted: bool,
                       input: Option<&[SirValue]>,
                       witnesses: Vec<SirValue>,
                       error: Option<SirEvalError>| {
        let input_map = input.map(|vals| {
            contract
                .params
                .iter()
                .zip(vals)
                .map(|(p, v)| (p.name.clone(), v.clone()))
                .collect()
        });
        ProbeReport {
            command: "probe",
            target: contract.name.clone(),
            target_version: contract.version.clone(),
            contract_digest: contract.semantic_digest.clone(),
            finding,
            input_domain: input_domain.display_summary(),
            output_domain: output_domain.display_str().to_string(),
            input_exhausts_type: input_domain.exhausts_type(),
            output_exhausts_type: output_domain.exhausts_type(),
            inputs_tried,
            valid_inputs,
            outputs_tried,
            pairs_checked,
            exhausted,
            active_rules: active_rules.clone(),
            omitted_laws: omitted_laws.clone(),
            input: input_map,
            witnesses,
            error,
            target_span: contract.span,
        }
    };

    let mut pre_decisions: Vec<(Vec<SirValue>, SirValue)> = Vec::new();
    let empty_locals = BTreeMap::new();
    for &did in &contract.decisions {
        if let Some(dec) = module.decision(did) {
            let mut dinps = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                match evaluate_expr_with_locals(
                    module,
                    ie,
                    &empty_locals,
                    budget.fuel_per_eval,
                    None,
                ) {
                    Ok(v) => dinps.push(v),
                    Err(e) => {
                        return make_report(
                            ProbeFinding::EvalError,
                            0,
                            0,
                            0,
                            0,
                            false,
                            None,
                            vec![],
                            Some(e),
                        );
                    }
                }
            }
            match evaluate_expr_with_locals(
                module,
                &dec.expect,
                &empty_locals,
                budget.fuel_per_eval,
                None,
            ) {
                Ok(exp_v) => pre_decisions.push((dinps, exp_v)),
                Err(e) => {
                    return make_report(
                        ProbeFinding::EvalError,
                        0,
                        0,
                        0,
                        0,
                        false,
                        None,
                        vec![],
                        Some(e),
                    );
                }
            }
        }
    }

    let (inputs, input_truncated_by_budget) = input_domain.enumerate_bounded(budget.max_inputs);
    let mut inputs_tried = 0u64;
    let mut valid_inputs = 0u64;
    let mut total_pairs = 0u64;
    let mut last_outputs_tried = 0u64;
    let mut sample_nondet: Option<(Vec<SirValue>, Vec<SirValue>)> = None;

    for x in &inputs {
        inputs_tried += 1;
        let mut base_locals = BTreeMap::new();
        for (p, v) in contract.params.iter().zip(x) {
            base_locals.insert(p.id, v.clone());
        }

        let mut req_ok = true;
        for req in &contract.requires {
            match evaluate_expr_with_locals(
                module,
                &req.expr,
                &base_locals,
                budget.fuel_per_eval,
                None,
            ) {
                Ok(SirValue::Bool(true)) => {}
                Ok(SirValue::Bool(false)) => {
                    req_ok = false;
                    break;
                }
                Ok(_) => unreachable!(),
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ProbeFinding::BudgetExhausted,
                        inputs_tried,
                        valid_inputs,
                        0,
                        total_pairs,
                        false,
                        Some(x),
                        vec![],
                        None,
                    );
                }
                Err(e) => {
                    return make_report(
                        ProbeFinding::EvalError,
                        inputs_tried,
                        valid_inputs,
                        0,
                        total_pairs,
                        false,
                        Some(x),
                        vec![],
                        Some(e),
                    );
                }
            }
        }
        if !req_ok {
            continue;
        }
        valid_inputs += 1;

        let mut witnesses_for_x = Vec::new();
        let mut outputs_tried_for_x = 0u64;
        let mut out_iter = output_domain.iter_values().peekable();

        while let Some(y) = out_iter.next() {
            if outputs_tried_for_x >= budget.max_outputs_per_input
                || total_pairs >= budget.max_total_pairs
            {
                return make_report(
                    ProbeFinding::BudgetExhausted,
                    inputs_tried,
                    valid_inputs,
                    outputs_tried_for_x,
                    total_pairs,
                    false,
                    Some(x),
                    witnesses_for_x,
                    None,
                );
            }
            outputs_tried_for_x += 1;
            total_pairs += 1;

            match eval_pointwise_relation(
                module,
                contract,
                &base_locals,
                x,
                &y,
                &pre_decisions,
                budget.fuel_per_eval,
            ) {
                Ok(true) => {
                    witnesses_for_x.push(y);
                    if contract.determinism == Determinism::Deterministic
                        && witnesses_for_x.len() == 2
                    {
                        let out_exhausted_here = out_iter.peek().is_none()
                            && (inputs_tried as usize == inputs.len())
                            && !input_truncated_by_budget;
                        let finding = if omitted_laws.is_empty() {
                            ProbeFinding::Ambiguous
                        } else {
                            ProbeFinding::LocalCandidate
                        };
                        return make_report(
                            finding,
                            inputs_tried,
                            valid_inputs,
                            outputs_tried_for_x,
                            total_pairs,
                            out_exhausted_here,
                            Some(x),
                            witnesses_for_x,
                            None,
                        );
                    }
                }
                Ok(false) => {}
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return make_report(
                        ProbeFinding::BudgetExhausted,
                        inputs_tried,
                        valid_inputs,
                        outputs_tried_for_x,
                        total_pairs,
                        false,
                        Some(x),
                        witnesses_for_x,
                        None,
                    );
                }
                Err(e) => {
                    return make_report(
                        ProbeFinding::EvalError,
                        inputs_tried,
                        valid_inputs,
                        outputs_tried_for_x,
                        total_pairs,
                        false,
                        Some(x),
                        witnesses_for_x,
                        Some(e),
                    );
                }
            }
        }

        last_outputs_tried = outputs_tried_for_x;

        if witnesses_for_x.is_empty() {
            let finding = if output_domain.exhausts_type() {
                ProbeFinding::Infeasible
            } else {
                ProbeFinding::NoResultInDomain
            };
            return make_report(
                finding,
                inputs_tried,
                valid_inputs,
                outputs_tried_for_x,
                total_pairs,
                output_domain.exhausts_type(),
                Some(x),
                vec![],
                None,
            );
        }

        if contract.determinism == Determinism::Nondet
            && witnesses_for_x.len() >= 2
            && sample_nondet.is_none()
        {
            sample_nondet = Some((x.clone(), witnesses_for_x[..2].to_vec()));
        }
    }

    if input_truncated_by_budget {
        return make_report(
            ProbeFinding::BudgetExhausted,
            inputs_tried,
            valid_inputs,
            last_outputs_tried,
            total_pairs,
            false,
            None,
            vec![],
            None,
        );
    }

    if valid_inputs == 0 {
        let finding = if input_domain.exhausts_type() {
            ProbeFinding::UnsatisfiablePrecondition
        } else {
            ProbeFinding::VacuousInputDomain
        };
        return make_report(
            finding,
            inputs_tried,
            0,
            0,
            total_pairs,
            input_domain.exhausts_type(),
            None,
            vec![],
            None,
        );
    }

    if !omitted_laws.is_empty() {
        return make_report(
            ProbeFinding::BoundedConsistentPartial,
            inputs_tried,
            valid_inputs,
            last_outputs_tried,
            total_pairs,
            true,
            None,
            vec![],
            None,
        );
    }

    if contract.determinism == Determinism::Deterministic {
        make_report(
            ProbeFinding::BoundedUnique,
            inputs_tried,
            valid_inputs,
            last_outputs_tried,
            total_pairs,
            true,
            None,
            vec![],
            None,
        )
    } else if let Some((sx, sw)) = sample_nondet {
        make_report(
            ProbeFinding::BoundedFeasibleNondet,
            inputs_tried,
            valid_inputs,
            last_outputs_tried,
            total_pairs,
            true,
            Some(&sx),
            sw,
            None,
        )
    } else {
        make_report(
            ProbeFinding::BoundedFeasibleNondet,
            inputs_tried,
            valid_inputs,
            last_outputs_tried,
            total_pairs,
            true,
            None,
            vec![],
            None,
        )
    }
}

fn eval_pointwise_relation(
    module: &SirModule,
    contract: &SirContract,
    base_locals: &BTreeMap<LocalId, SirValue>,
    x: &[SirValue],
    y: &SirValue,
    pre_decisions: &[(Vec<SirValue>, SirValue)],
    fuel: u64,
) -> Result<bool, SirEvalError> {
    for (dx, dexp) in pre_decisions {
        if dx == x && y != dexp {
            return Ok(false);
        }
    }

    for ens in &contract.ensures {
        let mut ens_locals = base_locals.clone();
        ens_locals.insert(ens.binder_id, y.clone());
        match evaluate_expr_with_locals(module, &ens.expr, &ens_locals, fuel, None)? {
            SirValue::Bool(true) => {}
            SirValue::Bool(false) => return Ok(false),
            _ => unreachable!(),
        }
    }

    for &lid in &contract.pointwise_laws {
        let law = &module.laws[lid.0 as usize];
        if !eval_pointwise_law(module, law, x, y, fuel)? {
            return Ok(false);
        }
    }

    Ok(true)
}

fn eval_pointwise_law(
    module: &SirModule,
    law: &SirLaw,
    x: &[SirValue],
    y: &SirValue,
    fuel: u64,
) -> Result<bool, SirEvalError> {
    let NormalizedLawKind::Pointwise {
        slot_bindings,
        result_binder,
        requires,
        predicate,
    } = &law.kind
    else {
        return Ok(true);
    };

    let empty = BTreeMap::new();
    let mut law_locals = BTreeMap::new();
    for (slot, x_val) in slot_bindings.iter().zip(x) {
        match slot {
            SlotPattern::BindParam(pid) => {
                law_locals.insert(*pid, x_val.clone());
            }
            SlotPattern::ClosedConst(cexpr) => {
                let cval = evaluate_expr_with_locals(module, cexpr, &empty, fuel, None)?;
                if &cval != x_val {
                    return Ok(true);
                }
            }
        }
    }
    law_locals.insert(*result_binder, y.clone());

    for req in requires {
        match evaluate_expr_with_locals(module, &req.expr, &law_locals, fuel, None)? {
            SirValue::Bool(true) => {}
            SirValue::Bool(false) => return Ok(true),
            _ => unreachable!(),
        }
    }

    match evaluate_expr_with_locals(module, predicate, &law_locals, fuel, None)? {
        SirValue::Bool(b) => Ok(b),
        _ => unreachable!(),
    }
}

// ============================================================================
// `check` Engine
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CheckFinding {
    BoundedPassed,
    Falsified,
    VacuousInputDomain,
    BudgetExhausted,
    EvalError,
}

impl CheckFinding {
    pub fn exit_code(&self) -> i32 {
        match self {
            CheckFinding::BoundedPassed => 0,
            CheckFinding::Falsified => 1,
            CheckFinding::EvalError => 2,
            CheckFinding::VacuousInputDomain | CheckFinding::BudgetExhausted => 3,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct FailureDetail {
    pub kind: &'static str,
    pub condition: String,
    pub input: BTreeMap<String, SirValue>,
    pub actual_output: Option<SirValue>,
    pub expected_output: Option<SirValue>,
    pub span: Span,
}

#[derive(Debug, Clone, Serialize)]
pub struct CheckReport {
    pub command: &'static str,
    pub target: String,
    pub contract: Option<String>,
    pub contract_digest: Option<String>,
    pub finding: CheckFinding,
    pub input_domain: Option<String>,
    pub inputs_tried: u64,
    pub valid_calls: u64,
    pub candidate_invocations: u64,
    pub decisions_checked: u64,
    pub cross_laws_checked: Vec<String>,
    pub failure: Option<FailureDetail>,
    pub error: Option<SirEvalError>,
}

pub fn check_candidate(
    module: &SirModule,
    target_fn: &SirFunction,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    external_decisions: &[DecisionCase],
    budget: SearchBudget,
) -> CheckReport {
    let bound_contract: Option<&SirContract> = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
        FnRole::Standalone => None,
    };

    let mut inputs_tried = 0u64;
    let mut valid_calls = 0u64;
    let mut candidate_invocations = 0u64;
    let mut decisions_checked = 0u64;
    let mut cross_laws_checked = Vec::new();

    let finish = |finding: CheckFinding,
                  inputs_tried: u64,
                  valid_calls: u64,
                  candidate_invocations: u64,
                  decisions_checked: u64,
                  cross_laws_checked: Vec<String>,
                  failure: Option<FailureDetail>,
                  error: Option<SirEvalError>| CheckReport {
        command: "check",
        target: target_fn.name.clone(),
        contract: bound_contract.map(|c| c.name.clone()),
        contract_digest: bound_contract.map(|c| c.semantic_digest.clone()),
        finding,
        input_domain: input_domain.map(|d| d.display_summary()),
        inputs_tried,
        valid_calls,
        candidate_invocations,
        decisions_checked,
        cross_laws_checked,
        failure,
        error,
    };

    // 1. Replay active DecisionCases.
    if let Some(contract) = bound_contract {
        let mut all_decs: Vec<&DecisionCase> = contract
            .decisions
            .iter()
            .filter_map(|&did| module.decision(did))
            .collect();
        for ext in external_decisions {
            if ext.target_contract == contract.id {
                all_decs.push(ext);
            }
        }

        let empty = BTreeMap::new();
        for dec in all_decs {
            let mut x_vals = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                match evaluate_expr_with_locals(module, ie, &empty, budget.fuel_per_eval, None) {
                    Ok(v) => x_vals.push(v),
                    Err(e) => {
                        return finish(
                            CheckFinding::EvalError,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            Some(e),
                        );
                    }
                }
            }
            let exp_val = match evaluate_expr_with_locals(
                module,
                &dec.expect,
                &empty,
                budget.fuel_per_eval,
                None,
            ) {
                Ok(v) => v,
                Err(e) => {
                    return finish(
                        CheckFinding::EvalError,
                        inputs_tried,
                        valid_calls,
                        candidate_invocations,
                        decisions_checked,
                        cross_laws_checked,
                        None,
                        Some(e),
                    );
                }
            };

            candidate_invocations += 1;
            let actual =
                match evaluate_function(module, target_fn.id, &x_vals, budget.fuel_per_eval) {
                    Ok((v, _)) => v,
                    Err(SirEvalError::DomainError { message, span, .. }) => {
                        let input_map = contract
                            .params
                            .iter()
                            .zip(&x_vals)
                            .map(|(p, v)| (p.name.clone(), v.clone()))
                            .collect();
                        return finish(
                            CheckFinding::Falsified,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            Some(FailureDetail {
                                kind: "RuntimeDomainError",
                                condition: message,
                                input: input_map,
                                actual_output: None,
                                expected_output: Some(exp_val),
                                span,
                            }),
                            None,
                        );
                    }
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return finish(
                            CheckFinding::BudgetExhausted,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            None,
                        );
                    }
                    Err(e) => {
                        return finish(
                            CheckFinding::EvalError,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            Some(e),
                        );
                    }
                };

            decisions_checked += 1;
            if actual != exp_val {
                let input_map = contract
                    .params
                    .iter()
                    .zip(&x_vals)
                    .map(|(p, v)| (p.name.clone(), v.clone()))
                    .collect();
                return finish(
                    CheckFinding::Falsified,
                    inputs_tried,
                    valid_calls,
                    candidate_invocations,
                    decisions_checked,
                    cross_laws_checked,
                    Some(FailureDetail {
                        kind: "DecisionMismatch",
                        condition: format!("decision {}", dec.name),
                        input: input_map,
                        actual_output: Some(actual),
                        expected_output: Some(exp_val),
                        span: dec.span,
                    }),
                    None,
                );
            }
        }
    }

    // 2. Check across `input_domain` if provided.
    let mut domain_points: Option<(Vec<Vec<SirValue>>, bool)> = None;
    if let Some(dom) = input_domain {
        let (points, truncated) = dom.enumerate_bounded(budget.max_inputs);
        for x in &points {
            inputs_tried += 1;
            let mut base_locals = BTreeMap::new();
            let reqs = if let Some(c) = bound_contract {
                for (p, v) in c.params.iter().zip(x) {
                    base_locals.insert(p.id, v.clone());
                }
                &c.requires
            } else {
                for (p, v) in target_fn.params.iter().zip(x) {
                    base_locals.insert(p.id, v.clone());
                }
                &target_fn.requires
            };

            let mut req_ok = true;
            for r in reqs {
                match evaluate_expr_with_locals(
                    module,
                    &r.expr,
                    &base_locals,
                    budget.fuel_per_eval,
                    None,
                ) {
                    Ok(SirValue::Bool(true)) => {}
                    Ok(SirValue::Bool(false)) => {
                        req_ok = false;
                        break;
                    }
                    Ok(_) => unreachable!(),
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return finish(
                            CheckFinding::BudgetExhausted,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            None,
                        );
                    }
                    Err(e) => {
                        return finish(
                            CheckFinding::EvalError,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            Some(e),
                        );
                    }
                }
            }
            if !req_ok {
                continue;
            }

            valid_calls += 1;
            candidate_invocations += 1;
            let actual = match evaluate_function(module, target_fn.id, x, budget.fuel_per_eval) {
                Ok((v, _)) => v,
                Err(SirEvalError::DomainError { message, span, .. }) => {
                    let input_map = target_fn
                        .params
                        .iter()
                        .zip(x)
                        .map(|(p, v)| (p.name.clone(), v.clone()))
                        .collect();
                    return finish(
                        CheckFinding::Falsified,
                        inputs_tried,
                        valid_calls,
                        candidate_invocations,
                        decisions_checked,
                        cross_laws_checked,
                        Some(FailureDetail {
                            kind: "RuntimeDomainError",
                            condition: message,
                            input: input_map,
                            actual_output: None,
                            expected_output: None,
                            span,
                        }),
                        None,
                    );
                }
                Err(SirEvalError::BudgetExhausted { .. }) => {
                    return finish(
                        CheckFinding::BudgetExhausted,
                        inputs_tried,
                        valid_calls,
                        candidate_invocations,
                        decisions_checked,
                        cross_laws_checked,
                        None,
                        None,
                    );
                }
                Err(e) => {
                    return finish(
                        CheckFinding::EvalError,
                        inputs_tried,
                        valid_calls,
                        candidate_invocations,
                        decisions_checked,
                        cross_laws_checked,
                        None,
                        Some(e),
                    );
                }
            };

            if let Some(contract) = bound_contract {
                for ens in &contract.ensures {
                    let mut ens_locals = base_locals.clone();
                    ens_locals.insert(ens.binder_id, actual.clone());
                    match evaluate_expr_with_locals(
                        module,
                        &ens.expr,
                        &ens_locals,
                        budget.fuel_per_eval,
                        None,
                    ) {
                        Ok(SirValue::Bool(true)) => {}
                        Ok(SirValue::Bool(false)) => {
                            let input_map = contract
                                .params
                                .iter()
                                .zip(x)
                                .map(|(p, v)| (p.name.clone(), v.clone()))
                                .collect();
                            return finish(
                                CheckFinding::Falsified,
                                inputs_tried,
                                valid_calls,
                                candidate_invocations,
                                decisions_checked,
                                cross_laws_checked,
                                Some(FailureDetail {
                                    kind: "EnsuresViolated",
                                    condition: ens.source_text.clone(),
                                    input: input_map,
                                    actual_output: Some(actual),
                                    expected_output: None,
                                    span: ens.span,
                                }),
                                None,
                            );
                        }
                        Ok(_) => unreachable!(),
                        Err(e) => {
                            return finish(
                                CheckFinding::EvalError,
                                inputs_tried,
                                valid_calls,
                                candidate_invocations,
                                decisions_checked,
                                cross_laws_checked,
                                None,
                                Some(e),
                            );
                        }
                    }
                }

                for &lid in &contract.pointwise_laws {
                    let law = &module.laws[lid.0 as usize];
                    match eval_pointwise_law(module, law, x, &actual, budget.fuel_per_eval) {
                        Ok(true) => {}
                        Ok(false) => {
                            let input_map = contract
                                .params
                                .iter()
                                .zip(x)
                                .map(|(p, v)| (p.name.clone(), v.clone()))
                                .collect();
                            return finish(
                                CheckFinding::Falsified,
                                inputs_tried,
                                valid_calls,
                                candidate_invocations,
                                decisions_checked,
                                cross_laws_checked,
                                Some(FailureDetail {
                                    kind: "LawViolated",
                                    condition: format!("law {}: {}", law.name, law.source_text),
                                    input: input_map,
                                    actual_output: Some(actual),
                                    expected_output: None,
                                    span: law.span,
                                }),
                                None,
                            );
                        }
                        Err(e) => {
                            return finish(
                                CheckFinding::EvalError,
                                inputs_tried,
                                valid_calls,
                                candidate_invocations,
                                decisions_checked,
                                cross_laws_checked,
                                None,
                                Some(e),
                            );
                        }
                    }
                }
            }
        }
        domain_points = Some((points, truncated));
    }

    // 3. Sample cross-input `SirLaw`s independently (T04: `swap_neighbors`, `split_two`, etc.).
    if let Some(contract) = bound_contract
        && !contract.cross_input_laws.is_empty()
    {
        let default_profile = SamplingProfile::default();
        let profile = sampling_profile.unwrap_or(&default_profile);
        let c_param_tys: Vec<ValType> = contract.params.iter().map(|p| p.ty.clone()).collect();

        for &lid in &contract.cross_input_laws {
            let law = &module.laws[lid.0 as usize];
            let l_param_tys: Vec<ValType> = law.params.iter().map(|p| p.ty.clone()).collect();

            let law_tuples: Vec<Vec<SirValue>> = if let Some((pts, _)) = &domain_points
                && l_param_tys == c_param_tys
            {
                pts.clone()
            } else {
                generate_law_samples(module, law, profile, budget.max_inputs.min(512) as usize)
            };

            if law_tuples.is_empty() {
                continue;
            }
            cross_laws_checked.push(law.name.clone());

            for u_vals in &law_tuples {
                let mut law_locals = BTreeMap::new();
                for (p, v) in law.params.iter().zip(u_vals) {
                    law_locals.insert(p.id, v.clone());
                }

                // Verify contract preconditions hold at every call event in `law`, plus `law.requires`.
                let mut precond_ok = true;
                for ev in &law.call_events {
                    let mut c_args = Vec::with_capacity(ev.args.len());
                    for ae in &ev.args {
                        let mut c = 0u64;
                        match evaluate_expr_with_locals(
                            module,
                            ae,
                            &law_locals,
                            budget.fuel_per_eval,
                            Some((contract.id, target_fn.id, &mut c)),
                        ) {
                            Ok(v) => {
                                candidate_invocations += c;
                                c_args.push(v);
                            }
                            Err(_) => {
                                precond_ok = false;
                                break;
                            }
                        }
                    }
                    if !precond_ok {
                        break;
                    }
                    let mut c_locals = BTreeMap::new();
                    for (cp, cv) in contract.params.iter().zip(&c_args) {
                        c_locals.insert(cp.id, cv.clone());
                    }
                    for creq in &contract.requires {
                        match evaluate_expr_with_locals(
                            module,
                            &creq.expr,
                            &c_locals,
                            budget.fuel_per_eval,
                            None,
                        ) {
                            Ok(SirValue::Bool(true)) => {}
                            _ => {
                                precond_ok = false;
                                break;
                            }
                        }
                    }
                    if !precond_ok {
                        break;
                    }
                }
                if !precond_ok {
                    continue;
                }

                let mut guard_ok = true;
                for r in &law.requires {
                    let mut calls = 0u64;
                    match evaluate_expr_with_locals(
                        module,
                        &r.expr,
                        &law_locals,
                        budget.fuel_per_eval,
                        Some((contract.id, target_fn.id, &mut calls)),
                    ) {
                        Ok(SirValue::Bool(true)) => candidate_invocations += calls,
                        Ok(SirValue::Bool(false)) => {
                            candidate_invocations += calls;
                            guard_ok = false;
                            break;
                        }
                        Ok(_) => unreachable!(),
                        Err(e) => {
                            return finish(
                                CheckFinding::EvalError,
                                inputs_tried,
                                valid_calls,
                                candidate_invocations,
                                decisions_checked,
                                cross_laws_checked,
                                None,
                                Some(e),
                            );
                        }
                    }
                }
                if !guard_ok {
                    continue;
                }

                let mut calls = 0u64;
                match evaluate_expr_with_locals(
                    module,
                    &law.raw_body,
                    &law_locals,
                    budget.fuel_per_eval,
                    Some((contract.id, target_fn.id, &mut calls)),
                ) {
                    Ok(SirValue::Bool(true)) => {
                        valid_calls += 1;
                        candidate_invocations += calls;
                    }
                    Ok(SirValue::Bool(false)) => {
                        valid_calls += 1;
                        candidate_invocations += calls;
                        let input_map = law
                            .params
                            .iter()
                            .zip(u_vals)
                            .map(|(p, v)| (p.name.clone(), v.clone()))
                            .collect();
                        return finish(
                            CheckFinding::Falsified,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            Some(FailureDetail {
                                kind: "CrossLawViolated",
                                condition: format!("law {}", law.name),
                                input: input_map,
                                actual_output: None,
                                expected_output: None,
                                span: law.span,
                            }),
                            None,
                        );
                    }
                    Ok(_) => unreachable!(),
                    Err(e) => {
                        return finish(
                            CheckFinding::EvalError,
                            inputs_tried,
                            valid_calls,
                            candidate_invocations,
                            decisions_checked,
                            cross_laws_checked,
                            None,
                            Some(e),
                        );
                    }
                }
            }
        }
    }

    if let Some((_, true)) = domain_points {
        return finish(
            CheckFinding::BudgetExhausted,
            inputs_tried,
            valid_calls,
            candidate_invocations,
            decisions_checked,
            cross_laws_checked,
            None,
            None,
        );
    }

    if valid_calls == 0 && decisions_checked == 0 {
        return finish(
            CheckFinding::VacuousInputDomain,
            inputs_tried,
            0,
            candidate_invocations,
            0,
            cross_laws_checked,
            None,
            None,
        );
    }

    finish(
        CheckFinding::BoundedPassed,
        inputs_tried,
        valid_calls,
        candidate_invocations,
        decisions_checked,
        cross_laws_checked,
        None,
        None,
    )
}

fn generate_law_samples(
    module: &SirModule,
    law: &SirLaw,
    profile: &SamplingProfile,
    max_tuples: usize,
) -> Vec<Vec<SirValue>> {
    let mut acc: Vec<Vec<SirValue>> = vec![Vec::new()];
    let per_slot_cap = if law.params.len() >= 4 { 4 } else { 16 };
    for p in &law.params {
        let pvals = profile.sample_type(module, &p.ty, per_slot_cap);
        if pvals.is_empty() {
            return vec![];
        }
        let mut next = Vec::new();
        'outer: for prefix in &acc {
            for v in &pvals {
                if next.len() >= max_tuples {
                    break 'outer;
                }
                let mut row = prefix.clone();
                row.push(v.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    acc
}

// ============================================================================
// Candidate Semantic Diff
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DiffFinding {
    NoDifferenceInDomain,
    DifferenceFound,
    VacuousInputDomain,
    BudgetExhausted,
    EvalError,
}

impl DiffFinding {
    pub fn exit_code(&self) -> i32 {
        match self {
            DiffFinding::NoDifferenceInDomain => 0,
            DiffFinding::DifferenceFound => 1,
            DiffFinding::EvalError => 2,
            DiffFinding::VacuousInputDomain | DiffFinding::BudgetExhausted => 3,
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DecisionFlip {
    pub decision: String,
    pub expected: SirValue,
    pub old_output: SirValue,
    pub new_output: SirValue,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiffWitness {
    pub input: BTreeMap<String, SirValue>,
    pub old_output: SirValue,
    pub new_output: SirValue,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiffReport {
    pub command: &'static str,
    pub old_target: String,
    pub new_target: String,
    pub same_contract_digest: Option<bool>,
    pub finding: DiffFinding,
    pub inputs_compared: u64,
    pub first_diff: Option<DiffWitness>,
    pub flipped_decisions: Vec<String>,
    pub decision_details: Vec<DecisionFlip>,
}

pub fn diff_candidates(
    old_mod: &SirModule,
    old_fn: &SirFunction,
    new_mod: &SirModule,
    new_fn: &SirFunction,
    input_domain: Option<&InputDomainSpec>,
    decisions: &[DecisionCase],
    budget: SearchBudget,
) -> DiffReport {
    let old_c = match old_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => old_mod.contract(cid),
        FnRole::Standalone => None,
    };
    let new_c = match new_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => new_mod.contract(cid),
        FnRole::Standalone => None,
    };
    let same_contract_digest = match (old_c, new_c) {
        (Some(a), Some(b)) => Some(a.semantic_digest == b.semantic_digest),
        _ => None,
    };

    let mut inputs_compared = 0u64;
    let mut first_diff: Option<DiffWitness> = None;
    let mut flipped_decisions = Vec::new();
    let mut decision_details = Vec::new();
    let empty = BTreeMap::new();

    for dec in decisions {
        let mut x = Vec::with_capacity(dec.inputs.len());
        for ie in &dec.inputs {
            if let Ok(v) =
                evaluate_expr_with_locals(old_mod, ie, &empty, budget.fuel_per_eval, None)
            {
                x.push(v);
            }
        }
        if x.len() != old_fn.params.len() {
            continue;
        }
        let Ok(exp_y) =
            evaluate_expr_with_locals(old_mod, &dec.expect, &empty, budget.fuel_per_eval, None)
        else {
            continue;
        };
        let Ok((old_y, _)) = evaluate_function(old_mod, old_fn.id, &x, budget.fuel_per_eval) else {
            continue;
        };
        let Ok((new_y, _)) = evaluate_function(new_mod, new_fn.id, &x, budget.fuel_per_eval) else {
            continue;
        };
        inputs_compared += 1;
        if old_y != new_y {
            flipped_decisions.push(dec.name.clone());
            decision_details.push(DecisionFlip {
                decision: dec.name.clone(),
                expected: exp_y,
                old_output: old_y.clone(),
                new_output: new_y.clone(),
            });
            if first_diff.is_none() {
                let input_map = old_fn
                    .params
                    .iter()
                    .zip(&x)
                    .map(|(p, v)| (p.name.clone(), v.clone()))
                    .collect();
                first_diff = Some(DiffWitness {
                    input: input_map,
                    old_output: old_y,
                    new_output: new_y,
                });
            }
        }
    }

    if let Some(dom) = input_domain {
        let (points, truncated) = dom.enumerate_bounded(budget.max_inputs);
        for x in &points {
            let Ok((old_y, _)) = evaluate_function(old_mod, old_fn.id, x, budget.fuel_per_eval)
            else {
                return DiffReport {
                    command: "diff",
                    old_target: old_fn.name.clone(),
                    new_target: new_fn.name.clone(),
                    same_contract_digest,
                    finding: DiffFinding::EvalError,
                    inputs_compared,
                    first_diff,
                    flipped_decisions,
                    decision_details,
                };
            };
            let Ok((new_y, _)) = evaluate_function(new_mod, new_fn.id, x, budget.fuel_per_eval)
            else {
                return DiffReport {
                    command: "diff",
                    old_target: old_fn.name.clone(),
                    new_target: new_fn.name.clone(),
                    same_contract_digest,
                    finding: DiffFinding::EvalError,
                    inputs_compared,
                    first_diff,
                    flipped_decisions,
                    decision_details,
                };
            };
            inputs_compared += 1;
            if old_y != new_y && first_diff.is_none() {
                let input_map = old_fn
                    .params
                    .iter()
                    .zip(x)
                    .map(|(p, v)| (p.name.clone(), v.clone()))
                    .collect();
                first_diff = Some(DiffWitness {
                    input: input_map,
                    old_output: old_y,
                    new_output: new_y,
                });
            }
        }
        if truncated && first_diff.is_none() {
            return DiffReport {
                command: "diff",
                old_target: old_fn.name.clone(),
                new_target: new_fn.name.clone(),
                same_contract_digest,
                finding: DiffFinding::BudgetExhausted,
                inputs_compared,
                first_diff: None,
                flipped_decisions,
                decision_details,
            };
        }
    }

    let finding = if first_diff.is_some() {
        DiffFinding::DifferenceFound
    } else if inputs_compared == 0 {
        DiffFinding::VacuousInputDomain
    } else {
        DiffFinding::NoDifferenceInDomain
    };

    DiffReport {
        command: "diff",
        old_target: old_fn.name.clone(),
        new_target: new_fn.name.clone(),
        same_contract_digest,
        finding,
        inputs_compared,
        first_diff,
        flipped_decisions,
        decision_details,
    }
}

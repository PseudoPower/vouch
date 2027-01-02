#![forbid(unsafe_code)]

pub mod contract_diff;
pub mod cross_probe;
pub mod shrink;

pub use contract_diff::{
    ContractBehaviorWitness, ContractDiffFinding, ContractDiffReport, diff_contracts,
};
pub use cross_probe::{
    BehaviorTableEntry, CrossProbeFinding, CrossProbeReport, probe_contract_cross_laws,
};
pub use shrink::{
    CorpusCase, DEFAULT_SHRINK_ORDER, FalsifyReport, MinimalityStatus, ShrinkBudget, ShrinkReport,
    TypedCorpusValue, falsify_candidate, load_corpus, save_corpus, shrink_counterexample,
};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::ser::{SerializeMap, SerializeSeq, Serializer};
use serde::{Deserialize, Serialize};

use vouch_front::ast::{
    BinOp, Determinism, EnumId, ParamMode, QuantifierKind, StructId, UnaryOp, ValType,
};
use vouch_front::sema::{
    CallEventId, CallTarget, ContractId, FnId, FnRole, LocalId, TypedContainerOp, TypedExprKind,
    TypedPattern, TypedStmt,
};
use vouch_front::span::Span;
use vouch_sir::{
    DecisionCase, DecisionExpect, NormalizedLawKind, SirContract, SirExpr, SirFunction, SirLaw,
    SirModule, SirViaClause, SlotPattern,
};

/// Canonical runtime value of the independent SIR interpreter (`vouch-explore`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
pub enum SirValue {
    Bool(bool),
    Int(BigInt),
    I64(i64),
    U64(u64),
    U32(u32),
    U8(u8),
    Bytes(Vec<u8>),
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
    Checked {
        pred_id: FnId,
        pred_name: String,
        value: Box<SirValue>,
    },
}

impl fmt::Display for SirValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SirValue::Bool(b) => write!(f, "{b}"),
            SirValue::Int(n) => write!(f, "{n}"),
            SirValue::I64(i) => write!(f, "{i}"),
            SirValue::U64(u) => write!(f, "{u}"),
            SirValue::U32(u) => write!(f, "{u}"),
            SirValue::U8(u) => write!(f, "{u}"),
            SirValue::Bytes(bs) => {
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
            SirValue::Checked {
                pred_name, value, ..
            } => write!(f, "Checked<{pred_name}>({value})"),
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
            SirValue::I64(i) => serializer.serialize_i64(*i),
            SirValue::U64(u) => serializer.serialize_u64(*u),
            SirValue::U32(u) => serializer.serialize_u32(*u),
            SirValue::U8(u) => serializer.serialize_u8(*u),
            SirValue::Bytes(bs) => serializer.serialize_bytes(bs),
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
            SirValue::Checked { value, .. } => {
                let mut m = serializer.serialize_map(Some(1))?;
                m.serialize_entry("Checked", value)?;
                m.end()
            }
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
        self.sample_type_depth(module, ty, max_items, 0)
    }

    fn sample_type_depth(
        &self,
        module: &SirModule,
        ty: &ValType,
        max_items: usize,
        depth: usize,
    ) -> Vec<SirValue> {
        const MAX_SAMPLE_DEPTH: usize = 5;
        if max_items == 0 {
            return vec![];
        }
        match ty {
            ValType::Bool => vec![SirValue::Bool(false), SirValue::Bool(true)],
            ValType::I64 => [0, 1, -1, 2, -2, i64::MAX, i64::MIN]
                .into_iter()
                .take(max_items)
                .map(SirValue::I64)
                .collect(),
            ValType::U64 => self.u64_keys.iter().copied().map(SirValue::U64).collect(),
            ValType::U32 => [0, 1, 2, u32::MAX]
                .into_iter()
                .take(max_items)
                .map(SirValue::U32)
                .collect(),
            ValType::U8 => [0, 1, 2, u8::MAX]
                .into_iter()
                .take(max_items)
                .map(SirValue::U8)
                .collect(),
            ValType::Bytes => [
                Vec::new(),
                vec![0],
                vec![1],
                b"ab".to_vec(),
                vec![0, u8::MAX],
            ]
            .into_iter()
            .take(max_items)
            .map(SirValue::Bytes)
            .collect(),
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
            ValType::Map(k_ty, v_ty) => {
                let mut out = vec![SirValue::Map(BTreeMap::new())];
                if max_items == 1 || depth >= MAX_SAMPLE_DEPTH {
                    return out;
                }
                let dedup_take = |items: Vec<SirValue>, cap: usize| -> Vec<SirValue> {
                    let mut seen_items = BTreeSet::new();
                    let mut acc = Vec::new();
                    for item in items {
                        if seen_items.insert(item.clone()) {
                            acc.push(item);
                            if acc.len() >= cap {
                                break;
                            }
                        }
                    }
                    acc
                };
                let keys = dedup_take(self.sample_type_depth(module, k_ty, 4, depth + 1), 3);
                let vals = dedup_take(self.sample_type_depth(module, v_ty, 3, depth + 1), 3);

                if !keys.is_empty() && !vals.is_empty() {
                    fn push_unique_map(
                        out: &mut Vec<SirValue>,
                        seen: &mut BTreeSet<SirValue>,
                        max_items: usize,
                        m: BTreeMap<SirValue, SirValue>,
                    ) -> bool {
                        if out.len() >= max_items {
                            return false;
                        }
                        let sv = SirValue::Map(m);
                        if seen.insert(sv.clone()) {
                            out.push(sv);
                        }
                        out.len() < max_items
                    }

                    let mut seen = BTreeSet::new();
                    seen.insert(out[0].clone());

                    'one: for k in &keys {
                        for v in &vals {
                            if !push_unique_map(
                                &mut out,
                                &mut seen,
                                max_items,
                                BTreeMap::from([(k.clone(), v.clone())]),
                            ) {
                                break 'one;
                            }
                        }
                    }

                    if out.len() < max_items && keys.len() >= 2 {
                        'two: for v0 in &vals {
                            for v1 in &vals {
                                if !push_unique_map(
                                    &mut out,
                                    &mut seen,
                                    max_items,
                                    BTreeMap::from([
                                        (keys[0].clone(), v0.clone()),
                                        (keys[1].clone(), v1.clone()),
                                    ]),
                                ) {
                                    break 'two;
                                }
                            }
                        }
                    }

                    if out.len() < max_items && keys.len() >= 3 {
                        'three: for v0 in &vals {
                            for v1 in &vals {
                                for v2 in &vals {
                                    if !push_unique_map(
                                        &mut out,
                                        &mut seen,
                                        max_items,
                                        BTreeMap::from([
                                            (keys[0].clone(), v0.clone()),
                                            (keys[1].clone(), v1.clone()),
                                            (keys[2].clone(), v2.clone()),
                                        ]),
                                    ) {
                                        break 'three;
                                    }
                                }
                            }
                        }
                    }
                }
                out
            }
            ValType::Struct(sid, sname) => {
                if depth > MAX_SAMPLE_DEPTH {
                    return vec![];
                }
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
                        self.sample_type_depth(module, fty, 16, depth + 1)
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
            ValType::Enum(eid, ename) => {
                let Some(edecl) = module.enum_decl(*eid) else {
                    return vec![];
                };
                let mut out = Vec::new();
                for (vidx, (vname, pty_opt)) in edecl.variants.iter().enumerate() {
                    if pty_opt.is_none() {
                        out.push(SirValue::Enum {
                            id: *eid,
                            enum_name: ename.clone(),
                            variant_idx: vidx,
                            variant_name: vname.clone(),
                            payload: None,
                        });
                        if out.len() >= max_items {
                            return out;
                        }
                    }
                }
                if out.len() < max_items && depth < MAX_SAMPLE_DEPTH {
                    let mut variant_samples: Vec<(usize, &str, Vec<SirValue>)> = Vec::new();
                    for (vidx, (vname, pty_opt)) in edecl.variants.iter().enumerate() {
                        if let Some(pty) = pty_opt {
                            let pvals = self.sample_type_depth(module, pty, 8, depth + 1);
                            if !pvals.is_empty() {
                                variant_samples.push((vidx, vname.as_str(), pvals));
                            }
                        }
                    }
                    let max_round = variant_samples
                        .iter()
                        .map(|(_, _, pvals)| pvals.len())
                        .max()
                        .unwrap_or(0);
                    'rr: for round in 0..max_round {
                        for (vidx, vname, pvals) in &variant_samples {
                            if let Some(pv) = pvals.get(round) {
                                out.push(SirValue::Enum {
                                    id: *eid,
                                    enum_name: ename.clone(),
                                    variant_idx: *vidx,
                                    variant_name: (*vname).to_string(),
                                    payload: Some(Box::new(pv.clone())),
                                });
                                if out.len() >= max_items {
                                    break 'rr;
                                }
                            }
                        }
                    }
                }
                out
            }
            ValType::List(elem_ty) => {
                if depth > MAX_SAMPLE_DEPTH {
                    return vec![SirValue::List(vec![])];
                }
                let elems = self.sample_type_depth(module, elem_ty, 8, depth + 1);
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
            ValType::Option(inner_ty) => {
                if depth > MAX_SAMPLE_DEPTH {
                    return vec![SirValue::Option(None)];
                }
                let mut out = vec![SirValue::Option(None)];
                for v in
                    self.sample_type_depth(module, inner_ty, max_items.saturating_sub(1), depth + 1)
                {
                    if out.len() >= max_items {
                        break;
                    }
                    out.push(SirValue::Option(Some(Box::new(v))));
                }
                out
            }
            ValType::Tuple(elem_tys) => {
                if elem_tys.is_empty() {
                    return vec![SirValue::Tuple(vec![])];
                }
                if depth > MAX_SAMPLE_DEPTH {
                    return vec![];
                }
                let per_slot = if elem_tys.len() >= 3 { 4 } else { 8 };
                let mut acc: Vec<Vec<SirValue>> = vec![Vec::new()];
                for ety in elem_tys {
                    let evals = self.sample_type_depth(module, ety, per_slot, depth + 1);
                    if evals.is_empty() {
                        return vec![];
                    }
                    let mut next = Vec::new();
                    'tup: for prefix in &acc {
                        for ev in &evals {
                            if next.len() >= max_items {
                                break 'tup;
                            }
                            let mut row = prefix.clone();
                            row.push(ev.clone());
                            next.push(row);
                        }
                    }
                    acc = next;
                }
                acc.into_iter().map(SirValue::Tuple).collect()
            }
            ValType::Checked {
                inner,
                pred_id,
                pred_name,
            } => {
                if depth > MAX_SAMPLE_DEPTH {
                    return vec![];
                }
                let inner_cap = max_items.saturating_mul(8).max(32);
                let fuel = SearchBudget::default().fuel_per_eval;
                let resolved_pred_id = module
                    .function(*pred_id)
                    .or_else(|| module.find_function(pred_name))
                    .map_or(*pred_id, |f| f.id);
                let mut out = Vec::new();
                for cand in self.sample_type_depth(module, inner, inner_cap, depth + 1) {
                    if eval_checked_predicate(module, resolved_pred_id, pred_name, &cand, fuel) {
                        out.push(SirValue::Checked {
                            pred_id: resolved_pred_id,
                            pred_name: pred_name.clone(),
                            value: Box::new(cand),
                        });
                        if out.len() >= max_items {
                            break;
                        }
                    }
                }
                out
            }
        }
    }

    /// Build a bounded `InputDomainSpec::ExplicitPoints` over `params` by sampling each
    /// parameter's `ValType` (including `ValType::Checked`, filtering by predicate `P`).
    pub fn sample_input_domain(
        &self,
        module: &SirModule,
        params: &[vouch_sir::SirParam],
        max_points: usize,
    ) -> InputDomainSpec {
        let param_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        if params.is_empty() {
            return InputDomainSpec::ExplicitPoints {
                param_names,
                points: vec![vec![]],
                display: "1 sampled point(s)".to_string(),
            };
        }
        let per_slot = if params.len() >= 4 {
            4
        } else if params.len() >= 2 {
            16
        } else {
            max_points
        };
        let mut acc: Vec<Vec<SirValue>> = vec![Vec::new()];
        for p in params {
            let pvals = self.sample_type(module, &p.ty, per_slot);
            if pvals.is_empty() {
                acc.clear();
                break;
            }
            let mut next = Vec::new();
            'outer: for prefix in &acc {
                for v in &pvals {
                    if next.len() >= max_points {
                        break 'outer;
                    }
                    let mut row = prefix.clone();
                    row.push(v.clone());
                    next.push(row);
                }
            }
            acc = next;
        }
        let display = format!("{} sampled point(s)", acc.len());
        InputDomainSpec::ExplicitPoints {
            param_names,
            points: acc,
            display,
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
    I64Range {
        min: i64,
        max: i64,
        exhausts_type: bool,
        display: String,
    },
    U32Range {
        min: u32,
        max: u32,
        exhausts_type: bool,
        display: String,
    },
    U8Range {
        min: u8,
        max: u8,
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

    pub fn i64_range(min: i64, max: i64, display: impl Into<String>) -> Result<Self, String> {
        if min > max {
            return Err(format!("empty i64 range: min ({min}) > max ({max})"));
        }
        Ok(ScalarDomain::I64Range {
            min,
            max,
            exhausts_type: min == i64::MIN && max == i64::MAX,
            display: display.into(),
        })
    }

    pub fn u32_range(min: u32, max: u32, display: impl Into<String>) -> Result<Self, String> {
        if min > max {
            return Err(format!("empty u32 range: min ({min}) > max ({max})"));
        }
        Ok(ScalarDomain::U32Range {
            min,
            max,
            exhausts_type: min == 0 && max == u32::MAX,
            display: display.into(),
        })
    }

    pub fn u8_range(min: u8, max: u8, display: impl Into<String>) -> Result<Self, String> {
        if min > max {
            return Err(format!("empty u8 range: min ({min}) > max ({max})"));
        }
        Ok(ScalarDomain::U8Range {
            min,
            max,
            exhausts_type: min == 0 && max == u8::MAX,
            display: display.into(),
        })
    }

    pub fn ty(&self) -> ValType {
        match self {
            ScalarDomain::Bool { .. } => ValType::Bool,
            ScalarDomain::IntRange { .. } => ValType::Int,
            ScalarDomain::U64Range { .. } => ValType::U64,
            ScalarDomain::I64Range { .. } => ValType::I64,
            ScalarDomain::U32Range { .. } => ValType::U32,
            ScalarDomain::U8Range { .. } => ValType::U8,
        }
    }

    pub fn exhausts_type(&self) -> bool {
        match self {
            ScalarDomain::Bool { exhausts_type, .. } => *exhausts_type,
            ScalarDomain::IntRange { .. } => false,
            ScalarDomain::U64Range { exhausts_type, .. }
            | ScalarDomain::I64Range { exhausts_type, .. }
            | ScalarDomain::U32Range { exhausts_type, .. }
            | ScalarDomain::U8Range { exhausts_type, .. } => *exhausts_type,
        }
    }

    pub fn display_str(&self) -> &str {
        match self {
            ScalarDomain::Bool { display, .. }
            | ScalarDomain::IntRange { display, .. }
            | ScalarDomain::U64Range { display, .. }
            | ScalarDomain::I64Range { display, .. }
            | ScalarDomain::U32Range { display, .. }
            | ScalarDomain::U8Range { display, .. } => display,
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
            ScalarDomain::I64Range { min, max, .. } => ScalarDomainIter::I64 {
                cur: *min,
                max: *max,
                done: false,
            },
            ScalarDomain::U32Range { min, max, .. } => ScalarDomainIter::U32 {
                cur: *min,
                max: *max,
                done: false,
            },
            ScalarDomain::U8Range { min, max, .. } => ScalarDomainIter::U8 {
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
    I64 {
        cur: i64,
        max: i64,
        done: bool,
    },
    U32 {
        cur: u32,
        max: u32,
        done: bool,
    },
    U8 {
        cur: u8,
        max: u8,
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
            ScalarDomainIter::I64 { cur, max, done } => {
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
                    Some(SirValue::I64(out))
                }
            }
            ScalarDomainIter::U32 { cur, max, done } => {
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
                    Some(SirValue::U32(out))
                }
            }
            ScalarDomainIter::U8 { cur, max, done } => {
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
                    Some(SirValue::U8(out))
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
    AdapterOkViolated {
        condition: String,
        raw_return: Box<SirValue>,
        inout_after: BTreeMap<String, SirValue>,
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
            SirEvalError::AdapterOkViolated {
                condition,
                raw_return,
                ..
            } => {
                write!(
                    f,
                    "via adapter condition violated ({condition}); raw_return={raw_return}"
                )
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

/// Result of statefully evaluating a `SirFunction`, capturing both its raw return value
/// and the post-call values of every `ParamMode::InOut` parameter.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StatefulEvalResult {
    pub return_value: SirValue,
    /// Final values of `ParamMode::InOut` parameters keyed by param name (deterministic order for JSON).
    pub inout_after: BTreeMap<String, SirValue>,
    /// Final values of `ParamMode::InOut` parameters keyed by `LocalId` (for internal `via` evaluation).
    #[serde(skip)]
    pub inout_after_by_id: BTreeMap<LocalId, SirValue>,
    pub steps_used: u64,
}

/// Result of evaluating a candidate through its optional `implements ... via` observation bridge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ViaEvalOutcome {
    pub adapter_ok: bool,
    pub failed_condition: Option<String>,
    pub projected: Option<SirValue>,
    pub raw_return: SirValue,
    pub inout_after: BTreeMap<String, SirValue>,
}

#[derive(Debug, Clone)]
enum Control {
    Val(SirValue),
    Void,
    Return(SirValue),
}

/// Evaluate a `SirFunction` on closed arguments, returning its raw return value and the final
/// values of all `ParamMode::InOut` parameters.
pub fn evaluate_function_stateful(
    module: &SirModule,
    fn_id: FnId,
    args: &[SirValue],
    max_steps: u64,
) -> Result<StatefulEvalResult, SirEvalError> {
    let mut fuel = max_steps;
    let res = evaluate_function_stateful_with_fuel(module, fn_id, args, &mut fuel, max_steps)?;
    Ok(StatefulEvalResult {
        steps_used: max_steps - fuel,
        ..res
    })
}

fn evaluate_function_stateful_with_fuel(
    module: &SirModule,
    fn_id: FnId,
    args: &[SirValue],
    fuel: &mut u64,
    limit: u64,
) -> Result<StatefulEvalResult, SirEvalError> {
    let func = module
        .function(fn_id)
        .ok_or_else(|| SirEvalError::InternalError {
            message: format!("unknown FnId({})", fn_id.0),
            span: Span::new(vouch_front::span::FileId(0), 0, 0),
        })?;
    if args.len() != func.params.len() {
        return Err(SirEvalError::InternalError {
            message: format!(
                "function '{}' expects {} arguments, got {}",
                func.name,
                func.params.len(),
                args.len()
            ),
            span: func.span,
        });
    }
    let start_fuel = *fuel;
    let mut env = BTreeMap::new();
    for (p, v) in func.params.iter().zip(args) {
        env.insert(p.id, v.clone());
    }
    let res = eval_expr_imp(module, &func.body, &mut env, fuel, limit, None)?;
    let return_value = match res {
        Control::Val(v) | Control::Return(v) => v,
        Control::Void => {
            return Err(SirEvalError::InternalError {
                message: format!("function '{}' completed without value", func.name),
                span: func.span,
            });
        }
    };
    let mut inout_after = BTreeMap::new();
    let mut inout_after_by_id = BTreeMap::new();
    for p in &func.params {
        if p.mode == ParamMode::InOut {
            let final_val = env
                .get(&p.id)
                .cloned()
                .ok_or_else(|| SirEvalError::InternalError {
                    message: format!(
                        "missing final value for inout parameter '{}' of '{}'",
                        p.name, func.name
                    ),
                    span: p.span,
                })?;
            inout_after.insert(p.name.clone(), final_val.clone());
            inout_after_by_id.insert(p.id, final_val);
        }
    }
    Ok(StatefulEvalResult {
        return_value,
        inout_after,
        inout_after_by_id,
        steps_used: start_fuel - *fuel,
    })
}

/// Evaluate a `Checked<T, P>` predicate function on `candidate` with a fresh `fuel_per_eval`
/// step budget, returning `true` iff evaluation succeeds with `SirValue::Bool(true)`.
pub(crate) fn eval_checked_predicate(
    module: &SirModule,
    pred_id: FnId,
    pred_name: &str,
    candidate: &SirValue,
    fuel_per_eval: u64,
) -> bool {
    let Some(func) = module
        .function(pred_id)
        .or_else(|| module.find_function(pred_name))
    else {
        return false;
    };
    matches!(
        evaluate_function(
            module,
            func.id,
            std::slice::from_ref(candidate),
            fuel_per_eval
        ),
        Ok((SirValue::Bool(true), _))
    )
}

/// Evaluate a `SirFunction` on closed arguments using the independent imperative SIR interpreter.
pub fn evaluate_function(
    module: &SirModule,
    fn_id: FnId,
    args: &[SirValue],
    fuel_limit: u64,
) -> Result<(SirValue, u64), SirEvalError> {
    let res = evaluate_function_stateful(module, fn_id, args, fuel_limit)?;
    Ok((res.return_value, res.steps_used))
}

/// Evaluate a candidate function on arguments in **contract parameter order**, applying its
/// `implements ... via` observation bridge and `AdapterOk` checks (auto frame preservation +
/// explicit `via` guard) if present.
pub fn evaluate_candidate_via(
    module: &SirModule,
    target_fn: &SirFunction,
    contract_args: &[SirValue],
    max_steps: u64,
) -> Result<ViaEvalOutcome, SirEvalError> {
    let mut fuel = max_steps;
    evaluate_candidate_via_with_fuel(module, target_fn, contract_args, &mut fuel, max_steps)
}

fn evaluate_candidate_via_with_fuel(
    module: &SirModule,
    target_fn: &SirFunction,
    contract_args: &[SirValue],
    fuel: &mut u64,
    limit: u64,
) -> Result<ViaEvalOutcome, SirEvalError> {
    let Some(via) = &target_fn.via else {
        let res =
            evaluate_function_stateful_with_fuel(module, target_fn.id, contract_args, fuel, limit)?;
        return Ok(ViaEvalOutcome {
            adapter_ok: true,
            failed_condition: None,
            projected: Some(res.return_value.clone()),
            raw_return: res.return_value,
            inout_after: res.inout_after,
        });
    };

    evaluate_via_clause_with_fuel(module, target_fn, via, contract_args, fuel, limit)
}

fn evaluate_via_clause_with_fuel(
    module: &SirModule,
    target_fn: &SirFunction,
    via: &SirViaClause,
    contract_args: &[SirValue],
    fuel: &mut u64,
    limit: u64,
) -> Result<ViaEvalOutcome, SirEvalError> {
    if contract_args.len() != via.contract_param_map.len()
        || target_fn.params.len() != via.contract_param_map.len()
    {
        return Err(SirEvalError::InternalError {
            message: format!(
                "via clause arity mismatch for '{}': got {} contract arg(s), expected {}",
                target_fn.name,
                contract_args.len(),
                via.contract_param_map.len()
            ),
            span: via.span,
        });
    }

    // Reorder contract-order arguments into candidate parameter order via `contract_param_map`.
    let mut cand_slots: Vec<Option<SirValue>> = vec![None; target_fn.params.len()];
    for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
        let slot = cand_slots
            .get_mut(p_idx)
            .ok_or_else(|| SirEvalError::InternalError {
                message: format!(
                    "via contract_param_map index {p_idx} out of bounds for '{}'",
                    target_fn.name
                ),
                span: via.span,
            })?;
        *slot = Some(contract_args[c_idx].clone());
    }
    let cand_args: Vec<SirValue> = cand_slots
        .into_iter()
        .enumerate()
        .map(|(i, opt)| {
            opt.ok_or_else(|| SirEvalError::InternalError {
                message: format!(
                    "candidate parameter index {i} missing in via mapping for '{}'",
                    target_fn.name
                ),
                span: via.span,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    let stateful =
        evaluate_function_stateful_with_fuel(module, target_fn.id, &cand_args, fuel, limit)?;
    let raw_return = stateful.return_value;
    let inout_after = stateful.inout_after;

    // Build `via` evaluation environment: return binder, post-call params, and `old(param)` entry snapshots.
    let mut via_locals = BTreeMap::new();
    via_locals.insert(via.ret_binder_id, raw_return.clone());

    let mut entry_by_id: BTreeMap<LocalId, SirValue> = BTreeMap::new();
    let mut param_name_by_id: BTreeMap<LocalId, &str> = BTreeMap::new();
    for (i, p) in target_fn.params.iter().enumerate() {
        param_name_by_id.insert(p.id, p.name.as_str());
        entry_by_id.insert(p.id, cand_args[i].clone());
        match p.mode {
            ParamMode::In => {
                via_locals.insert(p.id, cand_args[i].clone());
            }
            ParamMode::InOut => {
                let post_val = stateful
                    .inout_after_by_id
                    .get(&p.id)
                    .cloned()
                    .ok_or_else(|| SirEvalError::InternalError {
                        message: format!(
                            "missing post-call value for inout param '{}' in via clause",
                            p.name
                        ),
                        span: via.span,
                    })?;
                via_locals.insert(p.id, post_val);
            }
        }
    }

    let mut old_id_by_param_id: BTreeMap<LocalId, LocalId> = BTreeMap::new();
    for &(p_id, old_id) in &via.old_param_locals {
        let entry_val =
            entry_by_id
                .get(&p_id)
                .cloned()
                .ok_or_else(|| SirEvalError::InternalError {
                    message: format!("unknown inout LocalId({}) in via.old_param_locals", p_id.0),
                    span: via.span,
                })?;
        via_locals.insert(old_id, entry_val);
        old_id_by_param_id.insert(p_id, old_id);
    }

    // Match `raw_return` against the mutually exclusive `via` arms.
    for arm in &via.arms {
        let mut pat_bound = BTreeMap::new();
        if !match_sir_pattern(&arm.pattern, &raw_return, &mut pat_bound) {
            continue;
        }

        let mut arm_locals = via_locals.clone();
        arm_locals.extend(pat_bound);

        // 1. FIRST enforce compiler-generated automatic frame preservation for all omitted `inout` params.
        for s_id in &arm.auto_preserve_inouts {
            let post_val = via_locals
                .get(s_id)
                .ok_or_else(|| SirEvalError::InternalError {
                    message: format!(
                        "missing post-call value for auto-preserved LocalId({})",
                        s_id.0
                    ),
                    span: arm.span,
                })?;
            let old_id =
                old_id_by_param_id
                    .get(s_id)
                    .ok_or_else(|| SirEvalError::InternalError {
                        message: format!("missing old(...) local for LocalId({})", s_id.0),
                        span: arm.span,
                    })?;
            let old_val = via_locals
                .get(old_id)
                .ok_or_else(|| SirEvalError::InternalError {
                    message: format!("missing entry value for old LocalId({})", old_id.0),
                    span: arm.span,
                })?;
            if post_val != old_val {
                let pname = param_name_by_id.get(s_id).copied().unwrap_or("state");
                return Ok(ViaEvalOutcome {
                    adapter_ok: false,
                    failed_condition: Some(format!("auto frame preserve: {pname} == old({pname})")),
                    projected: None,
                    raw_return,
                    inout_after,
                });
            }
        }

        // 2. SECOND check optional explicit user `via` guard.
        if let Some(guard) = &arm.guard {
            match eval_expr_imp(module, guard, &mut arm_locals, fuel, limit, None)? {
                Control::Val(SirValue::Bool(true)) => {}
                Control::Val(SirValue::Bool(false)) => {
                    return Ok(ViaEvalOutcome {
                        adapter_ok: false,
                        failed_condition: Some("via guard violated".to_string()),
                        projected: None,
                        raw_return,
                        inout_after,
                    });
                }
                _ => {
                    return Err(SirEvalError::InternalError {
                        message: "via arm guard did not evaluate to a boolean".to_string(),
                        span: guard.span,
                    });
                }
            }
        }

        // 3. ONLY when both auto-preserve and guard pass, project the observable contract value.
        let obs_val = match eval_expr_imp(module, &arm.body, &mut arm_locals, fuel, limit, None)? {
            Control::Val(v) | Control::Return(v) => v,
            Control::Void => {
                return Err(SirEvalError::InternalError {
                    message: "via arm body completed without value".to_string(),
                    span: arm.body.span,
                });
            }
        };

        return Ok(ViaEvalOutcome {
            adapter_ok: true,
            failed_condition: None,
            projected: Some(obs_val),
            raw_return,
            inout_after,
        });
    }

    Err(SirEvalError::InternalError {
        message: format!(
            "non-exhaustive via clause at runtime for '{}' on return value {raw_return}",
            target_fn.name
        ),
        span: via.span,
    })
}

pub(crate) enum ContractOverride<'a> {
    Function {
        contract_id: ContractId,
        fn_id: FnId,
        calls: &'a mut u64,
    },
    CallEvents {
        contract_id: ContractId,
        outputs: &'a BTreeMap<CallEventId, SirValue>,
    },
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
    let ov = contract_override.map(|(contract_id, fn_id, calls)| ContractOverride::Function {
        contract_id,
        fn_id,
        calls,
    });
    let res = eval_expr_imp(module, expr, &mut env, &mut fuel, fuel_limit, ov)?;
    match res {
        Control::Val(v) | Control::Return(v) => Ok(v),
        Control::Void => Err(SirEvalError::InternalError {
            message: "expression produced no value".to_string(),
            span: expr.span,
        }),
    }
}

pub(crate) fn evaluate_expr_with_call_events(
    module: &SirModule,
    expr: &SirExpr,
    locals: &BTreeMap<LocalId, SirValue>,
    fuel_limit: u64,
    contract_id: ContractId,
    call_event_outputs: &BTreeMap<CallEventId, SirValue>,
) -> Result<SirValue, SirEvalError> {
    let mut env = locals.clone();
    let mut fuel = fuel_limit;
    let res = eval_expr_imp(
        module,
        expr,
        &mut env,
        &mut fuel,
        fuel_limit,
        Some(ContractOverride::CallEvents {
            contract_id,
            outputs: call_event_outputs,
        }),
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
        (TypedPattern::I64Lit(a, _), SirValue::I64(b)) => a == b,
        (TypedPattern::U64Lit(a, _), SirValue::U64(b)) => a == b,
        (TypedPattern::U32Lit(a, _), SirValue::U32(b)) => a == b,
        (TypedPattern::U8Lit(a, _), SirValue::U8(b)) => a == b,
        (TypedPattern::BytesLit(a, _), SirValue::Bytes(b)) => a == b,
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
        SirValue::Bytes(bs) => bs.iter().copied().map(SirValue::U8).collect(),
        _ => unreachable!("typechecked collection"),
    }
}

fn eval_expr_imp(
    module: &SirModule,
    expr: &SirExpr,
    env: &mut BTreeMap<LocalId, SirValue>,
    fuel: &mut u64,
    limit: u64,
    mut contract_override: Option<ContractOverride<'_>>,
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
        TypedExprKind::I64Lit(i) => Ok(Control::Val(SirValue::I64(*i))),
        TypedExprKind::U64Lit(u) => Ok(Control::Val(SirValue::U64(*u))),
        TypedExprKind::U32Lit(u) => Ok(Control::Val(SirValue::U32(*u))),
        TypedExprKind::U8Lit(u) => Ok(Control::Val(SirValue::U8(*u))),
        TypedExprKind::BytesLit(bs) => Ok(Control::Val(SirValue::Bytes(bs.clone()))),
        TypedExprKind::BoolLit(b) => Ok(Control::Val(SirValue::Bool(*b))),
        TypedExprKind::IntCast {
            expr: inner,
            to_ty,
            checked,
            ..
        } => {
            let ctrl = eval_expr_imp(module, inner, env, fuel, limit, contract_override)?;
            let v = match ctrl {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };
            Ok(Control::Val(eval_sir_int_cast(&v, to_ty, *checked)))
        }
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
                (UnaryOp::Neg, SirValue::I64(n)) => {
                    let Some(res) = n.checked_neg() else {
                        return Err(SirEvalError::DomainError {
                            op: "i64_neg",
                            message: "i64 negation overflow (i64::MIN)".to_string(),
                            span: expr.span,
                        });
                    };
                    Ok(Control::Val(SirValue::I64(res)))
                }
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
                (op, l, r) => eval_sir_fixed_binop(*op, &l, &r, expr.span, rhs.span)?,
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
                            Control::Val(SirValue::Bool(false)) => {
                                propagate_outer_mutations(env, &outer_snapshot, &arm_env, &bound);
                                continue;
                            }
                            ret @ Control::Return(_) => {
                                propagate_outer_mutations(env, &outer_snapshot, &arm_env, &bound);
                                return Ok(ret);
                            }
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
                    propagate_outer_mutations(env, &outer_snapshot, &arm_env, &bound);
                    return Ok(res);
                }
            }
            Err(SirEvalError::InternalError {
                message: "non-exhaustive match at runtime".to_string(),
                span: expr.span,
            })
        }
        TypedExprKind::Call {
            event_id,
            target,
            callee_name,
            args,
        } => {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                match eval_expr_imp(
                    module,
                    &a.expr,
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

            match target {
                CallTarget::Function(fid) => {
                    let callee = module.function(*fid).unwrap();
                    let mut callee_env = BTreeMap::new();
                    for (p, v) in callee.params.iter().zip(arg_vals) {
                        callee_env.insert(p.id, v);
                    }
                    let res =
                        eval_expr_imp(module, &callee.body, &mut callee_env, fuel, limit, None)?;
                    // Propagate mutated `ParamMode::InOut` values back into caller locals immediately.
                    for (param, arg) in callee.params.iter().zip(args) {
                        if param.mode == ParamMode::InOut {
                            let TypedExprKind::Local { id: caller_id, .. } = arg.expr.kind else {
                                return Err(SirEvalError::InternalError {
                                    message: format!(
                                        "inout argument for parameter '{}' of '{}' must be a local variable",
                                        param.name, callee.name
                                    ),
                                    span: arg.span,
                                });
                            };
                            let updated = callee_env.get(&param.id).cloned().ok_or_else(|| {
                                SirEvalError::InternalError {
                                    message: format!(
                                        "missing final value for inout parameter '{}' of '{}'",
                                        param.name, callee.name
                                    ),
                                    span: param.span,
                                }
                            })?;
                            env.insert(caller_id, updated);
                        }
                    }
                    match res {
                        Control::Val(v) | Control::Return(v) => Ok(Control::Val(v)),
                        Control::Void => unreachable!(),
                    }
                }
                CallTarget::Contract(cid) => {
                    let ov_fid = match contract_override {
                        Some(ContractOverride::CallEvents {
                            contract_id,
                            outputs,
                        }) if contract_id == *cid => {
                            if let Some(val) = outputs.get(event_id) {
                                return Ok(Control::Val(val.clone()));
                            }
                            return Err(SirEvalError::AbstractContractExecuted {
                                contract: callee_name.clone(),
                                span: expr.span,
                            });
                        }
                        Some(ContractOverride::Function {
                            contract_id,
                            fn_id: ov_fid,
                            calls: counter,
                        }) if contract_id == *cid => {
                            *counter += 1;
                            ov_fid
                        }
                        _ => {
                            return Err(SirEvalError::AbstractContractExecuted {
                                contract: callee_name.clone(),
                                span: expr.span,
                            });
                        }
                    };

                    let callee = module.function(ov_fid).unwrap();
                    if let Some(via) = &callee.via {
                        let via_out = evaluate_via_clause_with_fuel(
                            module, callee, via, &arg_vals, fuel, limit,
                        )?;
                        if !via_out.adapter_ok {
                            return Err(SirEvalError::AdapterOkViolated {
                                condition: via_out.failed_condition.unwrap_or_else(|| {
                                    "via adapter condition violated".to_string()
                                }),
                                raw_return: Box::new(via_out.raw_return),
                                inout_after: via_out.inout_after,
                                span: via.span,
                            });
                        }
                        let projected =
                            via_out
                                .projected
                                .ok_or_else(|| SirEvalError::InternalError {
                                    message: format!(
                                        "via evaluation succeeded without projected value for '{}'",
                                        callee.name
                                    ),
                                    span: via.span,
                                })?;
                        Ok(Control::Val(projected))
                    } else {
                        let mut callee_env = BTreeMap::new();
                        for (p, v) in callee.params.iter().zip(arg_vals) {
                            callee_env.insert(p.id, v);
                        }
                        let res = eval_expr_imp(
                            module,
                            &callee.body,
                            &mut callee_env,
                            fuel,
                            limit,
                            None,
                        )?;
                        match res {
                            Control::Val(v) | Control::Return(v) => Ok(Control::Val(v)),
                            Control::Void => unreachable!(),
                        }
                    }
                }
            }
        }
        TypedExprKind::ContainerOp(cop) => {
            eval_container_op_imp(module, cop, env, fuel, limit, contract_override)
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
        TypedExprKind::CheckedCheck {
            pred_id,
            pred_name,
            expr: inner,
            ..
        } => {
            let v = match eval_expr_imp(module, inner, env, fuel, limit, contract_override)? {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };
            let pred_ok =
                eval_checked_pred_imp(module, *pred_id, pred_name, &v, fuel, limit, expr.span)?;
            if pred_ok {
                Ok(Control::Val(SirValue::Option(Some(Box::new(
                    SirValue::Checked {
                        pred_id: *pred_id,
                        pred_name: pred_name.clone(),
                        value: Box::new(v),
                    },
                )))))
            } else {
                Ok(Control::Val(SirValue::Option(None)))
            }
        }
        TypedExprKind::CheckedFromProved {
            pred_id,
            pred_name,
            expr: inner,
            ..
        } => {
            let v = match eval_expr_imp(module, inner, env, fuel, limit, contract_override)? {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!(),
            };
            let pred_ok =
                eval_checked_pred_imp(module, *pred_id, pred_name, &v, fuel, limit, expr.span)?;
            if !pred_ok {
                return Err(SirEvalError::DomainError {
                    op: "checked_from_proved",
                    message: format!("Checked::from_proved predicate '{pred_name}' violated"),
                    span: expr.span,
                });
            }
            Ok(Control::Val(SirValue::Checked {
                pred_id: *pred_id,
                pred_name: pred_name.clone(),
                value: Box::new(v),
            }))
        }
        TypedExprKind::CheckedValue { expr: inner, .. } => {
            match eval_expr_imp(module, inner, env, fuel, limit, contract_override)? {
                Control::Val(SirValue::Checked { value, .. }) => Ok(Control::Val(*value)),
                ret @ Control::Return(_) => Ok(ret),
                _ => Err(SirEvalError::InternalError {
                    message: "Checked::value() receiver did not evaluate to Checked".to_string(),
                    span: expr.span,
                }),
            }
        }
    }
}

fn eval_sir_int_cast(val: &SirValue, to_ty: &ValType, checked: bool) -> SirValue {
    let converted = match (val, to_ty) {
        (SirValue::U8(x), ValType::U32) => Some(SirValue::U32(u32::from(*x))),
        (SirValue::U8(x), ValType::U64) => Some(SirValue::U64(u64::from(*x))),
        (SirValue::U8(x), ValType::I64) => Some(SirValue::I64(i64::from(*x))),
        (SirValue::U8(x), ValType::Int) => Some(SirValue::Int(BigInt::from(*x))),
        (SirValue::U32(x), ValType::U64) => Some(SirValue::U64(u64::from(*x))),
        (SirValue::U32(x), ValType::I64) => Some(SirValue::I64(i64::from(*x))),
        (SirValue::U32(x), ValType::Int) => Some(SirValue::Int(BigInt::from(*x))),
        (SirValue::U64(x), ValType::Int) => Some(SirValue::Int(BigInt::from(*x))),
        (SirValue::I64(x), ValType::Int) => Some(SirValue::Int(BigInt::from(*x))),
        (SirValue::Int(x), ValType::I64) => x.to_i64().map(SirValue::I64),
        (SirValue::Int(x), ValType::U64) => x.to_u64().map(SirValue::U64),
        (SirValue::Int(x), ValType::U32) => x.to_u32().map(SirValue::U32),
        (SirValue::Int(x), ValType::U8) => x.to_u8().map(SirValue::U8),
        (SirValue::I64(x), ValType::U64) => u64::try_from(*x).ok().map(SirValue::U64),
        (SirValue::I64(x), ValType::U32) => u32::try_from(*x).ok().map(SirValue::U32),
        (SirValue::I64(x), ValType::U8) => u8::try_from(*x).ok().map(SirValue::U8),
        (SirValue::U64(x), ValType::I64) => i64::try_from(*x).ok().map(SirValue::I64),
        (SirValue::U64(x), ValType::U32) => u32::try_from(*x).ok().map(SirValue::U32),
        (SirValue::U64(x), ValType::U8) => u8::try_from(*x).ok().map(SirValue::U8),
        (SirValue::U32(x), ValType::U8) => u8::try_from(*x).ok().map(SirValue::U8),
        _ => None,
    };
    if checked {
        SirValue::Option(converted.map(Box::new))
    } else {
        converted.expect("typechecked lossless widening cast")
    }
}

macro_rules! eval_sir_fixed_arm {
    ($op:expr, $a:expr, $b:expr, $wrap:path, $ty_name:expr, $sub_noun:expr, $add:expr, $sub:expr, $mul:expr, $div:expr, $rem:expr, $expr_span:expr, $rhs_span:expr) => {
        match $op {
            BinOp::Add => $a
                .checked_add($b)
                .map($wrap)
                .ok_or(SirEvalError::DomainError {
                    op: $add,
                    message: format!("{} addition overflow", $ty_name),
                    span: $expr_span,
                }),
            BinOp::Sub => $a
                .checked_sub($b)
                .map($wrap)
                .ok_or(SirEvalError::DomainError {
                    op: $sub,
                    message: format!("{} {}", $ty_name, $sub_noun),
                    span: $expr_span,
                }),
            BinOp::Mul => $a
                .checked_mul($b)
                .map($wrap)
                .ok_or(SirEvalError::DomainError {
                    op: $mul,
                    message: format!("{} multiplication overflow", $ty_name),
                    span: $expr_span,
                }),
            BinOp::Div => $a
                .checked_div($b)
                .map($wrap)
                .ok_or_else(|| SirEvalError::DomainError {
                    op: $div,
                    message: if $b == 0 {
                        format!("{} division by zero", $ty_name)
                    } else {
                        format!("{} division overflow", $ty_name)
                    },
                    span: $rhs_span,
                }),
            BinOp::Mod => $a
                .checked_rem($b)
                .map($wrap)
                .ok_or_else(|| SirEvalError::DomainError {
                    op: $rem,
                    message: if $b == 0 {
                        format!("{} remainder by zero", $ty_name)
                    } else {
                        format!("{} remainder overflow", $ty_name)
                    },
                    span: $rhs_span,
                }),
            BinOp::Lt => Ok(SirValue::Bool($a < $b)),
            BinOp::Le => Ok(SirValue::Bool($a <= $b)),
            BinOp::Gt => Ok(SirValue::Bool($a > $b)),
            BinOp::Ge => Ok(SirValue::Bool($a >= $b)),
            _ => unreachable!(),
        }
    };
}

fn eval_sir_fixed_binop(
    op: BinOp,
    lhs: &SirValue,
    rhs: &SirValue,
    expr_span: Span,
    rhs_span: Span,
) -> Result<SirValue, SirEvalError> {
    match (lhs, rhs) {
        (SirValue::U64(a), SirValue::U64(b)) => eval_sir_fixed_arm!(
            op,
            *a,
            *b,
            SirValue::U64,
            "u64",
            "subtraction underflow",
            "u64_add",
            "u64_sub",
            "u64_mul",
            "u64_div",
            "u64_rem",
            expr_span,
            rhs_span
        ),
        (SirValue::U32(a), SirValue::U32(b)) => eval_sir_fixed_arm!(
            op,
            *a,
            *b,
            SirValue::U32,
            "u32",
            "subtraction underflow",
            "u32_add",
            "u32_sub",
            "u32_mul",
            "u32_div",
            "u32_rem",
            expr_span,
            rhs_span
        ),
        (SirValue::U8(a), SirValue::U8(b)) => eval_sir_fixed_arm!(
            op,
            *a,
            *b,
            SirValue::U8,
            "u8",
            "subtraction underflow",
            "u8_add",
            "u8_sub",
            "u8_mul",
            "u8_div",
            "u8_rem",
            expr_span,
            rhs_span
        ),
        (SirValue::I64(a), SirValue::I64(b)) => eval_sir_fixed_arm!(
            op,
            *a,
            *b,
            SirValue::I64,
            "i64",
            "subtraction overflow",
            "i64_add",
            "i64_sub",
            "i64_mul",
            "i64_div",
            "i64_rem",
            expr_span,
            rhs_span
        ),
        _ => unreachable!(),
    }
}

fn eval_checked_pred_imp(
    module: &SirModule,
    pred_id: FnId,
    pred_name: &str,
    candidate: &SirValue,
    fuel: &mut u64,
    limit: u64,
    span: Span,
) -> Result<bool, SirEvalError> {
    let pred_fn = module
        .function(pred_id)
        .or_else(|| module.find_function(pred_name))
        .ok_or_else(|| SirEvalError::InternalError {
            message: format!("unknown Checked predicate '{pred_name}' ({})", pred_id.0),
            span,
        })?;
    if pred_fn.params.len() != 1 {
        return Err(SirEvalError::InternalError {
            message: format!(
                "Checked predicate '{}' expects 1 parameter, got {}",
                pred_fn.name,
                pred_fn.params.len()
            ),
            span,
        });
    }
    let mut pred_env = BTreeMap::new();
    pred_env.insert(pred_fn.params[0].id, candidate.clone());
    match eval_expr_imp(module, &pred_fn.body, &mut pred_env, fuel, limit, None)? {
        Control::Val(SirValue::Bool(b)) | Control::Return(SirValue::Bool(b)) => Ok(b),
        _ => Err(SirEvalError::InternalError {
            message: format!(
                "Checked predicate '{}' did not evaluate to Bool",
                pred_fn.name
            ),
            span,
        }),
    }
}

fn eval_stmts_imp(
    module: &SirModule,
    stmts: &[TypedStmt],
    env: &mut BTreeMap<LocalId, SirValue>,
    block_declared: &mut Vec<LocalId>,
    fuel: &mut u64,
    limit: u64,
    mut contract_override: Option<ContractOverride<'_>>,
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

fn propagate_outer_mutations(
    env: &mut BTreeMap<LocalId, SirValue>,
    outer_snapshot: &BTreeMap<LocalId, SirValue>,
    inner_env: &BTreeMap<LocalId, SirValue>,
    excluded: &BTreeMap<LocalId, SirValue>,
) {
    for k in outer_snapshot.keys() {
        if !excluded.contains_key(k)
            && let Some(updated) = inner_env.get(k)
        {
            env.insert(*k, updated.clone());
        }
    }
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
    mut contract_override: Option<ContractOverride<'_>>,
) -> Result<Control, SirEvalError> {
    macro_rules! eval_val {
        ($e:expr, $env:expr, $ov:expr) => {
            match eval_expr_imp(module, $e, $env, fuel, limit, $ov)? {
                Control::Val(v) => v,
                ret @ Control::Return(_) => return Ok(ret),
                Control::Void => unreachable!("container operand cannot be void"),
            }
        };
    }

    match cop {
        TypedContainerOp::ListLen(list) => {
            let SirValue::List(items) = eval_val!(list, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::Int(BigInt::from(items.len()))))
        }
        TypedContainerOp::ListIsEmpty(list) => {
            let SirValue::List(items) = eval_val!(list, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::Bool(items.is_empty())))
        }
        TypedContainerOp::ListGet { list, index } => {
            let SirValue::List(items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let SirValue::Int(idx) = eval_val!(index, env, contract_override) else {
                unreachable!()
            };
            let found = if idx.is_negative() {
                None
            } else {
                idx.to_usize().and_then(|i| items.get(i).cloned())
            };
            Ok(Control::Val(SirValue::Option(found.map(Box::new))))
        }
        TypedContainerOp::ListContains { list, elem } => {
            let SirValue::List(items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let ev = eval_val!(elem, env, contract_override);
            Ok(Control::Val(SirValue::Bool(items.contains(&ev))))
        }
        TypedContainerOp::ListPush { list, elem } => {
            let SirValue::List(mut items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let ev = eval_val!(elem, env, contract_override);
            items.push(ev);
            Ok(Control::Val(SirValue::List(items)))
        }
        TypedContainerOp::ListSumInt(list) => {
            let SirValue::List(items) = eval_val!(list, env, contract_override) else {
                unreachable!()
            };
            let mut sum = BigInt::zero();
            for it in items {
                let SirValue::Int(n) = it else { unreachable!() };
                sum += n;
            }
            Ok(Control::Val(SirValue::Int(sum)))
        }
        TypedContainerOp::ListMap { list, param, body } => {
            let SirValue::List(items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(param.id, it);
                out.push(eval_val!(body, &mut cenv, contract_override.as_deref_mut()));
            }
            Ok(Control::Val(SirValue::List(out)))
        }
        TypedContainerOp::ListFilter { list, param, body } => {
            let SirValue::List(items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let mut out = Vec::new();
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(param.id, it.clone());
                if eval_val!(body, &mut cenv, contract_override.as_deref_mut())
                    == SirValue::Bool(true)
                {
                    out.push(it);
                }
            }
            Ok(Control::Val(SirValue::List(out)))
        }
        TypedContainerOp::ListFold {
            list,
            init,
            acc_param,
            elem_param,
            body,
        } => {
            let SirValue::List(items) = eval_val!(list, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let mut acc = eval_val!(init, env, contract_override.as_deref_mut());
            for it in items {
                let mut cenv = env.clone();
                cenv.insert(acc_param.id, acc);
                cenv.insert(elem_param.id, it);
                acc = eval_val!(body, &mut cenv, contract_override.as_deref_mut());
            }
            Ok(Control::Val(acc))
        }
        TypedContainerOp::MapLen(map) => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::Int(BigInt::from(entries.len()))))
        }
        TypedContainerOp::MapContains { map, key } => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let kv = eval_val!(key, env, contract_override);
            Ok(Control::Val(SirValue::Bool(entries.contains_key(&kv))))
        }
        TypedContainerOp::MapGet { map, key } => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let kv = eval_val!(key, env, contract_override);
            Ok(Control::Val(SirValue::Option(
                entries.get(&kv).cloned().map(Box::new),
            )))
        }
        TypedContainerOp::MapInsert { map, key, val } => {
            let SirValue::Map(mut entries) = eval_val!(map, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let kv = eval_val!(key, env, contract_override.as_deref_mut());
            let vv = eval_val!(val, env, contract_override);
            entries.insert(kv, vv);
            Ok(Control::Val(SirValue::Map(entries)))
        }
        TypedContainerOp::MapRemove { map, key } => {
            let SirValue::Map(mut entries) = eval_val!(map, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let kv = eval_val!(key, env, contract_override);
            entries.remove(&kv);
            Ok(Control::Val(SirValue::Map(entries)))
        }
        TypedContainerOp::MapKeys(map) => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::List(
                entries.keys().cloned().collect(),
            )))
        }
        TypedContainerOp::MapValues(map) => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::List(
                entries.values().cloned().collect(),
            )))
        }
        TypedContainerOp::MapMapValues {
            map,
            key_param,
            val_param,
            body,
        } => {
            let SirValue::Map(entries) = eval_val!(map, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let mut out = BTreeMap::new();
            for (k, v) in entries {
                let mut cenv = env.clone();
                cenv.insert(key_param.id, k.clone());
                cenv.insert(val_param.id, v);
                let nv = eval_val!(body, &mut cenv, contract_override.as_deref_mut());
                out.insert(k, nv);
            }
            Ok(Control::Val(SirValue::Map(out)))
        }
        TypedContainerOp::BytesLen(bytes) => {
            let SirValue::Bytes(bs) = eval_val!(bytes, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::Int(BigInt::from(bs.len()))))
        }
        TypedContainerOp::BytesIsEmpty(bytes) => {
            let SirValue::Bytes(bs) = eval_val!(bytes, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::Bool(bs.is_empty())))
        }
        TypedContainerOp::BytesGet { bytes, index } => {
            let SirValue::Bytes(bs) = eval_val!(bytes, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let SirValue::Int(idx) = eval_val!(index, env, contract_override) else {
                unreachable!()
            };
            let found = if idx.is_negative() {
                None
            } else {
                idx.to_usize()
                    .and_then(|i| bs.get(i).copied().map(SirValue::U8))
            };
            Ok(Control::Val(SirValue::Option(found.map(Box::new))))
        }
        TypedContainerOp::BytesSlice { bytes, start, end } => {
            let SirValue::Bytes(bs) = eval_val!(bytes, env, contract_override.as_deref_mut())
            else {
                unreachable!()
            };
            let SirValue::Int(sv) = eval_val!(start, env, contract_override.as_deref_mut()) else {
                unreachable!()
            };
            let SirValue::Int(ev) = eval_val!(end, env, contract_override) else {
                unreachable!()
            };
            let sliced = if sv.is_negative() || ev < sv {
                None
            } else {
                match (sv.to_usize(), ev.to_usize()) {
                    (Some(s), Some(e)) if s <= e && e <= bs.len() => {
                        Some(SirValue::Bytes(bs[s..e].to_vec()))
                    }
                    _ => None,
                }
            };
            Ok(Control::Val(SirValue::Option(sliced.map(Box::new))))
        }
        TypedContainerOp::BytesToList(bytes) => {
            let SirValue::Bytes(bs) = eval_val!(bytes, env, contract_override) else {
                unreachable!()
            };
            Ok(Control::Val(SirValue::List(
                bs.into_iter().map(SirValue::U8).collect(),
            )))
        }
        TypedContainerOp::BytesFromList(list) => {
            let SirValue::List(items) = eval_val!(list, env, contract_override) else {
                unreachable!()
            };
            let mut bs = Vec::with_capacity(items.len());
            for item in items {
                let SirValue::U8(b) = item else {
                    unreachable!()
                };
                bs.push(b);
            }
            Ok(Control::Val(SirValue::Bytes(bs)))
        }
    }
}

trait OptionMutTupleExt<'a> {
    fn as_deref_mut(&mut self) -> Option<ContractOverride<'_>>;
}

impl<'a> OptionMutTupleExt<'a> for Option<ContractOverride<'a>> {
    fn as_deref_mut(&mut self) -> Option<ContractOverride<'_>> {
        self.as_mut().map(|ov| match ov {
            ContractOverride::Function {
                contract_id,
                fn_id,
                calls,
            } => ContractOverride::Function {
                contract_id: *contract_id,
                fn_id: *fn_id,
                calls,
            },
            ContractOverride::CallEvents {
                contract_id,
                outputs,
            } => ContractOverride::CallEvents {
                contract_id: *contract_id,
                outputs,
            },
        })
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

    let mut pre_decisions: Vec<PreDecision<'_>> = Vec::new();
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
            match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    match evaluate_expr_with_locals(
                        module,
                        exp_expr,
                        &empty_locals,
                        budget.fuel_per_eval,
                        None,
                    ) {
                        Ok(exp_v) => pre_decisions.push(PreDecision::Exact(dinps, exp_v)),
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
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => pre_decisions.push(PreDecision::Where {
                    inputs: dinps,
                    binder_id: *binder_id,
                    predicate,
                }),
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

pub(crate) enum PreDecision<'a> {
    Exact(Vec<SirValue>, SirValue),
    Where {
        inputs: Vec<SirValue>,
        binder_id: LocalId,
        predicate: &'a SirExpr,
    },
}

pub(crate) fn eval_pointwise_relation(
    module: &SirModule,
    contract: &SirContract,
    base_locals: &BTreeMap<LocalId, SirValue>,
    x: &[SirValue],
    y: &SirValue,
    pre_decisions: &[PreDecision<'_>],
    fuel: u64,
) -> Result<bool, SirEvalError> {
    for pre in pre_decisions {
        match pre {
            PreDecision::Exact(dx, dexp) => {
                if dx == x && y != dexp {
                    return Ok(false);
                }
            }
            PreDecision::Where {
                inputs: dx,
                binder_id,
                predicate,
            } => {
                if dx == x {
                    let mut pred_locals = BTreeMap::new();
                    pred_locals.insert(*binder_id, y.clone());
                    match evaluate_expr_with_locals(module, predicate, &pred_locals, fuel, None)? {
                        SirValue::Bool(true) => {}
                        SirValue::Bool(false) => return Ok(false),
                        _ => unreachable!(),
                    }
                }
            }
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

pub(crate) fn eval_pointwise_law(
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
    #[serde(skip_serializing_if = "Option::is_none")]
    pub raw_return: Option<SirValue>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inout_after: Option<BTreeMap<String, SirValue>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub adapter_ok: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub projected_output: Option<SirValue>,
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
    pub corpus_replayed: u64,
    pub cross_laws_checked: Vec<String>,
    pub failure: Option<FailureDetail>,
    pub error: Option<SirEvalError>,
}

fn domain_param_names(dom: &InputDomainSpec) -> Vec<&str> {
    match dom {
        InputDomainSpec::Product { param_domains } => {
            param_domains.iter().map(|(n, _)| n.as_str()).collect()
        }
        InputDomainSpec::ExplicitPoints { param_names, .. } => {
            param_names.iter().map(String::as_str).collect()
        }
    }
}

/// Convert an `input_domain` point into contract parameter order for a `via` candidate.
///
/// By convention (matching `vouch-cli`), `input_domain` points for a candidate function are
/// supplied in candidate parameter order (`target_fn.params`). If `dom`'s parameter names do not
/// match `target_fn.params` but match `contract.params`, the point is already in contract order.
/// Otherwise, `via.contract_param_map` permutes the candidate-order point into contract order.
fn map_domain_point_to_contract_order(
    pt: &[SirValue],
    dom: &InputDomainSpec,
    target_fn: &SirFunction,
    bound_contract: Option<&SirContract>,
) -> Vec<SirValue> {
    let Some(via) = &target_fn.via else {
        return pt.to_vec();
    };
    let dom_names = domain_param_names(dom);
    let cand_names: Vec<&str> = target_fn.params.iter().map(|p| p.name.as_str()).collect();
    if dom_names != cand_names
        && let Some(c) = bound_contract
    {
        let contract_names: Vec<&str> = c.params.iter().map(|p| p.name.as_str()).collect();
        if dom_names == contract_names {
            return pt.to_vec();
        }
    }
    via.contract_param_map
        .iter()
        .map(|&cand_idx| pt[cand_idx].clone())
        .collect()
}

// A domain error makes the predicate false. Running out of fuel or failing
// to evaluate is inconclusive, including during corpus replay and shrinking.
fn eval_decision_predicate(
    module: &SirModule,
    predicate: &SirExpr,
    binder_id: LocalId,
    actual: &SirValue,
    fuel: u64,
) -> Result<bool, SirEvalError> {
    let locals = BTreeMap::from([(binder_id, actual.clone())]);
    match evaluate_expr_with_locals(module, predicate, &locals, fuel, None) {
        Ok(SirValue::Bool(passed)) => Ok(passed),
        Err(SirEvalError::DomainError { .. }) => Ok(false),
        Err(e) => Err(e),
        Ok(_) => Err(SirEvalError::InternalError {
            message: "expect_where did not evaluate to bool".into(),
            span: predicate.span,
        }),
    }
}

/// Check a candidate function (pure or stateful with `implements ... via`) against its bound
/// contract (`requires`/`ensures`), pointwise & cross-input laws, and decision cases.
///
/// Note on parameter order for `via` candidates: `decisions` and `cross_input_laws` are always in
/// contract parameter order, whereas `input_domain` points are expected in candidate parameter
/// order (`target_fn.params`, as built by `vouch-cli`) and mapped into contract parameter order
/// via `via.contract_param_map` (points whose domain parameter names already match `contract.params`
/// are also accepted directly).
pub fn check_candidate(
    module: &SirModule,
    target_fn: &SirFunction,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    external_decisions: &[DecisionCase],
    budget: SearchBudget,
) -> CheckReport {
    check_candidate_with_corpus(
        module,
        target_fn,
        input_domain,
        sampling_profile,
        external_decisions,
        &[],
        budget,
    )
}

/// Check a candidate function, replaying matching regression `corpus` entries FIRST before
/// decisions, finite `input_domain` enumeration, and cross-input law sampling.
pub fn check_candidate_with_corpus(
    module: &SirModule,
    target_fn: &SirFunction,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    external_decisions: &[DecisionCase],
    corpus: &[CorpusCase],
    budget: SearchBudget,
) -> CheckReport {
    let bound_contract: Option<&SirContract> = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
        FnRole::Standalone => None,
    };
    let is_via = target_fn.via.is_some();
    let via_span = target_fn
        .via
        .as_ref()
        .map(|v| v.span)
        .unwrap_or(target_fn.span);

    let mut inputs_tried = 0u64;
    let mut valid_calls = 0u64;
    let mut candidate_invocations = 0u64;
    let mut decisions_checked = 0u64;
    let mut corpus_replayed = 0u64;
    let mut cross_laws_checked = Vec::new();

    let all_decs: Vec<&DecisionCase> = if let Some(contract) = bound_contract {
        let mut decs: Vec<&DecisionCase> = contract
            .decisions
            .iter()
            .filter_map(|&did| module.decision(did))
            .collect();
        for ext in external_decisions {
            if ext.target_contract == contract.id {
                decs.push(ext);
            }
        }
        decs
    } else {
        vec![]
    };

    // 0. Replay matching regression corpus cases FIRST.
    for case in corpus {
        if !shrink::corpus_case_matches_target(case, target_fn, bound_contract) {
            continue;
        }
        corpus_replayed += 1;
        match shrink::replay_corpus_case(
            module,
            target_fn,
            bound_contract,
            &all_decs,
            case,
            budget.fuel_per_eval,
            &mut valid_calls,
            &mut candidate_invocations,
        ) {
            Ok(Some(fail)) => {
                return CheckReport {
                    command: "check",
                    target: target_fn.name.clone(),
                    contract: bound_contract.map(|c| c.name.clone()),
                    contract_digest: bound_contract.map(|c| c.semantic_digest.clone()),
                    finding: CheckFinding::Falsified,
                    input_domain: input_domain.map(|d| d.display_summary()),
                    inputs_tried,
                    valid_calls,
                    candidate_invocations,
                    decisions_checked,
                    corpus_replayed,
                    cross_laws_checked,
                    failure: Some(fail),
                    error: None,
                };
            }
            Ok(None) => {}
            Err(SirEvalError::BudgetExhausted { .. }) => {
                return CheckReport {
                    command: "check",
                    target: target_fn.name.clone(),
                    contract: bound_contract.map(|c| c.name.clone()),
                    contract_digest: bound_contract.map(|c| c.semantic_digest.clone()),
                    finding: CheckFinding::BudgetExhausted,
                    input_domain: input_domain.map(|d| d.display_summary()),
                    inputs_tried,
                    valid_calls,
                    candidate_invocations,
                    decisions_checked,
                    corpus_replayed,
                    cross_laws_checked,
                    failure: None,
                    error: None,
                };
            }
            Err(e) => {
                return CheckReport {
                    command: "check",
                    target: target_fn.name.clone(),
                    contract: bound_contract.map(|c| c.name.clone()),
                    contract_digest: bound_contract.map(|c| c.semantic_digest.clone()),
                    finding: CheckFinding::EvalError,
                    input_domain: input_domain.map(|d| d.display_summary()),
                    inputs_tried,
                    valid_calls,
                    candidate_invocations,
                    decisions_checked,
                    corpus_replayed,
                    cross_laws_checked,
                    failure: None,
                    error: Some(e),
                };
            }
        }
    }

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
        corpus_replayed,
        cross_laws_checked,
        failure,
        error,
    };

    let make_adapter_failure = |input: BTreeMap<String, SirValue>,
                                expected_output: Option<SirValue>,
                                condition: String,
                                raw_return: SirValue,
                                inout_after: BTreeMap<String, SirValue>,
                                span: Span| FailureDetail {
        kind: "AdapterOkViolated",
        condition,
        input,
        actual_output: None,
        expected_output,
        raw_return: Some(raw_return),
        inout_after: Some(inout_after),
        adapter_ok: Some(false),
        projected_output: None,
        span,
    };

    // 1. Replay active DecisionCases (already in contract parameter order).
    if let Some(contract) = bound_contract {
        let empty = BTreeMap::new();
        for dec in all_decs {
            let incomplete = |e: SirEvalError, invocations, checked| {
                let (finding, error) = match e {
                    SirEvalError::BudgetExhausted { .. } => (CheckFinding::BudgetExhausted, None),
                    e => (CheckFinding::EvalError, Some(e)),
                };
                finish(
                    finding,
                    inputs_tried,
                    valid_calls,
                    invocations,
                    checked,
                    cross_laws_checked.clone(),
                    None,
                    error,
                )
            };
            let mut x_vals = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                match evaluate_expr_with_locals(module, ie, &empty, budget.fuel_per_eval, None) {
                    Ok(v) => x_vals.push(v),
                    Err(e) => return incomplete(e, candidate_invocations, decisions_checked),
                }
            }
            let exp_val_opt = match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    match evaluate_expr_with_locals(
                        module,
                        exp_expr,
                        &empty,
                        budget.fuel_per_eval,
                        None,
                    ) {
                        Ok(v) => Some(v),
                        Err(e) => return incomplete(e, candidate_invocations, decisions_checked),
                    }
                }
                DecisionExpect::Where { .. } => None,
            };

            candidate_invocations += 1;
            let via_out =
                match evaluate_candidate_via(module, target_fn, &x_vals, budget.fuel_per_eval) {
                    Ok(out) => out,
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
                                expected_output: exp_val_opt,
                                raw_return: None,
                                inout_after: None,
                                adapter_ok: None,
                                projected_output: None,
                                span,
                            }),
                            None,
                        );
                    }
                    Err(e) => return incomplete(e, candidate_invocations, decisions_checked),
                };

            decisions_checked += 1;
            if !via_out.adapter_ok {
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
                    Some(make_adapter_failure(
                        input_map,
                        exp_val_opt,
                        via_out
                            .failed_condition
                            .unwrap_or_else(|| "via adapter condition violated".to_string()),
                        via_out.raw_return,
                        via_out.inout_after,
                        via_span,
                    )),
                    None,
                );
            }

            let actual = via_out
                .projected
                .expect("adapter_ok == true guarantees projected output");
            let dec_passed = match &dec.expect {
                DecisionExpect::Exact(_) => {
                    actual == *exp_val_opt.as_ref().expect("Exact decision has exp_val")
                }
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => {
                    match eval_decision_predicate(
                        module,
                        predicate,
                        *binder_id,
                        &actual,
                        budget.fuel_per_eval,
                    ) {
                        Ok(passed) => passed,
                        Err(e) => return incomplete(e, candidate_invocations, decisions_checked),
                    }
                }
            };
            if !dec_passed {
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
                        actual_output: Some(actual.clone()),
                        expected_output: exp_val_opt,
                        raw_return: is_via.then_some(via_out.raw_return),
                        inout_after: is_via.then_some(via_out.inout_after),
                        adapter_ok: is_via.then_some(true),
                        projected_output: is_via.then_some(actual),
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
        let (raw_points, truncated) = dom.enumerate_bounded(budget.max_inputs);
        let contract_points: Vec<Vec<SirValue>> = raw_points
            .iter()
            .map(|pt| map_domain_point_to_contract_order(pt, dom, target_fn, bound_contract))
            .collect();

        for x in &contract_points {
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
            let via_out = match evaluate_candidate_via(module, target_fn, x, budget.fuel_per_eval) {
                Ok(out) => out,
                Err(SirEvalError::DomainError { message, span, .. }) => {
                    let input_map = if let Some(c) = bound_contract {
                        c.params
                            .iter()
                            .zip(x)
                            .map(|(p, v)| (p.name.clone(), v.clone()))
                            .collect()
                    } else {
                        target_fn
                            .params
                            .iter()
                            .zip(x)
                            .map(|(p, v)| (p.name.clone(), v.clone()))
                            .collect()
                    };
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
                            raw_return: None,
                            inout_after: None,
                            adapter_ok: None,
                            projected_output: None,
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

            if !via_out.adapter_ok {
                let input_map = if let Some(c) = bound_contract {
                    c.params
                        .iter()
                        .zip(x)
                        .map(|(p, v)| (p.name.clone(), v.clone()))
                        .collect()
                } else {
                    target_fn
                        .params
                        .iter()
                        .zip(x)
                        .map(|(p, v)| (p.name.clone(), v.clone()))
                        .collect()
                };
                return finish(
                    CheckFinding::Falsified,
                    inputs_tried,
                    valid_calls,
                    candidate_invocations,
                    decisions_checked,
                    cross_laws_checked,
                    Some(make_adapter_failure(
                        input_map,
                        None,
                        via_out
                            .failed_condition
                            .unwrap_or_else(|| "via adapter condition violated".to_string()),
                        via_out.raw_return,
                        via_out.inout_after,
                        via_span,
                    )),
                    None,
                );
            }

            let actual = via_out
                .projected
                .expect("adapter_ok == true guarantees projected output");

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
                                    actual_output: Some(actual.clone()),
                                    expected_output: None,
                                    raw_return: is_via.then_some(via_out.raw_return),
                                    inout_after: is_via.then_some(via_out.inout_after),
                                    adapter_ok: is_via.then_some(true),
                                    projected_output: is_via.then_some(actual),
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
                                    actual_output: Some(actual.clone()),
                                    expected_output: None,
                                    raw_return: is_via.then_some(via_out.raw_return),
                                    inout_after: is_via.then_some(via_out.inout_after),
                                    adapter_ok: is_via.then_some(true),
                                    projected_output: is_via.then_some(actual),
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
        domain_points = Some((contract_points, truncated));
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
                            Err(SirEvalError::AdapterOkViolated {
                                condition,
                                raw_return,
                                inout_after,
                                span,
                            }) => {
                                candidate_invocations += c;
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
                                    Some(make_adapter_failure(
                                        input_map,
                                        None,
                                        condition,
                                        *raw_return,
                                        inout_after,
                                        span,
                                    )),
                                    None,
                                );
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
                        Err(SirEvalError::AdapterOkViolated {
                            condition,
                            raw_return,
                            inout_after,
                            span,
                        }) => {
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
                                Some(make_adapter_failure(
                                    input_map,
                                    None,
                                    condition,
                                    *raw_return,
                                    inout_after,
                                    span,
                                )),
                                None,
                            );
                        }
                        Err(SirEvalError::BudgetExhausted { .. }) => {
                            candidate_invocations += calls;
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
                                raw_return: None,
                                inout_after: None,
                                adapter_ok: None,
                                projected_output: None,
                                span: law.span,
                            }),
                            None,
                        );
                    }
                    Ok(_) => unreachable!(),
                    Err(SirEvalError::AdapterOkViolated {
                        condition,
                        raw_return,
                        inout_after,
                        span,
                    }) => {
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
                            Some(make_adapter_failure(
                                input_map,
                                None,
                                condition,
                                *raw_return,
                                inout_after,
                                span,
                            )),
                            None,
                        );
                    }
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        candidate_invocations += calls;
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

/// Observable output of one candidate side during semantic diffing.
/// Serializes identically to `SirValue` for valid projected outputs, and exposes full
/// `AdapterOkViolated` details (condition, raw return, dirty `inout` state) when an
/// adapter obligation fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiffOutput {
    Value(SirValue),
    AdapterOkViolated {
        condition: String,
        raw_return: SirValue,
        inout_after: BTreeMap<String, SirValue>,
    },
}

impl fmt::Display for DiffOutput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiffOutput::Value(v) => write!(f, "{v}"),
            DiffOutput::AdapterOkViolated {
                condition,
                raw_return,
                inout_after,
            } => {
                let state_str = inout_after
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(
                    f,
                    "AdapterOkViolated({condition}; raw_return={raw_return}, inout_after={{{state_str}}})"
                )
            }
        }
    }
}

impl Serialize for DiffOutput {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            DiffOutput::Value(v) => v.serialize(serializer),
            DiffOutput::AdapterOkViolated {
                condition,
                raw_return,
                inout_after,
            } => {
                let mut m = serializer.serialize_map(Some(3))?;
                m.serialize_entry("adapter_ok_violated", condition)?;
                m.serialize_entry("raw_return", raw_return)?;
                m.serialize_entry("inout_after", inout_after)?;
                m.end()
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DecisionFlip {
    pub decision: String,
    pub expected: SirValue,
    pub old_output: DiffOutput,
    pub new_output: DiffOutput,
}

#[derive(Debug, Clone, Serialize)]
pub struct DiffWitness {
    pub input: BTreeMap<String, SirValue>,
    pub old_output: DiffOutput,
    pub new_output: DiffOutput,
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

fn sir_values_structurally_equal(a: &SirValue, b: &SirValue) -> bool {
    match (a, b) {
        (SirValue::Bool(x), SirValue::Bool(y)) => x == y,
        (SirValue::Int(x), SirValue::Int(y)) => x == y,
        (SirValue::I64(x), SirValue::I64(y)) => x == y,
        (SirValue::U64(x), SirValue::U64(y)) => x == y,
        (SirValue::U32(x), SirValue::U32(y)) => x == y,
        (SirValue::U8(x), SirValue::U8(y)) => x == y,
        (SirValue::Bytes(x), SirValue::Bytes(y)) => x == y,
        (SirValue::Tuple(xs), SirValue::Tuple(ys)) | (SirValue::List(xs), SirValue::List(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys)
                    .all(|(x, y)| sir_values_structurally_equal(x, y))
        }
        (SirValue::Option(Some(x)), SirValue::Option(Some(y))) => {
            sir_values_structurally_equal(x, y)
        }
        (SirValue::Option(None), SirValue::Option(None)) => true,
        (SirValue::Map(xm), SirValue::Map(ym)) => {
            xm.len() == ym.len()
                && xm.iter().all(|(xk, xv)| {
                    if let Some(yv) = ym.get(xk) {
                        sir_values_structurally_equal(xv, yv)
                    } else {
                        ym.iter().any(|(yk, yv)| {
                            sir_values_structurally_equal(xk, yk)
                                && sir_values_structurally_equal(xv, yv)
                        })
                    }
                })
        }
        (
            SirValue::Struct {
                name: nx,
                fields: fx,
                ..
            },
            SirValue::Struct {
                name: ny,
                fields: fy,
                ..
            },
        ) => {
            nx == ny
                && fx.len() == fy.len()
                && fx.iter().zip(fy).all(|((fnx, fvx), (fny, fvy))| {
                    fnx == fny && sir_values_structurally_equal(fvx, fvy)
                })
        }
        (
            SirValue::Enum {
                enum_name: enx,
                variant_name: vnx,
                payload: px,
                ..
            },
            SirValue::Enum {
                enum_name: eny,
                variant_name: vny,
                payload: py,
                ..
            },
        ) => {
            enx == eny
                && vnx == vny
                && match (px, py) {
                    (Some(x), Some(y)) => sir_values_structurally_equal(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (
            SirValue::Checked {
                pred_name: px,
                value: vx,
                ..
            },
            SirValue::Checked {
                pred_name: py,
                value: vy,
                ..
            },
        ) => px == py && sir_values_structurally_equal(vx, vy),
        _ => false,
    }
}

pub(crate) fn remap_sir_value_for_module(val: &SirValue, target_mod: &SirModule) -> SirValue {
    match val {
        SirValue::Bool(_)
        | SirValue::Int(_)
        | SirValue::I64(_)
        | SirValue::U64(_)
        | SirValue::U32(_)
        | SirValue::U8(_)
        | SirValue::Bytes(_) => val.clone(),
        SirValue::Tuple(vs) => SirValue::Tuple(
            vs.iter()
                .map(|v| remap_sir_value_for_module(v, target_mod))
                .collect(),
        ),
        SirValue::Option(opt) => SirValue::Option(
            opt.as_ref()
                .map(|v| Box::new(remap_sir_value_for_module(v, target_mod))),
        ),
        SirValue::List(vs) => SirValue::List(
            vs.iter()
                .map(|v| remap_sir_value_for_module(v, target_mod))
                .collect(),
        ),
        SirValue::Map(entries) => SirValue::Map(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        remap_sir_value_for_module(k, target_mod),
                        remap_sir_value_for_module(v, target_mod),
                    )
                })
                .collect(),
        ),
        SirValue::Struct { id, name, fields } => {
            let new_id = target_mod.find_struct(name).map_or(*id, |s| s.id);
            SirValue::Struct {
                id: new_id,
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(fname, fv)| (fname.clone(), remap_sir_value_for_module(fv, target_mod)))
                    .collect(),
            }
        }
        SirValue::Enum {
            id,
            enum_name,
            variant_idx,
            variant_name,
            payload,
        } => {
            let (new_id, new_vidx) = if let Some(ed) = target_mod.find_enum(enum_name) {
                let vidx = ed
                    .variants
                    .iter()
                    .position(|(vn, _)| vn == variant_name)
                    .unwrap_or(*variant_idx);
                (ed.id, vidx)
            } else {
                (*id, *variant_idx)
            };
            SirValue::Enum {
                id: new_id,
                enum_name: enum_name.clone(),
                variant_idx: new_vidx,
                variant_name: variant_name.clone(),
                payload: payload
                    .as_ref()
                    .map(|p| Box::new(remap_sir_value_for_module(p, target_mod))),
            }
        }
        SirValue::Checked {
            pred_id,
            pred_name,
            value,
        } => {
            let new_pred_id = target_mod
                .find_function(pred_name)
                .map_or(*pred_id, |f| f.id);
            SirValue::Checked {
                pred_id: new_pred_id,
                pred_name: pred_name.clone(),
                value: Box::new(remap_sir_value_for_module(value, target_mod)),
            }
        }
    }
}

fn via_outcome_to_diff_output(out: ViaEvalOutcome) -> DiffOutput {
    if out.adapter_ok {
        DiffOutput::Value(
            out.projected
                .expect("adapter_ok == true guarantees projected output"),
        )
    } else {
        DiffOutput::AdapterOkViolated {
            condition: out
                .failed_condition
                .unwrap_or_else(|| "via adapter condition violated".to_string()),
            raw_return: out.raw_return,
            inout_after: out.inout_after,
        }
    }
}

/// Compare two `ViaEvalOutcome`s. Returns `None` iff both passed `AdapterOk` and produced
/// structurally equal projected values; if either side violated `AdapterOk`, always reports a
/// concrete difference so dirty state is never masked.
fn compare_via_outcomes(
    old_out: ViaEvalOutcome,
    new_out: ViaEvalOutcome,
) -> Option<(DiffOutput, DiffOutput)> {
    if old_out.adapter_ok && new_out.adapter_ok {
        let old_y = old_out
            .projected
            .expect("adapter_ok == true guarantees projected output");
        let new_y = new_out
            .projected
            .expect("adapter_ok == true guarantees projected output");
        if sir_values_structurally_equal(&old_y, &new_y) {
            None
        } else {
            Some((DiffOutput::Value(old_y), DiffOutput::Value(new_y)))
        }
    } else {
        Some((
            via_outcome_to_diff_output(old_out),
            via_outcome_to_diff_output(new_out),
        ))
    }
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

    let old_arity = old_c.map_or(old_fn.params.len(), |c| c.params.len());
    let new_arity = new_c.map_or(new_fn.params.len(), |c| c.params.len());

    let make_input_map = |contract_x: &[SirValue]| -> BTreeMap<String, SirValue> {
        if let Some(c) = old_c {
            c.params
                .iter()
                .zip(contract_x)
                .map(|(p, v)| (p.name.clone(), v.clone()))
                .collect()
        } else {
            old_fn
                .params
                .iter()
                .zip(contract_x)
                .map(|(p, v)| (p.name.clone(), v.clone()))
                .collect()
        }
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
        if x.len() != old_arity || x.len() != new_arity {
            continue;
        }
        let exp_y = match &dec.expect {
            DecisionExpect::Exact(exp_expr) => {
                let Ok(v) = evaluate_expr_with_locals(
                    old_mod,
                    exp_expr,
                    &empty,
                    budget.fuel_per_eval,
                    None,
                ) else {
                    continue;
                };
                v
            }
            DecisionExpect::Where { .. } => SirValue::Bool(true),
        };
        let Ok(old_out) = evaluate_candidate_via(old_mod, old_fn, &x, budget.fuel_per_eval) else {
            continue;
        };
        let new_x: Vec<SirValue> = x
            .iter()
            .map(|v| remap_sir_value_for_module(v, new_mod))
            .collect();
        let Ok(new_out) = evaluate_candidate_via(new_mod, new_fn, &new_x, budget.fuel_per_eval)
        else {
            continue;
        };
        inputs_compared += 1;
        if let Some((old_d, new_d)) = compare_via_outcomes(old_out, new_out) {
            flipped_decisions.push(dec.name.clone());
            decision_details.push(DecisionFlip {
                decision: dec.name.clone(),
                expected: exp_y,
                old_output: old_d.clone(),
                new_output: new_d.clone(),
            });
            if first_diff.is_none() {
                first_diff = Some(DiffWitness {
                    input: make_input_map(&x),
                    old_output: old_d,
                    new_output: new_d,
                });
            }
        }
    }

    if let Some(dom) = input_domain {
        let (points, truncated) = dom.enumerate_bounded(budget.max_inputs);
        for raw_x in &points {
            let contract_x = map_domain_point_to_contract_order(raw_x, dom, old_fn, old_c);
            let old_out =
                match evaluate_candidate_via(old_mod, old_fn, &contract_x, budget.fuel_per_eval) {
                    Ok(o) => o,
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return DiffReport {
                            command: "diff",
                            old_target: old_fn.name.clone(),
                            new_target: new_fn.name.clone(),
                            same_contract_digest,
                            finding: DiffFinding::BudgetExhausted,
                            inputs_compared,
                            first_diff,
                            flipped_decisions,
                            decision_details,
                        };
                    }
                    Err(_) => {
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
                    }
                };
            let new_x: Vec<SirValue> = contract_x
                .iter()
                .map(|v| remap_sir_value_for_module(v, new_mod))
                .collect();
            let new_out =
                match evaluate_candidate_via(new_mod, new_fn, &new_x, budget.fuel_per_eval) {
                    Ok(o) => o,
                    Err(SirEvalError::BudgetExhausted { .. }) => {
                        return DiffReport {
                            command: "diff",
                            old_target: old_fn.name.clone(),
                            new_target: new_fn.name.clone(),
                            same_contract_digest,
                            finding: DiffFinding::BudgetExhausted,
                            inputs_compared,
                            first_diff,
                            flipped_decisions,
                            decision_details,
                        };
                    }
                    Err(_) => {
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
                    }
                };
            inputs_compared += 1;
            if let Some((old_d, new_d)) = compare_via_outcomes(old_out, new_out)
                && first_diff.is_none()
            {
                first_diff = Some(DiffWitness {
                    input: make_input_map(&contract_x),
                    old_output: old_d,
                    new_output: new_d,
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

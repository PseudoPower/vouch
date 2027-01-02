use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use serde::{Deserialize, Serialize};

use vouch_front::ast::ValType;
use vouch_front::sema::{ContractId, FnRole, LawId};
use vouch_sir::{
    DecisionCase, DecisionExpect, SirContract, SirFunction, SirLaw, SirModule, SirParam,
};

use crate::{
    CheckFinding, CheckReport, FailureDetail, InputDomainSpec, SamplingProfile, SearchBudget,
    SirEvalError, SirValue, check_candidate_with_corpus, eval_checked_predicate,
    eval_pointwise_law, evaluate_candidate_via, evaluate_expr_with_locals,
    remap_sir_value_for_module,
};

/// Canonical description of the deterministic lexicographic shrinking order.
pub const DEFAULT_SHRINK_ORDER: &str = "lex(params); list(empty,half,drop,elem); map(drop_key,val->0); int/u64(0,half,step->0); bool(false); option(None,inner); struct/tuple/enum(fields)";

/// Maximum scalar magnitude `|v|` for which single-parameter exhaustive minimality
/// verification is attempted after greedy shrinking converges.
const EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT: u64 = 32;

/// Deterministic budget for counterexample shrinking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ShrinkBudget {
    pub max_steps: u64,
    pub fuel_per_eval: u64,
}

impl Default for ShrinkBudget {
    fn default() -> Self {
        Self {
            max_steps: 500,
            fuel_per_eval: 20_000,
        }
    }
}

/// Honest minimality classification reported by counterexample shrinking.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MinimalityStatus {
    /// Greedy shrinking converged to a point where no single-step shrink candidate reproduces the failure.
    LocalMinimum,
    /// Exhaustively verified that no strictly smaller input in the shrink order reproduces the failure.
    ExhaustiveMinimalInOrder,
    /// Candidate testing budget (`ShrinkBudget::max_steps`) was exhausted before convergence.
    ShrinkBudgetExhausted,
}

/// Report emitted by `shrink_counterexample`.
#[derive(Debug, Clone, Serialize)]
pub struct ShrinkReport {
    pub original_input: BTreeMap<String, SirValue>,
    pub shrunk_input: BTreeMap<String, SirValue>,
    pub shrink_steps: u64,
    pub candidates_tested: u64,
    pub shrink_order: String,
    pub minimality: MinimalityStatus,
    pub final_failure: FailureDetail,
}

/// Lossless, explicitly-tagged JSON representation of `SirValue` used in `.vcases.json` corpus files.
///
/// Storing `BigInt` and `u64` as decimal strings preserves exact values across JSON parsers,
/// while storing struct/enum names lets `load_corpus` resolve exact `StructId`/`EnumId` against
/// the target `SirModule`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", content = "value")]
pub enum TypedCorpusValue {
    Bool(bool),
    Int(String),
    I64(String),
    U64(String),
    U32(u32),
    U8(u8),
    Bytes(Vec<u8>),
    Tuple(Vec<TypedCorpusValue>),
    Option(Option<Box<TypedCorpusValue>>),
    List(Vec<TypedCorpusValue>),
    Map(Vec<(TypedCorpusValue, TypedCorpusValue)>),
    Struct {
        name: String,
        fields: Vec<(String, TypedCorpusValue)>,
    },
    Enum {
        enum_name: String,
        variant_name: String,
        payload: Option<Box<TypedCorpusValue>>,
    },
    Checked {
        pred_name: String,
        value: Box<TypedCorpusValue>,
    },
}

impl TypedCorpusValue {
    pub fn from_sir_value(val: &SirValue) -> Self {
        match val {
            SirValue::Bool(b) => TypedCorpusValue::Bool(*b),
            SirValue::Int(n) => TypedCorpusValue::Int(n.to_string()),
            SirValue::I64(i) => TypedCorpusValue::I64(i.to_string()),
            SirValue::U64(u) => TypedCorpusValue::U64(u.to_string()),
            SirValue::U32(u) => TypedCorpusValue::U32(*u),
            SirValue::U8(u) => TypedCorpusValue::U8(*u),
            SirValue::Bytes(bs) => TypedCorpusValue::Bytes(bs.clone()),
            SirValue::Tuple(vs) => {
                TypedCorpusValue::Tuple(vs.iter().map(Self::from_sir_value).collect())
            }
            SirValue::Option(opt) => {
                TypedCorpusValue::Option(opt.as_ref().map(|v| Box::new(Self::from_sir_value(v))))
            }
            SirValue::List(vs) => {
                TypedCorpusValue::List(vs.iter().map(Self::from_sir_value).collect())
            }
            SirValue::Map(entries) => TypedCorpusValue::Map(
                entries
                    .iter()
                    .map(|(k, v)| (Self::from_sir_value(k), Self::from_sir_value(v)))
                    .collect(),
            ),
            SirValue::Struct { name, fields, .. } => TypedCorpusValue::Struct {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(fnm, fv)| (fnm.clone(), Self::from_sir_value(fv)))
                    .collect(),
            },
            SirValue::Enum {
                enum_name,
                variant_name,
                payload,
                ..
            } => TypedCorpusValue::Enum {
                enum_name: enum_name.clone(),
                variant_name: variant_name.clone(),
                payload: payload.as_ref().map(|p| Box::new(Self::from_sir_value(p))),
            },
            SirValue::Checked {
                pred_name, value, ..
            } => TypedCorpusValue::Checked {
                pred_name: pred_name.clone(),
                value: Box::new(Self::from_sir_value(value)),
            },
        }
    }

    pub fn to_sir_value(&self, module: &SirModule) -> Result<SirValue, String> {
        match self {
            TypedCorpusValue::Bool(b) => Ok(SirValue::Bool(*b)),
            TypedCorpusValue::Int(s) => s
                .parse::<BigInt>()
                .map(SirValue::Int)
                .map_err(|e| format!("invalid BigInt literal '{s}' in corpus: {e}")),
            TypedCorpusValue::I64(s) => s
                .parse::<i64>()
                .map(SirValue::I64)
                .map_err(|e| format!("invalid i64 literal '{s}' in corpus: {e}")),
            TypedCorpusValue::U64(s) => s
                .parse::<u64>()
                .map(SirValue::U64)
                .map_err(|e| format!("invalid u64 literal '{s}' in corpus: {e}")),
            TypedCorpusValue::U32(u) => Ok(SirValue::U32(*u)),
            TypedCorpusValue::U8(u) => Ok(SirValue::U8(*u)),
            TypedCorpusValue::Bytes(bs) => Ok(SirValue::Bytes(bs.clone())),
            TypedCorpusValue::Tuple(vs) => {
                let mut out = Vec::with_capacity(vs.len());
                for v in vs {
                    out.push(v.to_sir_value(module)?);
                }
                Ok(SirValue::Tuple(out))
            }
            TypedCorpusValue::Option(opt) => match opt {
                Some(inner) => Ok(SirValue::Option(Some(Box::new(
                    inner.to_sir_value(module)?,
                )))),
                None => Ok(SirValue::Option(None)),
            },
            TypedCorpusValue::List(vs) => {
                let mut out = Vec::with_capacity(vs.len());
                for v in vs {
                    out.push(v.to_sir_value(module)?);
                }
                Ok(SirValue::List(out))
            }
            TypedCorpusValue::Map(entries) => {
                let mut map = BTreeMap::new();
                for (k, v) in entries {
                    map.insert(k.to_sir_value(module)?, v.to_sir_value(module)?);
                }
                Ok(SirValue::Map(map))
            }
            TypedCorpusValue::Struct { name, fields } => {
                let sdecl = module
                    .find_struct(name)
                    .ok_or_else(|| format!("unknown struct '{name}' in corpus"))?;
                if fields.len() != sdecl.fields.len() {
                    return Err(format!(
                        "struct '{name}' in corpus has {} field(s), expected {}",
                        fields.len(),
                        sdecl.fields.len()
                    ));
                }
                let mut by_name: BTreeMap<&str, &TypedCorpusValue> = BTreeMap::new();
                for (fname, fval) in fields {
                    if by_name.insert(fname.as_str(), fval).is_some() {
                        return Err(format!(
                            "duplicate field '{fname}' in struct '{name}' in corpus"
                        ));
                    }
                }
                let mut ordered = Vec::with_capacity(sdecl.fields.len());
                for (expected_name, _) in &sdecl.fields {
                    let fval = by_name.get(expected_name.as_str()).ok_or_else(|| {
                        format!("missing field '{expected_name}' in struct '{name}' in corpus")
                    })?;
                    ordered.push((expected_name.clone(), fval.to_sir_value(module)?));
                }
                Ok(SirValue::Struct {
                    id: sdecl.id,
                    name: sdecl.name.clone(),
                    fields: ordered,
                })
            }
            TypedCorpusValue::Enum {
                enum_name,
                variant_name,
                payload,
            } => {
                let edecl = module
                    .find_enum(enum_name)
                    .ok_or_else(|| format!("unknown enum '{enum_name}' in corpus"))?;
                let (variant_idx, (_, expected_payload_ty)) = edecl
                    .variants
                    .iter()
                    .enumerate()
                    .find(|(_, (vn, _))| vn == variant_name)
                    .ok_or_else(|| {
                        format!("unknown variant '{variant_name}' for enum '{enum_name}' in corpus")
                    })?;
                let resolved_payload = match (expected_payload_ty, payload) {
                    (Some(_), Some(p)) => Some(Box::new(p.to_sir_value(module)?)),
                    (None, None) => None,
                    (Some(_), None) => {
                        return Err(format!(
                            "enum variant '{enum_name}::{variant_name}' in corpus is missing payload"
                        ));
                    }
                    (None, Some(_)) => {
                        return Err(format!(
                            "enum variant '{enum_name}::{variant_name}' in corpus has unexpected payload"
                        ));
                    }
                };
                Ok(SirValue::Enum {
                    id: edecl.id,
                    enum_name: edecl.name.clone(),
                    variant_idx,
                    variant_name: variant_name.clone(),
                    payload: resolved_payload,
                })
            }
            TypedCorpusValue::Checked { pred_name, value } => {
                let pred_fn = module
                    .find_function(pred_name)
                    .ok_or_else(|| format!("unknown Checked predicate '{pred_name}' in corpus"))?;
                let inner_val = value.to_sir_value(module)?;
                if !eval_checked_predicate(
                    module,
                    pred_fn.id,
                    pred_name,
                    &inner_val,
                    ShrinkBudget::default().fuel_per_eval,
                ) {
                    return Err(format!(
                        "Checked<{pred_name}> value '{inner_val}' in corpus violates predicate '{pred_name}'"
                    ));
                }
                Ok(SirValue::Checked {
                    pred_id: pred_fn.id,
                    pred_name: pred_name.clone(),
                    value: Box::new(inner_val),
                })
            }
        }
    }
}

/// Persisted counterexample entry in a `.vcases.json` regression corpus.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CorpusCase {
    pub target: String,
    pub contract: Option<String>,
    pub contract_digest: Option<String>,
    pub failure_kind: String,
    pub condition: String,
    pub shrink_order: String,
    pub minimality: MinimalityStatus,
    pub input: BTreeMap<String, SirValue>,
}

impl CorpusCase {
    /// Constructs a `CorpusCase` from a completed `ShrinkReport`.
    pub fn from_shrink_report(
        target: impl Into<String>,
        contract: Option<String>,
        contract_digest: Option<String>,
        shrink: &ShrinkReport,
    ) -> Self {
        Self {
            target: target.into(),
            contract,
            contract_digest,
            failure_kind: shrink.final_failure.kind.to_string(),
            condition: shrink.final_failure.condition.clone(),
            shrink_order: shrink.shrink_order.clone(),
            minimality: shrink.minimality,
            input: shrink.shrunk_input.clone(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct StoredCorpusCase {
    target: String,
    contract: Option<String>,
    contract_digest: Option<String>,
    failure_kind: String,
    condition: String,
    shrink_order: String,
    minimality: MinimalityStatus,
    input: BTreeMap<String, TypedCorpusValue>,
}

/// Saves regression corpus cases to a `.vcases.json` file using lossless typed JSON encoding,
/// creating parent directories if needed.
pub fn save_corpus(path: &Path, cases: &[CorpusCase]) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory '{}': {e}",
                parent.display()
            )
        })?;
    }

    let stored: Vec<StoredCorpusCase> = cases
        .iter()
        .map(|c| StoredCorpusCase {
            target: c.target.clone(),
            contract: c.contract.clone(),
            contract_digest: c.contract_digest.clone(),
            failure_kind: c.failure_kind.clone(),
            condition: c.condition.clone(),
            shrink_order: c.shrink_order.clone(),
            minimality: c.minimality,
            input: c
                .input
                .iter()
                .map(|(k, v)| (k.clone(), TypedCorpusValue::from_sir_value(v)))
                .collect(),
        })
        .collect();

    let json = serde_json::to_string_pretty(&stored)
        .map_err(|e| format!("failed to serialize corpus JSON: {e}"))?;
    fs::write(path, format!("{json}\n"))
        .map_err(|e| format!("failed to write corpus file '{}': {e}", path.display()))
}

/// Loads `.vcases.json` corpus cases and reconstructs exact `SirValue`s resolved against `module`.
pub fn load_corpus(path: &Path, module: &SirModule) -> Result<Vec<CorpusCase>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read corpus file '{}': {e}", path.display()))?;
    let stored: Vec<StoredCorpusCase> = serde_json::from_str(&raw)
        .map_err(|e| format!("failed to parse corpus JSON '{}': {e}", path.display()))?;

    let mut out = Vec::with_capacity(stored.len());
    for entry in stored {
        let mut input = BTreeMap::new();
        for (k, tv) in entry.input {
            input.insert(k, tv.to_sir_value(module)?);
        }
        out.push(CorpusCase {
            target: entry.target,
            contract: entry.contract,
            contract_digest: entry.contract_digest,
            failure_kind: entry.failure_kind,
            condition: entry.condition,
            shrink_order: entry.shrink_order,
            minimality: entry.minimality,
            input,
        });
    }
    Ok(out)
}

/// Combined falsification and counterexample shrinking report (`vouch falsify`).
#[derive(Debug, Clone, Serialize)]
pub struct FalsifyReport {
    pub command: &'static str,
    pub target: String,
    pub contract: Option<String>,
    pub contract_digest: Option<String>,
    pub finding: CheckFinding,
    pub check: CheckReport,
    pub shrink: Option<ShrinkReport>,
}

impl FalsifyReport {
    /// Exit code consistent with the Vouch 0/1/2/3/4 contract:
    /// - `3` if shrinking hit `ShrinkBudgetExhausted`
    /// - otherwise `self.finding.exit_code()`.
    pub fn exit_code(&self) -> i32 {
        if let Some(shrink) = &self.shrink
            && shrink.minimality == MinimalityStatus::ShrinkBudgetExhausted
        {
            return 3;
        }
        self.finding.exit_code()
    }
}

/// Runs `check_candidate_with_corpus` and, if `CheckFinding::Falsified`, deterministically
/// shrinks the discovered counterexample under `shrink_budget`.
pub fn falsify_candidate(
    module: &SirModule,
    target_fn: &SirFunction,
    input_domain: Option<&InputDomainSpec>,
    sampling_profile: Option<&SamplingProfile>,
    corpus: &[CorpusCase],
    budget: SearchBudget,
    shrink_budget: ShrinkBudget,
) -> FalsifyReport {
    let check = check_candidate_with_corpus(
        module,
        target_fn,
        input_domain,
        sampling_profile,
        &[],
        corpus,
        budget,
    );
    let shrink = if check.finding == CheckFinding::Falsified {
        check
            .failure
            .as_ref()
            .map(|fail| shrink_counterexample(module, target_fn, fail, shrink_budget))
    } else {
        None
    };

    FalsifyReport {
        command: "falsify",
        target: check.target.clone(),
        contract: check.contract.clone(),
        contract_digest: check.contract_digest.clone(),
        finding: check.finding.clone(),
        check,
        shrink,
    }
}

enum ShrinkMode {
    ContractOrFn {
        params: Vec<SirParam>,
        bound_contract: Option<ContractId>,
        /// True when `params` are in candidate (`target_fn.params`) order while `target_fn.via` is present.
        in_candidate_order: bool,
    },
    CrossLaw {
        law_id: LawId,
        contract_id: ContractId,
        params: Vec<SirParam>,
    },
}

fn input_map_matches_params(input: &BTreeMap<String, SirValue>, params: &[SirParam]) -> bool {
    input.len() == params.len() && params.iter().all(|p| input.contains_key(&p.name))
}

fn extract_param_values(
    input: &BTreeMap<String, SirValue>,
    params: &[SirParam],
    module: &SirModule,
) -> Option<Vec<SirValue>> {
    let mut vals = Vec::with_capacity(params.len());
    for p in params {
        let v = input.get(&p.name)?;
        vals.push(remap_sir_value_for_module(v, module));
    }
    Some(vals)
}

fn build_input_map(params: &[SirParam], vals: &[SirValue]) -> BTreeMap<String, SirValue> {
    params
        .iter()
        .zip(vals)
        .map(|(p, v)| (p.name.clone(), v.clone()))
        .collect()
}

fn failure_kinds_match(expected_kind: &str, actual_kind: &str) -> bool {
    if expected_kind == actual_kind {
        return true;
    }
    matches!(
        (expected_kind, actual_kind),
        ("PointwiseLawViolated", "LawViolated") | ("LawViolated", "PointwiseLawViolated")
    )
}

fn law_condition_matches(law: &SirLaw, expected_condition: &str) -> bool {
    expected_condition == format!("law {}", law.name)
        || expected_condition == format!("law {}: {}", law.name, law.source_text)
        || expected_condition == law.name
}

fn detect_shrink_mode(
    module: &SirModule,
    target_fn: &SirFunction,
    initial_failure: &FailureDetail,
    fuel_per_eval: u64,
) -> Option<ShrinkMode> {
    let bound_contract: Option<&SirContract> = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
        FnRole::Standalone => None,
    };

    if initial_failure.kind == "CrossLawViolated" {
        let contract = bound_contract?;
        for &lid in &contract.cross_input_laws {
            let Some(law) = module.law(lid) else {
                continue;
            };
            if law_condition_matches(law, &initial_failure.condition)
                && input_map_matches_params(&initial_failure.input, &law.params)
            {
                return Some(ShrinkMode::CrossLaw {
                    law_id: lid,
                    contract_id: contract.id,
                    params: law.params.clone(),
                });
            }
        }
        return None;
    }

    if let Some(contract) = bound_contract
        && input_map_matches_params(&initial_failure.input, &contract.params)
    {
        return Some(ShrinkMode::ContractOrFn {
            params: contract.params.clone(),
            bound_contract: Some(contract.id),
            in_candidate_order: false,
        });
    }

    if input_map_matches_params(&initial_failure.input, &target_fn.params) {
        return Some(ShrinkMode::ContractOrFn {
            params: target_fn.params.clone(),
            bound_contract: bound_contract.map(|c| c.id),
            in_candidate_order: bound_contract.is_some() && target_fn.via.is_some(),
        });
    }

    // Handle `AdapterOkViolated` (or other failures) raised while evaluating a cross-input law.
    if let Some(contract) = bound_contract {
        for &lid in &contract.cross_input_laws {
            let Some(law) = module.law(lid) else {
                continue;
            };
            if !input_map_matches_params(&initial_failure.input, &law.params) {
                continue;
            }
            if let Some(vals) = extract_param_values(&initial_failure.input, &law.params, module)
                && test_cross_law_reproduction(
                    module,
                    contract,
                    target_fn,
                    law,
                    &vals,
                    initial_failure,
                    fuel_per_eval,
                )
                .is_some()
            {
                return Some(ShrinkMode::CrossLaw {
                    law_id: lid,
                    contract_id: contract.id,
                    params: law.params.clone(),
                });
            }
        }
    }

    None
}

/// Deterministically shrinks a failing counterexample along `DEFAULT_SHRINK_ORDER` while strictly
/// preserving every precondition (`requires`) and reproducing the exact same `failure.kind` and
/// `failure.condition`.
pub fn shrink_counterexample(
    module: &SirModule,
    target_fn: &SirFunction,
    initial_failure: &FailureDetail,
    budget: ShrinkBudget,
) -> ShrinkReport {
    let original_input = initial_failure.input.clone();

    let Some(mode) = detect_shrink_mode(module, target_fn, initial_failure, budget.fuel_per_eval)
    else {
        return ShrinkReport {
            original_input: original_input.clone(),
            shrunk_input: original_input,
            shrink_steps: 0,
            candidates_tested: 0,
            shrink_order: DEFAULT_SHRINK_ORDER.to_string(),
            minimality: MinimalityStatus::LocalMinimum,
            final_failure: initial_failure.clone(),
        };
    };

    let params: Vec<SirParam> = match &mode {
        ShrinkMode::ContractOrFn { params, .. } | ShrinkMode::CrossLaw { params, .. } => {
            params.clone()
        }
    };

    let Some(mut best_vals) = extract_param_values(&initial_failure.input, &params, module) else {
        return ShrinkReport {
            original_input: original_input.clone(),
            shrunk_input: original_input,
            shrink_steps: 0,
            candidates_tested: 0,
            shrink_order: DEFAULT_SHRINK_ORDER.to_string(),
            minimality: MinimalityStatus::LocalMinimum,
            final_failure: initial_failure.clone(),
        };
    };

    let mut best_failure = initial_failure.clone();
    let mut shrink_steps = 0u64;
    let mut candidates_tested = 0u64;
    let mut budget_exhausted = false;

    // Track single-parameter scalar candidates already tested in the final (converged) round
    // to avoid redundant re-evaluations during exhaustive verification.
    let mut last_round_tested_single: BTreeSet<SirValue> = BTreeSet::new();

    'outer: loop {
        last_round_tested_single.clear();
        let mut improved = false;

        for p_idx in 0..best_vals.len() {
            let param_candidates =
                shrink_value_candidates(module, &best_vals[p_idx], budget.fuel_per_eval);
            for cand_val in param_candidates {
                if candidates_tested >= budget.max_steps {
                    budget_exhausted = true;
                    break 'outer;
                }
                candidates_tested += 1;
                if best_vals.len() == 1 {
                    last_round_tested_single.insert(cand_val.clone());
                }

                let mut trial = best_vals.clone();
                trial[p_idx] = cand_val;

                if let Some(new_fail) = test_candidate_reproduction(
                    module,
                    target_fn,
                    &mode,
                    &trial,
                    initial_failure,
                    budget.fuel_per_eval,
                ) {
                    best_vals = trial;
                    best_failure = new_fail;
                    shrink_steps += 1;
                    improved = true;
                    break;
                }
            }
            if improved {
                break;
            }
        }

        if improved {
            continue;
        }

        // Greedy neighborhood converged! If this is a single-parameter small scalar (`|v| <= 32`),
        // verify exhaustively across all strictly smaller values in the shrink order.
        if best_vals.len() == 1
            && let Some(smaller_domain) =
                strictly_smaller_scalar_domain(module, &best_vals[0], budget.fuel_per_eval)
        {
            let untested: Vec<SirValue> = smaller_domain
                .into_iter()
                .filter(|v| !last_round_tested_single.contains(v))
                .collect();

            if candidates_tested.saturating_add(untested.len() as u64) <= budget.max_steps {
                let mut found_smaller = false;
                for cand_val in untested {
                    candidates_tested += 1;
                    let trial = vec![cand_val];
                    if let Some(new_fail) = test_candidate_reproduction(
                        module,
                        target_fn,
                        &mode,
                        &trial,
                        initial_failure,
                        budget.fuel_per_eval,
                    ) {
                        best_vals = trial;
                        best_failure = new_fail;
                        shrink_steps += 1;
                        found_smaller = true;
                        break;
                    }
                }
                if found_smaller {
                    continue 'outer;
                }
                let shrunk_input = build_input_map(&params, &best_vals);
                return ShrinkReport {
                    original_input,
                    shrunk_input,
                    shrink_steps,
                    candidates_tested,
                    shrink_order: DEFAULT_SHRINK_ORDER.to_string(),
                    minimality: MinimalityStatus::ExhaustiveMinimalInOrder,
                    final_failure: best_failure,
                };
            }
        }

        break;
    }

    let minimality = if budget_exhausted {
        MinimalityStatus::ShrinkBudgetExhausted
    } else {
        MinimalityStatus::LocalMinimum
    };

    let shrunk_input = build_input_map(&params, &best_vals);
    ShrinkReport {
        original_input,
        shrunk_input,
        shrink_steps,
        candidates_tested,
        shrink_order: DEFAULT_SHRINK_ORDER.to_string(),
        minimality,
        final_failure: best_failure,
    }
}

/// Maximum number of secondary 2-hop inner candidates probed when a 1-hop shrink candidate
/// violates a `Checked<T, P>` predicate (e.g., skipping odd intermediates under `is_even`).
const MAX_CHECKED_SECOND_HOP_PROBES: usize = 32;

/// Strictly ordered, well-founded single-step shrink candidates for a `SirValue`.
pub(crate) fn shrink_value_candidates(
    module: &SirModule,
    val: &SirValue,
    fuel_per_eval: u64,
) -> Vec<SirValue> {
    match val {
        SirValue::Bool(true) => vec![SirValue::Bool(false)],
        SirValue::Bool(false) => vec![],
        SirValue::I64(i) => shrink_int_candidates(&BigInt::from(*i))
            .into_iter()
            .filter_map(|n| n.to_i64().map(SirValue::I64))
            .collect(),
        SirValue::U64(u) => shrink_u64_candidates(*u)
            .into_iter()
            .map(SirValue::U64)
            .collect(),
        SirValue::U32(u) => shrink_u64_candidates(u64::from(*u))
            .into_iter()
            .map(|x| SirValue::U32(x as u32))
            .collect(),
        SirValue::U8(u) => shrink_u64_candidates(u64::from(*u))
            .into_iter()
            .map(|x| SirValue::U8(x as u8))
            .collect(),
        SirValue::Bytes(bs) => {
            if bs.is_empty() {
                return vec![];
            }
            let mut out: Vec<SirValue> = Vec::new();
            let mut seen: BTreeSet<SirValue> = BTreeSet::new();
            let mut push_unique = |v: SirValue| {
                if seen.insert(v.clone()) {
                    out.push(v);
                }
            };
            push_unique(SirValue::Bytes(vec![]));
            let n = bs.len();
            if n >= 2 {
                let mid = n / 2;
                push_unique(SirValue::Bytes(bs[..mid].to_vec()));
                push_unique(SirValue::Bytes(bs[mid..].to_vec()));
            }
            for i in 0..n {
                let mut dropped = Vec::with_capacity(n - 1);
                dropped.extend_from_slice(&bs[..i]);
                dropped.extend_from_slice(&bs[i + 1..]);
                push_unique(SirValue::Bytes(dropped));
            }
            for i in 0..n {
                for b in shrink_u64_candidates(u64::from(bs[i])) {
                    let mut replaced = bs.clone();
                    replaced[i] = b as u8;
                    push_unique(SirValue::Bytes(replaced));
                }
            }
            out
        }
        SirValue::Int(n) => shrink_int_candidates(n)
            .into_iter()
            .map(SirValue::Int)
            .collect(),
        SirValue::Option(None) => vec![],
        SirValue::Option(Some(inner)) => {
            let mut out = vec![SirValue::Option(None)];
            for c in shrink_value_candidates(module, inner, fuel_per_eval) {
                out.push(SirValue::Option(Some(Box::new(c))));
            }
            out
        }
        SirValue::List(items) => {
            if items.is_empty() {
                return vec![];
            }
            let mut out: Vec<SirValue> = Vec::new();
            let mut seen: BTreeSet<SirValue> = BTreeSet::new();
            let mut push_unique = |v: SirValue| {
                if seen.insert(v.clone()) {
                    out.push(v);
                }
            };

            // 1. Empty list.
            push_unique(SirValue::List(vec![]));

            // 2. Binary half removals (keep first half, then keep second half).
            let n = items.len();
            if n >= 2 {
                let mid = n / 2;
                push_unique(SirValue::List(items[..mid].to_vec()));
                push_unique(SirValue::List(items[mid..].to_vec()));
            }

            // 3. Single-element removals preserving order.
            for i in 0..n {
                let mut dropped = Vec::with_capacity(n - 1);
                dropped.extend_from_slice(&items[..i]);
                dropped.extend_from_slice(&items[i + 1..]);
                push_unique(SirValue::List(dropped));
            }

            // 4. Shrink each element left-to-right.
            for i in 0..n {
                for shrunk_elem in shrink_value_candidates(module, &items[i], fuel_per_eval) {
                    let mut replaced = items.clone();
                    replaced[i] = shrunk_elem;
                    push_unique(SirValue::List(replaced));
                }
            }

            out
        }
        SirValue::Map(entries) => {
            if entries.is_empty() {
                return vec![];
            }
            let mut out: Vec<SirValue> = Vec::new();

            // 1. Drop individual keys in canonical ascending key order.
            for k in entries.keys() {
                let mut reduced = entries.clone();
                reduced.remove(k);
                out.push(SirValue::Map(reduced));
            }

            // 2. In ascending key order, shrink each value toward `0`.
            for (k, v) in entries {
                for shrunk_v in shrink_value_candidates(module, v, fuel_per_eval) {
                    let mut updated = entries.clone();
                    updated.insert(k.clone(), shrunk_v);
                    out.push(SirValue::Map(updated));
                }
            }

            out
        }
        SirValue::Tuple(vs) => {
            let mut out = Vec::new();
            for i in 0..vs.len() {
                for shrunk in shrink_value_candidates(module, &vs[i], fuel_per_eval) {
                    let mut next = vs.clone();
                    next[i] = shrunk;
                    out.push(SirValue::Tuple(next));
                }
            }
            out
        }
        SirValue::Struct { id, name, fields } => {
            let mut out = Vec::new();
            for i in 0..fields.len() {
                for shrunk in shrink_value_candidates(module, &fields[i].1, fuel_per_eval) {
                    let mut next_fields = fields.clone();
                    next_fields[i].1 = shrunk;
                    out.push(SirValue::Struct {
                        id: *id,
                        name: name.clone(),
                        fields: next_fields,
                    });
                }
            }
            out
        }
        SirValue::Enum {
            id,
            enum_name,
            variant_idx,
            variant_name,
            payload,
        } => {
            let mut out = Vec::new();
            if let Some(edecl) = module.enum_decl(*id) {
                for idx in 0..*variant_idx {
                    if let Some((vname, None)) = edecl.variants.get(idx) {
                        out.push(SirValue::Enum {
                            id: *id,
                            enum_name: enum_name.clone(),
                            variant_idx: idx,
                            variant_name: vname.clone(),
                            payload: None,
                        });
                    }
                }
            }
            if let Some(p) = payload {
                for shrunk_p in shrink_value_candidates(module, p, fuel_per_eval) {
                    out.push(SirValue::Enum {
                        id: *id,
                        enum_name: enum_name.clone(),
                        variant_idx: *variant_idx,
                        variant_name: variant_name.clone(),
                        payload: Some(Box::new(shrunk_p)),
                    });
                }
            }
            out
        }
        SirValue::Checked {
            pred_id,
            pred_name,
            value,
        } => {
            let resolved_pred_id = module
                .function(*pred_id)
                .or_else(|| module.find_function(pred_name))
                .map_or(*pred_id, |f| f.id);
            let mut out: Vec<SirValue> = Vec::new();
            let mut seen_inner: BTreeSet<SirValue> = BTreeSet::new();
            let mut rejected_first_hop: Vec<SirValue> = Vec::new();

            for cand in shrink_value_candidates(module, value, fuel_per_eval) {
                if !seen_inner.insert(cand.clone()) {
                    continue;
                }
                if eval_checked_predicate(module, resolved_pred_id, pred_name, &cand, fuel_per_eval)
                {
                    out.push(SirValue::Checked {
                        pred_id: resolved_pred_id,
                        pred_name: pred_name.clone(),
                        value: Box::new(cand),
                    });
                } else {
                    rejected_first_hop.push(cand);
                }
            }

            let mut probes = 0usize;
            'second_hop: for rejected in &rejected_first_hop {
                for cand2 in shrink_value_candidates(module, rejected, fuel_per_eval) {
                    if !seen_inner.insert(cand2.clone()) {
                        continue;
                    }
                    probes += 1;
                    if eval_checked_predicate(
                        module,
                        resolved_pred_id,
                        pred_name,
                        &cand2,
                        fuel_per_eval,
                    ) {
                        out.push(SirValue::Checked {
                            pred_id: resolved_pred_id,
                            pred_name: pred_name.clone(),
                            value: Box::new(cand2),
                        });
                    }
                    if probes >= MAX_CHECKED_SECOND_HOP_PROBES {
                        break 'second_hop;
                    }
                }
            }

            out
        }
    }
}

fn shrink_u64_candidates(u: u64) -> Vec<u64> {
    if u == 0 {
        return vec![];
    }
    let mut out = Vec::new();
    let mut push = |c: u64| {
        if c < u && !out.contains(&c) {
            out.push(c);
        }
    };
    push(0);
    push(u / 2);
    // Binary steps converging toward `u - 1` so arbitrary thresholds are reached in O(log u) steps.
    let mut delta = u / 4;
    while delta > 1 {
        push(u - delta);
        delta /= 2;
    }
    push(u - 1);
    out
}

fn shrink_int_candidates(n: &BigInt) -> Vec<BigInt> {
    if n.is_zero() {
        return vec![];
    }
    let sign = if n.is_negative() {
        BigInt::from(-1)
    } else {
        BigInt::from(1)
    };
    let abs_n = n.abs();
    let two = BigInt::from(2);
    let four = BigInt::from(4);

    let mut out: Vec<BigInt> = Vec::new();
    let mut push = |c: BigInt| {
        if c.abs() < abs_n && !out.contains(&c) {
            out.push(c);
        }
    };

    push(BigInt::zero());
    push(n / &two);
    let mut delta = n / &four;
    while !delta.is_zero() && delta.abs() > BigInt::from(1) {
        push(n - &delta);
        delta /= &two;
    }
    push(n - &sign);
    out
}

/// Returns all strictly smaller scalar values in the shrink order when `val` is a single-parameter
/// `Bool`, `U64`, `Int` (or `Checked` wrapper around one) with magnitude `<= EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT`.
fn strictly_smaller_scalar_domain(
    module: &SirModule,
    val: &SirValue,
    fuel_per_eval: u64,
) -> Option<Vec<SirValue>> {
    match val {
        SirValue::Bool(false) => Some(vec![]),
        SirValue::Bool(true) => Some(vec![SirValue::Bool(false)]),
        SirValue::U64(u) if *u <= EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT => {
            Some((0..*u).map(SirValue::U64).collect())
        }
        SirValue::U32(u) if u64::from(*u) <= EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT => {
            Some((0..*u).map(SirValue::U32).collect())
        }
        SirValue::U8(u) => Some((0..*u).map(SirValue::U8).collect()),
        SirValue::I64(i) if i.unsigned_abs() <= EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT => {
            let mag = i.unsigned_abs();
            if mag == 0 {
                return Some(vec![]);
            }
            let mut vals = Vec::with_capacity((2 * mag - 1) as usize);
            vals.push(SirValue::I64(0));
            for d in 1..mag {
                let d_i64 = d as i64;
                vals.push(SirValue::I64(d_i64));
                vals.push(SirValue::I64(-d_i64));
            }
            Some(vals)
        }
        SirValue::Int(n) => {
            let mag = n.abs().to_u64()?;
            if mag > EXHAUSTIVE_SCALAR_MAGNITUDE_LIMIT {
                return None;
            }
            if mag == 0 {
                return Some(vec![]);
            }
            let mut vals = Vec::with_capacity((2 * mag - 1) as usize);
            vals.push(SirValue::Int(BigInt::zero()));
            for d in 1..mag {
                let d_i64 = d as i64;
                vals.push(SirValue::Int(BigInt::from(d_i64)));
                vals.push(SirValue::Int(BigInt::from(-d_i64)));
            }
            Some(vals)
        }
        SirValue::Checked {
            pred_id,
            pred_name,
            value,
        } => {
            let resolved_pred_id = module
                .function(*pred_id)
                .or_else(|| module.find_function(pred_name))
                .map_or(*pred_id, |f| f.id);
            let inner_smaller = strictly_smaller_scalar_domain(module, value, fuel_per_eval)?;
            let filtered = inner_smaller
                .into_iter()
                .filter(|cand| {
                    eval_checked_predicate(module, resolved_pred_id, pred_name, cand, fuel_per_eval)
                })
                .map(|cand| SirValue::Checked {
                    pred_id: resolved_pred_id,
                    pred_name: pred_name.clone(),
                    value: Box::new(cand),
                })
                .collect();
            Some(filtered)
        }
        _ => None,
    }
}

fn value_satisfies_checked_invariants(
    module: &SirModule,
    ty: &ValType,
    val: &SirValue,
    fuel_per_eval: u64,
) -> bool {
    match (ty, val) {
        (
            ValType::Checked {
                inner,
                pred_id,
                pred_name,
            },
            SirValue::Checked { value, .. },
        ) => {
            value_satisfies_checked_invariants(module, inner, value, fuel_per_eval)
                && eval_checked_predicate(module, *pred_id, pred_name, value, fuel_per_eval)
        }
        (ValType::Checked { .. }, _) => false,
        (ValType::Option(inner_ty), SirValue::Option(Some(v))) => {
            value_satisfies_checked_invariants(module, inner_ty, v, fuel_per_eval)
        }
        (ValType::List(elem_ty), SirValue::List(items)) => items
            .iter()
            .all(|it| value_satisfies_checked_invariants(module, elem_ty, it, fuel_per_eval)),
        (ValType::Map(k_ty, v_ty), SirValue::Map(entries)) => entries.iter().all(|(k, v)| {
            value_satisfies_checked_invariants(module, k_ty, k, fuel_per_eval)
                && value_satisfies_checked_invariants(module, v_ty, v, fuel_per_eval)
        }),
        (ValType::Tuple(tys), SirValue::Tuple(vs)) => {
            tys.len() == vs.len()
                && tys
                    .iter()
                    .zip(vs)
                    .all(|(t, v)| value_satisfies_checked_invariants(module, t, v, fuel_per_eval))
        }
        (ValType::Struct(sid, _), SirValue::Struct { fields, .. }) => {
            let Some(sdecl) = module.struct_decl(*sid) else {
                return true;
            };
            sdecl.fields.len() == fields.len()
                && sdecl.fields.iter().zip(fields).all(|((_, fty), (_, fv))| {
                    value_satisfies_checked_invariants(module, fty, fv, fuel_per_eval)
                })
        }
        (
            ValType::Enum(eid, _),
            SirValue::Enum {
                variant_idx,
                payload: Some(p),
                ..
            },
        ) => {
            let Some(edecl) = module.enum_decl(*eid) else {
                return true;
            };
            match edecl.variants.get(*variant_idx) {
                Some((_, Some(pty))) => {
                    value_satisfies_checked_invariants(module, pty, p, fuel_per_eval)
                }
                _ => true,
            }
        }
        _ => true,
    }
}

fn test_candidate_reproduction(
    module: &SirModule,
    target_fn: &SirFunction,
    mode: &ShrinkMode,
    trial_vals: &[SirValue],
    initial_failure: &FailureDetail,
    fuel_per_eval: u64,
) -> Option<FailureDetail> {
    let params = match mode {
        ShrinkMode::ContractOrFn { params, .. } | ShrinkMode::CrossLaw { params, .. } => params,
    };
    if params.len() != trial_vals.len()
        || !params
            .iter()
            .zip(trial_vals)
            .all(|(p, v)| value_satisfies_checked_invariants(module, &p.ty, v, fuel_per_eval))
    {
        return None;
    }

    match mode {
        ShrinkMode::ContractOrFn {
            params,
            bound_contract,
            in_candidate_order,
        } => test_contract_or_fn_reproduction(
            module,
            target_fn,
            bound_contract.and_then(|cid| module.contract(cid)),
            params,
            *in_candidate_order,
            trial_vals,
            initial_failure,
            fuel_per_eval,
        ),
        ShrinkMode::CrossLaw {
            law_id,
            contract_id,
            ..
        } => {
            let contract = module.contract(*contract_id)?;
            let law = module.law(*law_id)?;
            test_cross_law_reproduction(
                module,
                contract,
                target_fn,
                law,
                trial_vals,
                initial_failure,
                fuel_per_eval,
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn test_contract_or_fn_reproduction(
    module: &SirModule,
    target_fn: &SirFunction,
    bound_contract: Option<&SirContract>,
    params: &[SirParam],
    in_candidate_order: bool,
    trial_vals: &[SirValue],
    initial_failure: &FailureDetail,
    fuel_per_eval: u64,
) -> Option<FailureDetail> {
    // Convert `trial_vals` into both contract-param order and candidate-param order.
    let (contract_args, cand_args): (Vec<SirValue>, Vec<SirValue>) =
        if let Some(via) = &target_fn.via {
            if in_candidate_order {
                let c_args = via
                    .contract_param_map
                    .iter()
                    .map(|&p_idx| trial_vals[p_idx].clone())
                    .collect();
                (c_args, trial_vals.to_vec())
            } else {
                let mut slots: Vec<Option<SirValue>> = vec![None; target_fn.params.len()];
                for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
                    *slots.get_mut(p_idx)? = Some(trial_vals.get(c_idx)?.clone());
                }
                let p_args: Vec<SirValue> = slots.into_iter().collect::<Option<Vec<_>>>()?;
                (trial_vals.to_vec(), p_args)
            }
        } else {
            (trial_vals.to_vec(), trial_vals.to_vec())
        };

    // 1. Fidelity invariant: every `requires` of the bound contract AND candidate function must hold.
    let mut contract_locals = BTreeMap::new();
    if let Some(contract) = bound_contract {
        for (p, v) in contract.params.iter().zip(&contract_args) {
            contract_locals.insert(p.id, v.clone());
        }
        for req in &contract.requires {
            match evaluate_expr_with_locals(
                module,
                &req.expr,
                &contract_locals,
                fuel_per_eval,
                None,
            ) {
                Ok(SirValue::Bool(true)) => {}
                _ => return None,
            }
        }
    }

    if !target_fn.requires.is_empty() {
        let mut fn_locals = BTreeMap::new();
        for (p, v) in target_fn.params.iter().zip(&cand_args) {
            fn_locals.insert(p.id, v.clone());
        }
        for req in &target_fn.requires {
            match evaluate_expr_with_locals(module, &req.expr, &fn_locals, fuel_per_eval, None) {
                Ok(SirValue::Bool(true)) => {}
                _ => return None,
            }
        }
    }

    let input_map = build_input_map(params, trial_vals);
    let is_via = target_fn.via.is_some();
    let via_span = target_fn
        .via
        .as_ref()
        .map(|v| v.span)
        .unwrap_or(target_fn.span);

    // 2. Evaluate candidate and verify exact match on `(failure.kind, failure.condition)`.
    let via_out = match evaluate_candidate_via(module, target_fn, &contract_args, fuel_per_eval) {
        Ok(out) => out,
        Err(SirEvalError::DomainError { message, span, .. }) => {
            if initial_failure.kind == "RuntimeDomainError" && message == initial_failure.condition
            {
                return Some(FailureDetail {
                    kind: "RuntimeDomainError",
                    condition: message,
                    input: input_map,
                    actual_output: None,
                    expected_output: initial_failure.expected_output.clone(),
                    raw_return: None,
                    inout_after: None,
                    adapter_ok: None,
                    projected_output: None,
                    span,
                });
            }
            return None;
        }
        Err(_) => return None,
    };

    if !via_out.adapter_ok {
        let cond = via_out
            .failed_condition
            .unwrap_or_else(|| "via adapter condition violated".to_string());
        if initial_failure.kind == "AdapterOkViolated" && cond == initial_failure.condition {
            return Some(FailureDetail {
                kind: "AdapterOkViolated",
                condition: cond,
                input: input_map,
                actual_output: None,
                expected_output: None,
                raw_return: Some(via_out.raw_return),
                inout_after: Some(via_out.inout_after),
                adapter_ok: Some(false),
                projected_output: None,
                span: via_span,
            });
        }
        return None;
    }

    let actual = via_out.projected?;

    // Check `DecisionMismatch` reproduction (only possible if a matching decision exists on this exact input).
    if initial_failure.kind == "DecisionMismatch" {
        let contract = bound_contract?;
        let empty = BTreeMap::new();
        for &did in &contract.decisions {
            let Some(dec) = module.decision(did) else {
                continue;
            };
            if format!("decision {}", dec.name) != initial_failure.condition {
                continue;
            }
            let mut dec_args = Vec::with_capacity(dec.inputs.len());
            for ie in &dec.inputs {
                dec_args
                    .push(evaluate_expr_with_locals(module, ie, &empty, fuel_per_eval, None).ok()?);
            }
            if dec_args != contract_args {
                continue;
            }
            match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    let exp_val =
                        evaluate_expr_with_locals(module, exp_expr, &empty, fuel_per_eval, None)
                            .ok()?;
                    if actual != exp_val {
                        return Some(FailureDetail {
                            kind: "DecisionMismatch",
                            condition: format!("decision {}", dec.name),
                            input: input_map,
                            actual_output: Some(actual.clone()),
                            expected_output: Some(exp_val),
                            raw_return: is_via.then_some(via_out.raw_return),
                            inout_after: is_via.then_some(via_out.inout_after),
                            adapter_ok: is_via.then_some(true),
                            projected_output: is_via.then_some(actual),
                            span: dec.span,
                        });
                    }
                }
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => {
                    let passed = crate::eval_decision_predicate(
                        module,
                        predicate,
                        *binder_id,
                        &actual,
                        fuel_per_eval,
                    )
                    .ok()?;
                    if !passed {
                        return Some(FailureDetail {
                            kind: "DecisionMismatch",
                            condition: format!("decision {}", dec.name),
                            input: input_map,
                            actual_output: Some(actual.clone()),
                            expected_output: None,
                            raw_return: is_via.then_some(via_out.raw_return),
                            inout_after: is_via.then_some(via_out.inout_after),
                            adapter_ok: is_via.then_some(true),
                            projected_output: is_via.then_some(actual),
                            span: dec.span,
                        });
                    }
                }
            }
        }
        return None;
    }

    let contract = bound_contract?;

    // Check contract `ensures` in declaration order (matching `check_candidate` evaluation order).
    for ens in &contract.ensures {
        let mut ens_locals = contract_locals.clone();
        ens_locals.insert(ens.binder_id, actual.clone());
        match evaluate_expr_with_locals(module, &ens.expr, &ens_locals, fuel_per_eval, None) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => {
                if initial_failure.kind == "EnsuresViolated"
                    && ens.source_text == initial_failure.condition
                {
                    return Some(FailureDetail {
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
                    });
                }
                // Candidate triggered a different `ensures` clause first -> reject to avoid failure drift.
                return None;
            }
            _ => return None,
        }
    }

    // Check pointwise laws in declaration order.
    for &lid in &contract.pointwise_laws {
        let law = &module.laws[lid.0 as usize];
        match eval_pointwise_law(module, law, &contract_args, &actual, fuel_per_eval) {
            Ok(true) => {}
            Ok(false) => {
                let cond = format!("law {}: {}", law.name, law.source_text);
                if failure_kinds_match(initial_failure.kind, "LawViolated")
                    && (cond == initial_failure.condition
                        || law_condition_matches(law, &initial_failure.condition))
                {
                    return Some(FailureDetail {
                        kind: "LawViolated",
                        condition: cond,
                        input: input_map,
                        actual_output: Some(actual.clone()),
                        expected_output: None,
                        raw_return: is_via.then_some(via_out.raw_return),
                        inout_after: is_via.then_some(via_out.inout_after),
                        adapter_ok: is_via.then_some(true),
                        projected_output: is_via.then_some(actual),
                        span: law.span,
                    });
                }
                return None;
            }
            Err(_) => return None,
        }
    }

    None
}

fn test_cross_law_reproduction(
    module: &SirModule,
    contract: &SirContract,
    target_fn: &SirFunction,
    law: &SirLaw,
    u_vals: &[SirValue],
    initial_failure: &FailureDetail,
    fuel_per_eval: u64,
) -> Option<FailureDetail> {
    let mut law_locals = BTreeMap::new();
    for (p, v) in law.params.iter().zip(u_vals) {
        law_locals.insert(p.id, v.clone());
    }
    let input_map = build_input_map(&law.params, u_vals);

    let match_adapter = |condition: String,
                         raw_return: SirValue,
                         inout_after: BTreeMap<String, SirValue>,
                         span|
     -> Option<FailureDetail> {
        if initial_failure.kind == "AdapterOkViolated" && condition == initial_failure.condition {
            Some(FailureDetail {
                kind: "AdapterOkViolated",
                condition,
                input: input_map.clone(),
                actual_output: None,
                expected_output: None,
                raw_return: Some(raw_return),
                inout_after: Some(inout_after),
                adapter_ok: Some(false),
                projected_output: None,
                span,
            })
        } else {
            None
        }
    };

    // 1. Check contract preconditions at every call site in `law`.
    for ev in &law.call_events {
        let mut c_args = Vec::with_capacity(ev.args.len());
        for ae in &ev.args {
            let mut calls = 0u64;
            match evaluate_expr_with_locals(
                module,
                ae,
                &law_locals,
                fuel_per_eval,
                Some((contract.id, target_fn.id, &mut calls)),
            ) {
                Ok(v) => c_args.push(v),
                Err(SirEvalError::AdapterOkViolated {
                    condition,
                    raw_return,
                    inout_after,
                    span,
                }) => {
                    return match_adapter(condition, *raw_return, inout_after, span);
                }
                Err(_) => return None,
            }
        }
        let mut c_locals = BTreeMap::new();
        for (cp, cv) in contract.params.iter().zip(&c_args) {
            c_locals.insert(cp.id, cv.clone());
        }
        for creq in &contract.requires {
            match evaluate_expr_with_locals(module, &creq.expr, &c_locals, fuel_per_eval, None) {
                Ok(SirValue::Bool(true)) => {}
                _ => return None,
            }
        }
    }

    // 2. Check `law.requires`.
    for req in &law.requires {
        let mut calls = 0u64;
        match evaluate_expr_with_locals(
            module,
            &req.expr,
            &law_locals,
            fuel_per_eval,
            Some((contract.id, target_fn.id, &mut calls)),
        ) {
            Ok(SirValue::Bool(true)) => {}
            Ok(SirValue::Bool(false)) => return None,
            Err(SirEvalError::AdapterOkViolated {
                condition,
                raw_return,
                inout_after,
                span,
            }) => {
                return match_adapter(condition, *raw_return, inout_after, span);
            }
            _ => return None,
        }
    }

    // 3. Evaluate `law.raw_body`.
    let mut calls = 0u64;
    match evaluate_expr_with_locals(
        module,
        &law.raw_body,
        &law_locals,
        fuel_per_eval,
        Some((contract.id, target_fn.id, &mut calls)),
    ) {
        Ok(SirValue::Bool(false)) => {
            let cond = format!("law {}", law.name);
            if initial_failure.kind == "CrossLawViolated"
                && (cond == initial_failure.condition
                    || law_condition_matches(law, &initial_failure.condition))
            {
                Some(FailureDetail {
                    kind: "CrossLawViolated",
                    condition: cond,
                    input: input_map,
                    actual_output: None,
                    expected_output: None,
                    raw_return: None,
                    inout_after: None,
                    adapter_ok: None,
                    projected_output: None,
                    span: law.span,
                })
            } else {
                None
            }
        }
        Err(SirEvalError::AdapterOkViolated {
            condition,
            raw_return,
            inout_after,
            span,
        }) => match_adapter(condition, *raw_return, inout_after, span),
        _ => None,
    }
}

/// Checks whether a `CorpusCase` applies to `(target_fn, bound_contract)`.
pub(crate) fn corpus_case_matches_target(
    case: &CorpusCase,
    target_fn: &SirFunction,
    bound_contract: Option<&SirContract>,
) -> bool {
    if case.target == target_fn.name {
        return true;
    }
    if let (Some(case_c), Some(bc)) = (&case.contract, bound_contract)
        && case_c == &bc.name
    {
        return true;
    }
    false
}

/// Helper used by `check_candidate_with_corpus` to evaluate a `CorpusCase` against a `SirFunction`
/// (supports both contract/candidate inputs and cross-input law inputs).
#[allow(clippy::too_many_arguments)]
pub(crate) fn replay_corpus_case(
    module: &SirModule,
    target_fn: &SirFunction,
    bound_contract: Option<&SirContract>,
    all_decisions: &[&DecisionCase],
    case: &CorpusCase,
    fuel_per_eval: u64,
    valid_calls: &mut u64,
    candidate_invocations: &mut u64,
) -> Result<Option<FailureDetail>, SirEvalError> {
    let is_via = target_fn.via.is_some();
    let via_span = target_fn
        .via
        .as_ref()
        .map(|v| v.span)
        .unwrap_or(target_fn.span);

    // Case 1: Cross-input law case (`CrossLawViolated`, or input keys matching a cross-input law).
    if let Some(contract) = bound_contract {
        let mut matched_law: Option<&SirLaw> = None;
        if case.failure_kind == "CrossLawViolated" {
            for &lid in &contract.cross_input_laws {
                if let Some(law) = module.law(lid)
                    && law_condition_matches(law, &case.condition)
                    && input_map_matches_params(&case.input, &law.params)
                {
                    matched_law = Some(law);
                    break;
                }
            }
        } else if !input_map_matches_params(&case.input, &contract.params)
            && !input_map_matches_params(&case.input, &target_fn.params)
        {
            for &lid in &contract.cross_input_laws {
                if let Some(law) = module.law(lid)
                    && input_map_matches_params(&case.input, &law.params)
                {
                    matched_law = Some(law);
                    break;
                }
            }
        }

        if let Some(law) = matched_law {
            let Some(u_vals) = extract_param_values(&case.input, &law.params, module) else {
                return Ok(None);
            };
            let mut law_locals = BTreeMap::new();
            for (p, v) in law.params.iter().zip(&u_vals) {
                law_locals.insert(p.id, v.clone());
            }
            let input_map = build_input_map(&law.params, &u_vals);

            // Check contract preconditions at call sites.
            for ev in &law.call_events {
                let mut c_args = Vec::with_capacity(ev.args.len());
                for ae in &ev.args {
                    let mut c = 0u64;
                    match evaluate_expr_with_locals(
                        module,
                        ae,
                        &law_locals,
                        fuel_per_eval,
                        Some((contract.id, target_fn.id, &mut c)),
                    ) {
                        Ok(v) => {
                            *candidate_invocations += c;
                            c_args.push(v);
                        }
                        Err(SirEvalError::AdapterOkViolated {
                            condition,
                            raw_return,
                            inout_after,
                            span,
                        }) => {
                            *candidate_invocations += c;
                            return Ok(Some(FailureDetail {
                                kind: "AdapterOkViolated",
                                condition,
                                input: input_map,
                                actual_output: None,
                                expected_output: None,
                                raw_return: Some(*raw_return),
                                inout_after: Some(inout_after),
                                adapter_ok: Some(false),
                                projected_output: None,
                                span,
                            }));
                        }
                        Err(_) => return Ok(None),
                    }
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
                        fuel_per_eval,
                        None,
                    ) {
                        Ok(SirValue::Bool(true)) => {}
                        _ => return Ok(None),
                    }
                }
            }

            // Check `law.requires`.
            for r in &law.requires {
                let mut calls = 0u64;
                match evaluate_expr_with_locals(
                    module,
                    &r.expr,
                    &law_locals,
                    fuel_per_eval,
                    Some((contract.id, target_fn.id, &mut calls)),
                ) {
                    Ok(SirValue::Bool(true)) => *candidate_invocations += calls,
                    Ok(SirValue::Bool(false)) => {
                        *candidate_invocations += calls;
                        return Ok(None);
                    }
                    Err(SirEvalError::AdapterOkViolated {
                        condition,
                        raw_return,
                        inout_after,
                        span,
                    }) => {
                        *candidate_invocations += calls;
                        return Ok(Some(FailureDetail {
                            kind: "AdapterOkViolated",
                            condition,
                            input: input_map,
                            actual_output: None,
                            expected_output: None,
                            raw_return: Some(*raw_return),
                            inout_after: Some(inout_after),
                            adapter_ok: Some(false),
                            projected_output: None,
                            span,
                        }));
                    }
                    Err(e) => return Err(e),
                    Ok(_) => unreachable!(),
                }
            }

            // Evaluate `law.raw_body`.
            let mut calls = 0u64;
            match evaluate_expr_with_locals(
                module,
                &law.raw_body,
                &law_locals,
                fuel_per_eval,
                Some((contract.id, target_fn.id, &mut calls)),
            ) {
                Ok(SirValue::Bool(true)) => {
                    *valid_calls += 1;
                    *candidate_invocations += calls;
                    return Ok(None);
                }
                Ok(SirValue::Bool(false)) => {
                    *valid_calls += 1;
                    *candidate_invocations += calls;
                    return Ok(Some(FailureDetail {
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
                    }));
                }
                Err(SirEvalError::AdapterOkViolated {
                    condition,
                    raw_return,
                    inout_after,
                    span,
                }) => {
                    *valid_calls += 1;
                    *candidate_invocations += calls;
                    return Ok(Some(FailureDetail {
                        kind: "AdapterOkViolated",
                        condition,
                        input: input_map,
                        actual_output: None,
                        expected_output: None,
                        raw_return: Some(*raw_return),
                        inout_after: Some(inout_after),
                        adapter_ok: Some(false),
                        projected_output: None,
                        span,
                    }));
                }
                Err(e) => return Err(e),
                Ok(_) => unreachable!(),
            }
        }
    }

    // Case 2: Contract or candidate parameter input.
    let (contract_args, input_map) = if let Some(contract) = bound_contract
        && input_map_matches_params(&case.input, &contract.params)
    {
        let Some(vals) = extract_param_values(&case.input, &contract.params, module) else {
            return Ok(None);
        };
        let map = build_input_map(&contract.params, &vals);
        (vals, map)
    } else if input_map_matches_params(&case.input, &target_fn.params) {
        let Some(raw_vals) = extract_param_values(&case.input, &target_fn.params, module) else {
            return Ok(None);
        };
        if let Some(via) = &target_fn.via
            && let Some(contract) = bound_contract
        {
            let c_vals: Vec<SirValue> = via
                .contract_param_map
                .iter()
                .map(|&p_idx| raw_vals[p_idx].clone())
                .collect();
            let map = build_input_map(&contract.params, &c_vals);
            (c_vals, map)
        } else {
            let map = build_input_map(&target_fn.params, &raw_vals);
            (raw_vals, map)
        }
    } else {
        return Ok(None);
    };

    // Check preconditions.
    let mut base_locals = BTreeMap::new();
    let reqs = if let Some(contract) = bound_contract {
        for (p, v) in contract.params.iter().zip(&contract_args) {
            base_locals.insert(p.id, v.clone());
        }
        &contract.requires
    } else {
        for (p, v) in target_fn.params.iter().zip(&contract_args) {
            base_locals.insert(p.id, v.clone());
        }
        &target_fn.requires
    };
    for r in reqs {
        match evaluate_expr_with_locals(module, &r.expr, &base_locals, fuel_per_eval, None)? {
            SirValue::Bool(true) => {}
            SirValue::Bool(false) => return Ok(None),
            _ => unreachable!(),
        }
    }

    *valid_calls += 1;
    *candidate_invocations += 1;

    let via_out = match evaluate_candidate_via(module, target_fn, &contract_args, fuel_per_eval) {
        Ok(out) => out,
        Err(SirEvalError::DomainError { message, span, .. }) => {
            return Ok(Some(FailureDetail {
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
            }));
        }
        Err(e) => return Err(e),
    };

    if !via_out.adapter_ok {
        return Ok(Some(FailureDetail {
            kind: "AdapterOkViolated",
            condition: via_out
                .failed_condition
                .unwrap_or_else(|| "via adapter condition violated".to_string()),
            input: input_map,
            actual_output: None,
            expected_output: None,
            raw_return: Some(via_out.raw_return),
            inout_after: Some(via_out.inout_after),
            adapter_ok: Some(false),
            projected_output: None,
            span: via_span,
        }));
    }

    let actual = via_out
        .projected
        .expect("adapter_ok == true guarantees projected output");

    // Check matching decisions if any.
    let empty = BTreeMap::new();
    for dec in all_decisions {
        let mut dec_args = Vec::with_capacity(dec.inputs.len());
        let mut ok = true;
        for ie in &dec.inputs {
            match evaluate_expr_with_locals(module, ie, &empty, fuel_per_eval, None) {
                Ok(v) => dec_args.push(v),
                Err(e @ SirEvalError::BudgetExhausted { .. }) => return Err(e),
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        if ok && dec_args == contract_args {
            match &dec.expect {
                DecisionExpect::Exact(exp_expr) => {
                    let exp_val =
                        evaluate_expr_with_locals(module, exp_expr, &empty, fuel_per_eval, None)?;
                    if actual != exp_val {
                        return Ok(Some(FailureDetail {
                            kind: "DecisionMismatch",
                            condition: format!("decision {}", dec.name),
                            input: input_map,
                            actual_output: Some(actual.clone()),
                            expected_output: Some(exp_val),
                            raw_return: is_via.then_some(via_out.raw_return),
                            inout_after: is_via.then_some(via_out.inout_after),
                            adapter_ok: is_via.then_some(true),
                            projected_output: is_via.then_some(actual),
                            span: dec.span,
                        }));
                    }
                }
                DecisionExpect::Where {
                    binder_id,
                    predicate,
                    ..
                } => {
                    let passed = crate::eval_decision_predicate(
                        module,
                        predicate,
                        *binder_id,
                        &actual,
                        fuel_per_eval,
                    )?;
                    if !passed {
                        return Ok(Some(FailureDetail {
                            kind: "DecisionMismatch",
                            condition: format!("decision {}", dec.name),
                            input: input_map,
                            actual_output: Some(actual.clone()),
                            expected_output: None,
                            raw_return: is_via.then_some(via_out.raw_return),
                            inout_after: is_via.then_some(via_out.inout_after),
                            adapter_ok: is_via.then_some(true),
                            projected_output: is_via.then_some(actual),
                            span: dec.span,
                        }));
                    }
                }
            }
        }
    }

    if let Some(contract) = bound_contract {
        for ens in &contract.ensures {
            let mut ens_locals = base_locals.clone();
            ens_locals.insert(ens.binder_id, actual.clone());
            match evaluate_expr_with_locals(module, &ens.expr, &ens_locals, fuel_per_eval, None)? {
                SirValue::Bool(true) => {}
                SirValue::Bool(false) => {
                    return Ok(Some(FailureDetail {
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
                    }));
                }
                _ => unreachable!(),
            }
        }

        for &lid in &contract.pointwise_laws {
            let law = &module.laws[lid.0 as usize];
            if !eval_pointwise_law(module, law, &contract_args, &actual, fuel_per_eval)? {
                return Ok(Some(FailureDetail {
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
                }));
            }
        }
    }

    Ok(None)
}

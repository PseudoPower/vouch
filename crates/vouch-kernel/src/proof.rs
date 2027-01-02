use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use vouch_self_core::linear_arith as self_linear_arith;

use crate::admit::{
    PathFacts, TypeRegistry, admit_env, build_registry_and_topo, check_domain,
    check_domain_with_sites, collect_def_deps, collect_pattern_vars, compute_def_digest,
    compute_env_digest, extract_verified_schemas_for_sites, hex_encode, is_ordered_map_key_type,
    prepare_def_scope_and_base_facts, typecheck_term, value_preds_all_admitted_in_def,
};
use crate::eval::eval_closed;
use crate::pretty::format_prop;
use crate::types::*;

/// First-order logical propositions over typed VCL terms.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VclProp {
    Eq(VclTerm, VclTerm),
    BoolTrue(VclTerm),
    Not(Box<VclProp>),
    And(Box<VclProp>, Box<VclProp>),
    Implies(Box<VclProp>, Box<VclProp>),
    Forall {
        var: VarId,
        ty: VclType,
        body: Box<VclProp>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RewriteDir {
    LeftToRight,
    RightToLeft,
}

/// Restricted, sound single-step symbolic reduction rules checked by `StepReduce`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ReduceRule {
    LetBeta,
    IfTrue,
    IfFalse,
    TupleProj,
    FieldProj,
    MatchCtor,
    ListConcatNil,
    ListConcatCons,
    ListSumNil,
    ListSumCons,
    ListMapNil,
    ListMapCons,
    ListFilterNil,
    ListFilterCons,
    ListFoldNil,
    ListFoldCons,
    FoldUntilNil,
    FoldUntilCons,
    MapContainsEmpty,
    MapContainsInsert,
    MapValuesEmpty,
    MapMapValuesEmpty,
    /// Rule M1: under `fresh_hyp: map_contains(rest, k) == false`,
    /// `list_sum(map_values(map_set(rest, k, v))) -> v + list_sum(map_values(rest))`.
    MapSumInsertFresh {
        fresh_hyp: String,
    },
    /// Rule M2: `map_map_values(map_set(rest, k, v), f, env) -> map_set(map_map_values(rest, f, env), k, f(env..., k, v))`.
    MapMapValuesInsert,
    /// Rule M3: `map_contains(map_map_values(m, f, env), q) -> map_contains(m, q)`.
    MapContainsMapValues,
    BoolNotTrue,
    BoolNotFalse,
    BoolEqRefl,
    CheckedValueFromProved,
}

impl ReduceRule {
    fn rule_tag(&self) -> &'static str {
        match self {
            ReduceRule::LetBeta => "StepReduce::LetBeta",
            ReduceRule::IfTrue => "StepReduce::IfTrue",
            ReduceRule::IfFalse => "StepReduce::IfFalse",
            ReduceRule::TupleProj => "StepReduce::TupleProj",
            ReduceRule::FieldProj => "StepReduce::FieldProj",
            ReduceRule::MatchCtor => "StepReduce::MatchCtor",
            ReduceRule::ListConcatNil => "StepReduce::ListConcatNil",
            ReduceRule::ListConcatCons => "StepReduce::ListConcatCons",
            ReduceRule::ListSumNil => "StepReduce::ListSumNil",
            ReduceRule::ListSumCons => "StepReduce::ListSumCons",
            ReduceRule::ListMapNil => "StepReduce::ListMapNil",
            ReduceRule::ListMapCons => "StepReduce::ListMapCons",
            ReduceRule::ListFilterNil => "StepReduce::ListFilterNil",
            ReduceRule::ListFilterCons => "StepReduce::ListFilterCons",
            ReduceRule::ListFoldNil => "StepReduce::ListFoldNil",
            ReduceRule::ListFoldCons => "StepReduce::ListFoldCons",
            ReduceRule::FoldUntilNil => "StepReduce::FoldUntilNil",
            ReduceRule::FoldUntilCons => "StepReduce::FoldUntilCons",
            ReduceRule::MapContainsEmpty => "StepReduce::MapContainsEmpty",
            ReduceRule::MapContainsInsert => "StepReduce::MapContainsInsert",
            ReduceRule::MapValuesEmpty => "StepReduce::MapValuesEmpty",
            ReduceRule::MapMapValuesEmpty => "StepReduce::MapMapValuesEmpty",
            ReduceRule::MapSumInsertFresh { .. } => "StepReduce::MapSumInsertFresh",
            ReduceRule::MapMapValuesInsert => "StepReduce::MapMapValuesInsert",
            ReduceRule::MapContainsMapValues => "StepReduce::MapContainsMapValues",
            ReduceRule::BoolNotTrue => "StepReduce::BoolNotTrue",
            ReduceRule::BoolNotFalse => "StepReduce::BoolNotFalse",
            ReduceRule::BoolEqRefl => "StepReduce::BoolEqRefl",
            ReduceRule::CheckedValueFromProved => "StepReduce::CheckedValueFromProved",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatchSplitArm {
    pub pattern: VclPattern,
    pub eq_hyp_name: String,
    pub proof: ProofStep,
}

/// Typed kernel proof terms covering all 8 K1.1 inference rule families.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofStep {
    // 1. Equational & Reduction
    Refl(VclTerm),
    Sym(Box<ProofStep>),
    Trans(Box<ProofStep>, Box<ProofStep>),
    Cong {
        template: VclTerm,
        holes: Vec<(VarId, ProofStep)>,
    },
    EvalEq {
        lhs: VclTerm,
        rhs: VclTerm,
    },
    StepReduce {
        from: VclTerm,
        to: VclTerm,
        rule: ReduceRule,
    },
    BoolTrueIntro(Box<ProofStep>),
    BoolTrueElim(Box<ProofStep>),
    /// From `Eq(a == b, true)` or `BoolTrue(a == b)` or `Eq(a != b, false)` -> `Eq(a, b)`.
    BoolEqElim(Box<ProofStep>),
    /// From `Eq(a, b)` -> `Eq(a == b, true)`.
    BoolEqIntro(Box<ProofStep>),

    // 2. Context & Propositional
    Assume(String),
    ImplIntro {
        hyp_name: String,
        antecedent: VclProp,
        body: Box<ProofStep>,
    },
    ModusPonens {
        imp: Box<ProofStep>,
        ant: Box<ProofStep>,
    },
    AndIntro(Box<ProofStep>, Box<ProofStep>),
    AndElimLeft(Box<ProofStep>),
    AndElimRight(Box<ProofStep>),
    ForallIntro {
        var: VarId,
        ty: VclType,
        body: Box<ProofStep>,
    },
    ForallElim {
        forall_proof: Box<ProofStep>,
        witness: VclTerm,
    },
    Cut {
        name: String,
        prop: VclProp,
        proof: Box<ProofStep>,
        cont: Box<ProofStep>,
    },
    UseLemma {
        name: String,
        args: Vec<VclTerm>,
    },
    Contradiction {
        hyp_a: Box<ProofStep>,
        hyp_b: Box<ProofStep>,
        target: VclProp,
    },
    /// Classical negation introduction: from `hyp_name: prop |- absurd` derive `Not(prop)`.
    NotIntro {
        hyp_name: String,
        prop: Box<VclProp>,
        proof_of_false: Box<ProofStep>,
    },
    /// Classical proof by contradiction: from `hyp_name: Not(target) |- absurd` derive `target`.
    ByContradiction {
        hyp_name: String,
        target: Box<VclProp>,
        proof_of_false: Box<ProofStep>,
    },
    /// Integer order antisymmetry: from `a <= b` and `b <= a` over `Int` derive `Eq(a, b)`.
    IntAntisym {
        le_proof: Box<ProofStep>,
        ge_proof: Box<ProofStep>,
    },

    // 3. Branching
    CaseSplit {
        cond: VclTerm,
        true_hyp: String,
        then_proof: Box<ProofStep>,
        false_hyp: String,
        else_proof: Box<ProofStep>,
    },
    MatchSplit {
        scrutinee: VclTerm,
        arms: Vec<MatchSplitArm>,
    },

    // 4. Guarded Definition Unfolding
    DefUnfold {
        callee: DefId,
        args: Vec<VclTerm>,
        precond_proofs: Vec<ProofStep>,
    },

    // 5. Contextual Rewriting
    Rewrite {
        eq_proof: Box<ProofStep>,
        dir: RewriteDir,
        base_proof: Box<ProofStep>,
        result_prop: VclProp,
    },

    // 6. Linear Integer Arithmetic Certificate
    LinearArith {
        goal: VclProp,
        hyps: Vec<(String, BigInt)>,
    },

    // 7. Structural List Induction
    ListInduct {
        var: VarId,
        elem_ty: VclType,
        predicate: VclProp,
        base: Box<ProofStep>,
        head_var: VarId,
        tail_var: VarId,
        ih_name: String,
        step: Box<ProofStep>,
    },

    // 8. Structural Canonical Map Induction
    MapInduct {
        var: VarId,
        key_ty: VclType,
        val_ty: VclType,
        predicate: VclProp,
        base: Box<ProofStep>,
        rest_var: VarId,
        key_var: VarId,
        val_var: VarId,
        fresh_name: String,
        ih_name: String,
        step: Box<ProofStep>,
    },

    // 9. Checked Witness Invariant Projection
    CheckedPred(VclTerm),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LemmaDecl {
    pub name: String,
    pub params: Vec<(VarId, String, VclType)>,
    pub statement: VclProp,
    pub proof: ProofStep,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TheoremDecl {
    pub theorem_id: String,
    pub target_def: DefId,
    pub expected_target_digest: Option<String>,
    pub params: Vec<(VarId, String, VclType)>,
    pub statement: VclProp,
    pub proof: ProofStep,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofModule {
    pub module_name: String,
    pub helper_defs: Vec<VclDef>,
    pub lemmas: Vec<LemmaDecl>,
    pub theorems: Vec<TheoremDecl>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PropertyKind {
    ContractLaw,
    ContractEnsures,
    AdapterOk,
    CheckerSoundness,
    CheckedConstruct,
    UserTheorem,
}

impl fmt::Display for PropertyKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PropertyKind::ContractLaw => write!(f, "ContractLaw"),
            PropertyKind::ContractEnsures => write!(f, "ContractEnsures"),
            PropertyKind::AdapterOk => write!(f, "AdapterOk"),
            PropertyKind::CheckerSoundness => write!(f, "CheckerSoundness"),
            PropertyKind::CheckedConstruct => write!(f, "CheckedConstruct"),
            PropertyKind::UserTheorem => write!(f, "UserTheorem"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ObligationId {
    pub property_kind: PropertyKind,
    pub target_name: String,
    pub target_version: Option<String>,
    pub contract_name: String,
    pub contract_version: Option<String>,
    pub law_name: String,
}

impl ObligationId {
    /// Short collision-free theorem identifier matching `.vpf` theorem headers
    /// while preserving backwards-compatible `<target_name>::<law_name>` for `ContractLaw`.
    pub fn theorem_key(&self) -> String {
        match self.property_kind {
            PropertyKind::ContractLaw | PropertyKind::UserTheorem => {
                format!("{}::{}", self.target_name, self.law_name)
            }
            PropertyKind::ContractEnsures => {
                format!("{}::ensures::{}", self.target_name, self.law_name)
            }
            PropertyKind::AdapterOk => format!("{}::adapter_ok", self.target_name),
            PropertyKind::CheckerSoundness => {
                format!("{}::checker_soundness::{}", self.target_name, self.law_name)
            }
            PropertyKind::CheckedConstruct => {
                format!("{}::checked::{}", self.target_name, self.law_name)
            }
        }
    }

    /// Canonical qualified obligation identifier distinguishing kind, contract version, law, and target.
    pub fn display_id(&self) -> String {
        let mut s = match self.property_kind {
            PropertyKind::ContractLaw => "law:".to_string(),
            PropertyKind::ContractEnsures => "ensures:".to_string(),
            PropertyKind::AdapterOk => "adapter_ok:".to_string(),
            PropertyKind::CheckerSoundness => "checker_soundness:".to_string(),
            PropertyKind::CheckedConstruct => "checked:".to_string(),
            PropertyKind::UserTheorem => "theorem:".to_string(),
        };
        s.push_str(&self.contract_name);
        if let Some(cv) = &self.contract_version {
            s.push('@');
            s.push_str(cv);
        }
        if !self.law_name.is_empty() {
            s.push('/');
            s.push_str(&self.law_name);
        }
        s.push('@');
        s.push_str(&self.target_name);
        if let Some(tv) = &self.target_version {
            s.push('@');
            s.push_str(tv);
        }
        s
    }
}

impl fmt::Display for ObligationId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.display_id())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofObligation {
    pub id: ObligationId,
    pub target_def: DefId,
    /// Closed first-order proposition (all parameters universally quantified,
    /// contract/law preconditions included).
    pub goal: VclProp,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UniversalCertificate {
    pub vcl_version: String,
    pub property_kind: PropertyKind,
    pub theorem_id: String,
    pub obligation_id: Option<ObligationId>,
    pub obligation_digest: Option<String>,
    pub proved_proposition: String,
    pub target_def: DefId,
    pub target_name: String,
    pub target_version: Option<String>,
    pub target_digest: String,
    pub env_digest: String,
    pub proof_digest: String,
    pub scope: String,
    pub assumptions: Vec<String>,
    pub rules_used: Vec<String>,
    #[serde(default)]
    pub proof_source: Option<String>,
}

#[derive(Debug, Clone)]
struct VerifiedLemma {
    params: Vec<(VarId, String, VclType)>,
    statement: VclProp,
    rules_used: BTreeSet<String>,
}

struct ProofChecker<'a> {
    extended_env: &'a AdmittedEnv,
    reg: TypeRegistry<'a>,
    verified_lemmas: &'a BTreeMap<String, VerifiedLemma>,
    theorem_name: &'a str,
    max_eval_steps: u64,
    rules_used: BTreeSet<String>,
}

impl<'a> ProofChecker<'a> {
    fn reject(&self, reason: impl Into<String>) -> KernelError {
        KernelError::ProofRejected {
            theorem: self.theorem_name.to_string(),
            reason: reason.into(),
        }
    }

    fn map_err(&self, err: KernelError) -> KernelError {
        match err {
            KernelError::ProofRejected { theorem, reason } => KernelError::ProofRejected {
                theorem: if theorem.is_empty() {
                    self.theorem_name.to_string()
                } else {
                    theorem
                },
                reason,
            },
            other => self.reject(other.to_string()),
        }
    }

    #[inline(never)]
    fn facts_from_hyps(&self, hyps: &BTreeMap<String, VclProp>) -> PathFacts {
        let mut facts = PathFacts::default();
        // Two passes ensure hypothesis ordering (e.g. `x == y` before `x != 0`) does not
        // prevent propagating non-zero or alias facts across hypotheses.
        for _ in 0..2 {
            for prop in hyps.values() {
                add_prop_to_facts(prop, &mut facts);
            }
        }
        facts
    }

    #[inline(never)]
    fn check_term_defined_in_hyps(
        &self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let facts = self.facts_from_hyps(hyps);
        self.check_term_defined(term, scope, &facts)
    }

    #[inline(never)]
    fn check_terms_defined_in_hyps(
        &self,
        terms: &[&VclTerm],
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let facts = self.facts_from_hyps(hyps);
        for t in terms {
            self.check_term_defined(t, scope, &facts)?;
        }
        Ok(())
    }

    #[inline(never)]
    fn check_prop_defined_in_hyps(
        &self,
        prop: &VclProp,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let facts = self.facts_from_hyps(hyps);
        self.check_prop_defined(prop, scope, &facts)
    }

    #[inline(never)]
    fn check_pred_defined_shadowing(
        &self,
        predicate: &VclProp,
        var: VarId,
        pred_scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let mut pred_shadow = BTreeSet::new();
        pred_shadow.insert(var);
        let pred_facts = self.facts_from_hyps(hyps).without_vars(&pred_shadow);
        self.check_prop_defined(predicate, pred_scope, &pred_facts)
    }

    #[inline(never)]
    fn check_term_defined(
        &self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        facts: &PathFacts,
    ) -> Result<(), KernelError> {
        check_domain(self.theorem_name, term, scope, facts, &self.reg).map_err(|e| self.map_err(e))
    }

    #[inline(never)]
    fn check_prop_defined(
        &self,
        prop: &VclProp,
        scope: &BTreeMap<VarId, VclType>,
        facts: &PathFacts,
    ) -> Result<(), KernelError> {
        match prop {
            VclProp::Eq(a, b) => {
                self.check_term_defined(a, scope, facts)?;
                self.check_term_defined(b, scope, facts)
            }
            VclProp::BoolTrue(t) => self.check_term_defined(t, scope, facts),
            VclProp::Not(p) => self.check_prop_defined(p, scope, facts),
            VclProp::And(a, b) => {
                self.check_prop_defined(a, scope, facts)?;
                let mut next_facts = facts.clone();
                add_prop_to_facts(a, &mut next_facts);
                self.check_prop_defined(b, scope, &next_facts)
            }
            VclProp::Implies(a, b) => {
                self.check_prop_defined(a, scope, facts)?;
                let mut next_facts = facts.clone();
                add_prop_to_facts(a, &mut next_facts);
                self.check_prop_defined(b, scope, &next_facts)
            }
            VclProp::Forall { var, ty, body } => {
                let mut shadowed = BTreeSet::new();
                shadowed.insert(*var);
                let inner_facts = facts.without_vars(&shadowed);
                let mut inner_scope = scope.clone();
                inner_scope.insert(*var, ty.clone());
                self.check_prop_defined(body, &inner_scope, &inner_facts)
            }
        }
    }

    fn subst_term_checked(
        &self,
        term: &VclTerm,
        var: VarId,
        replacement: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclTerm, KernelError> {
        let mut map = BTreeMap::new();
        map.insert(var, replacement.clone());
        self.subst_term_many_checked(term, &map, scope, hyps)
    }

    fn subst_term_many_checked(
        &self,
        term: &VclTerm,
        subst: &BTreeMap<VarId, VclTerm>,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclTerm, KernelError> {
        if subst.is_empty() {
            return Ok(term.clone());
        }
        let mut used = BTreeSet::new();
        collect_context_vars(scope, hyps, &mut used);
        collect_all_vars_term(term, &mut used);
        for (k, v) in subst {
            used.insert(*k);
            collect_all_vars_term(v, &mut used);
        }
        let mut alloc = FreshVarAllocator::new(used);
        try_subst_term_with_alloc(term, subst, &mut alloc).map_err(|e| self.map_err(e))
    }

    fn subst_prop_checked(
        &self,
        prop: &VclProp,
        var: VarId,
        replacement: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclProp, KernelError> {
        let mut map = BTreeMap::new();
        map.insert(var, replacement.clone());
        self.subst_prop_many_checked(prop, &map, scope, hyps)
    }

    fn subst_prop_many_checked(
        &self,
        prop: &VclProp,
        subst: &BTreeMap<VarId, VclTerm>,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclProp, KernelError> {
        if subst.is_empty() {
            return Ok(prop.clone());
        }
        let mut used = BTreeSet::new();
        collect_context_vars(scope, hyps, &mut used);
        collect_all_vars_prop(prop, &mut used);
        for (k, v) in subst {
            used.insert(*k);
            collect_all_vars_term(v, &mut used);
        }
        let mut alloc = FreshVarAllocator::new(used);
        try_subst_prop_with_alloc(prop, subst, &mut alloc).map_err(|e| self.map_err(e))
    }

    fn tc_term(
        &self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        ctx: &str,
    ) -> Result<VclType, KernelError> {
        typecheck_term(term, scope, &self.reg, ctx).map_err(|e| self.map_err(e))
    }

    fn tc_prop(&self, prop: &VclProp, scope: &BTreeMap<VarId, VclType>) -> Result<(), KernelError> {
        match prop {
            VclProp::Eq(lhs, rhs) => {
                let lt = self.tc_term(lhs, scope, "prop Eq lhs")?;
                let rt = self.tc_term(rhs, scope, "prop Eq rhs")?;
                if lt != rt {
                    return Err(self.reject(format!(
                        "Eq proposition operand type mismatch: {lt} vs {rt}"
                    )));
                }
                Ok(())
            }
            VclProp::BoolTrue(t) => {
                let ty = self.tc_term(t, scope, "prop BoolTrue")?;
                if ty != VclType::Bool {
                    return Err(self.reject(format!("BoolTrue expects Bool, got {ty}")));
                }
                Ok(())
            }
            VclProp::Not(p) => self.tc_prop(p, scope),
            VclProp::And(a, b) | VclProp::Implies(a, b) => {
                self.tc_prop(a, scope)?;
                self.tc_prop(b, scope)
            }
            VclProp::Forall { var, ty, body } => {
                self.reg.validate_type(ty).map_err(|e| self.map_err(e))?;
                let mut inner = scope.clone();
                inner.insert(*var, ty.clone());
                self.tc_prop(body, &inner)
            }
        }
    }

    fn check_step(
        &mut self,
        mut step: &ProofStep,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclProp, KernelError> {
        // Peel right-nested `Cut` chains iteratively so arbitrarily long sequential proofs
        // (including Alethe reconstructions with hundreds/thousands of steps) run in O(1) stack.
        let mut owned_hyps: Option<BTreeMap<String, VclProp>> = None;
        while let ProofStep::Cut {
            name,
            prop,
            proof,
            cont,
        } = step
        {
            self.rules_used.insert("Cut".to_string());
            let cur_hyps = owned_hyps.as_ref().unwrap_or(hyps);
            self.tc_prop(prop, scope)?;
            self.check_prop_defined_in_hyps(prop, scope, cur_hyps)?;
            let derived = self.check_step(proof, scope, cur_hyps)?;
            if !props_alpha_eq(&derived, prop) {
                return Err(self.reject(format!(
                    "Cut '{name}' proof does not match declared proposition"
                )));
            }
            let hmap = owned_hyps.get_or_insert_with(|| hyps.clone());
            hmap.insert(name.clone(), prop.clone());
            step = cont;
        }
        let active_hyps = owned_hyps.as_ref().unwrap_or(hyps);
        self.check_step_non_cut(step, scope, active_hyps)
    }

    #[inline(never)]
    fn check_step_non_cut(
        &mut self,
        step: &ProofStep,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclProp, KernelError> {
        match step {
            ProofStep::Refl(term) => {
                self.rules_used.insert("Refl".to_string());
                let _ = self.tc_term(term, scope, "Refl")?;
                self.check_term_defined_in_hyps(term, scope, hyps)?;
                Ok(VclProp::Eq(term.clone(), term.clone()))
            }

            ProofStep::Sym(inner) => {
                self.rules_used.insert("Sym".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::Eq(a, b) => Ok(VclProp::Eq(b, a)),
                    other => Err(self.reject(format!("Sym expects Eq, got {other:?}"))),
                }
            }

            ProofStep::Trans(p1, p2) => {
                self.rules_used.insert("Trans".to_string());
                let VclProp::Eq(a, b1) = self.check_step(p1, scope, hyps)? else {
                    return Err(self.reject("Trans first proof must derive Eq"));
                };
                let VclProp::Eq(b2, c) = self.check_step(p2, scope, hyps)? else {
                    return Err(self.reject("Trans second proof must derive Eq"));
                };
                if !terms_alpha_eq(&b1, &b2) {
                    return Err(self.reject("Trans middle terms are not alpha-equivalent"));
                }
                Ok(VclProp::Eq(a, c))
            }

            ProofStep::Cong { template, holes } => {
                self.rules_used.insert("Cong".to_string());
                let mut template_scope = scope.clone();
                let mut lhs_map = BTreeMap::new();
                let mut rhs_map = BTreeMap::new();
                let mut seen_holes = BTreeSet::new();

                for (hole_var, hole_proof) in holes {
                    if !seen_holes.insert(*hole_var) {
                        return Err(self.reject(format!(
                            "Cong duplicate hole variable VarId({})",
                            hole_var.0
                        )));
                    }
                    let VclProp::Eq(l, r) = self.check_step(hole_proof, scope, hyps)? else {
                        return Err(self.reject(format!(
                            "Cong hole VarId({}) proof must derive Eq",
                            hole_var.0
                        )));
                    };
                    let eq_ty = self.tc_term(&l, scope, "Cong hole lhs")?;
                    template_scope.insert(*hole_var, eq_ty);
                    lhs_map.insert(*hole_var, l);
                    rhs_map.insert(*hole_var, r);
                }

                let _ = self.tc_term(template, &template_scope, "Cong template")?;
                let lhs_term = self.subst_term_many_checked(template, &lhs_map, scope, hyps)?;
                let rhs_term = self.subst_term_many_checked(template, &rhs_map, scope, hyps)?;
                self.check_terms_defined_in_hyps(&[&lhs_term, &rhs_term], scope, hyps)?;
                Ok(VclProp::Eq(lhs_term, rhs_term))
            }

            ProofStep::EvalEq { lhs, rhs } => {
                self.rules_used.insert("EvalEq".to_string());
                let empty_scope = BTreeMap::new();
                let lt = self.tc_term(lhs, &empty_scope, "EvalEq lhs")?;
                let rt = self.tc_term(rhs, &empty_scope, "EvalEq rhs")?;
                if lt != rt {
                    return Err(self.reject(format!("EvalEq type mismatch: {lt} vs {rt}")));
                }
                let (lv, _) = eval_closed(self.extended_env, lhs, self.max_eval_steps)
                    .map_err(|e| self.map_err(e))?;
                let (rv, _) = eval_closed(self.extended_env, rhs, self.max_eval_steps)
                    .map_err(|e| self.map_err(e))?;
                if lv != rv {
                    return Err(
                        self.reject(format!("EvalEq values differ: lhs = {lv}, rhs = {rv}"))
                    );
                }
                Ok(VclProp::Eq(lhs.clone(), rhs.clone()))
            }

            ProofStep::StepReduce { from, to, rule } => {
                self.rules_used.insert("StepReduce".to_string());
                self.rules_used.insert(rule.rule_tag().to_string());
                let from_ty = self.tc_term(from, scope, "StepReduce from")?;
                let to_ty = self.tc_term(to, scope, "StepReduce to")?;
                if from_ty != to_ty {
                    return Err(
                        self.reject(format!("StepReduce type mismatch: {from_ty} vs {to_ty}"))
                    );
                }
                self.check_terms_defined_in_hyps(&[from, to], scope, hyps)?;
                self.verify_reduce_rule(from, to, &from_ty, rule, scope, hyps)?;
                Ok(VclProp::Eq(from.clone(), to.clone()))
            }

            ProofStep::BoolTrueIntro(inner) => {
                self.rules_used.insert("BoolTrueIntro".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::Eq(
                        t,
                        VclTerm::Lit {
                            value: VclValue::Bool(true),
                            ..
                        },
                    ) => Ok(VclProp::BoolTrue(t)),
                    VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::Bool(true),
                            ..
                        },
                        t,
                    ) => Ok(VclProp::BoolTrue(t)),
                    _ => Err(self.reject("BoolTrueIntro expects Eq(t, true) or Eq(true, t)")),
                }
            }

            ProofStep::BoolTrueElim(inner) => {
                self.rules_used.insert("BoolTrueElim".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::BoolTrue(t) => Ok(VclProp::Eq(t, VclTerm::bool_lit(true))),
                    _ => Err(self.reject("BoolTrueElim expects BoolTrue(t)")),
                }
            }

            ProofStep::BoolEqElim(inner) => {
                self.rules_used.insert("BoolEqElim".to_string());
                let prop = self.check_step(inner, scope, hyps)?;
                match unwrap_bool_prop(&prop) {
                    Some((
                        VclTerm::Binary {
                            op: VclBinOp::Eq,
                            lhs,
                            rhs,
                            ..
                        },
                        true,
                    ))
                    | Some((
                        VclTerm::Binary {
                            op: VclBinOp::Ne,
                            lhs,
                            rhs,
                            ..
                        },
                        false,
                    )) => Ok(VclProp::Eq(*lhs, *rhs)),
                    _ => Err(self.reject(
                        "BoolEqElim expects BoolTrue(a == b), Eq(a == b, true), or Eq(a != b, false)",
                    )),
                }
            }

            ProofStep::BoolEqIntro(inner) => {
                self.rules_used.insert("BoolEqIntro".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::Eq(a, b) => Ok(VclProp::Eq(
                        VclTerm::Binary {
                            op: VclBinOp::Eq,
                            lhs: Box::new(a),
                            rhs: Box::new(b),
                            origin: None,
                        },
                        VclTerm::bool_lit(true),
                    )),
                    _ => Err(self.reject("BoolEqIntro expects Eq(a, b)")),
                }
            }

            ProofStep::Assume(name) => {
                self.rules_used.insert("Assume".to_string());
                hyps.get(name)
                    .cloned()
                    .ok_or_else(|| self.reject(format!("unknown hypothesis '{name}'")))
            }

            ProofStep::ImplIntro {
                hyp_name,
                antecedent,
                body,
            } => {
                self.rules_used.insert("ImplIntro".to_string());
                self.tc_prop(antecedent, scope)?;
                self.check_prop_defined_in_hyps(antecedent, scope, hyps)?;
                let mut inner_hyps = hyps.clone();
                inner_hyps.insert(hyp_name.clone(), antecedent.clone());
                let consequent = self.check_step(body, scope, &inner_hyps)?;
                Ok(VclProp::Implies(
                    Box::new(antecedent.clone()),
                    Box::new(consequent),
                ))
            }

            ProofStep::ModusPonens { imp, ant } => {
                self.rules_used.insert("ModusPonens".to_string());
                let VclProp::Implies(expected_ant, consequent) =
                    self.check_step(imp, scope, hyps)?
                else {
                    return Err(self.reject("ModusPonens implication proof must derive Implies"));
                };
                let actual_ant = self.check_step(ant, scope, hyps)?;
                if !props_alpha_eq(&expected_ant, &actual_ant) {
                    return Err(self.reject("ModusPonens antecedent does not match implication"));
                }
                Ok(*consequent)
            }

            ProofStep::AndIntro(left, right) => {
                self.rules_used.insert("AndIntro".to_string());
                let a = self.check_step(left, scope, hyps)?;
                let b = self.check_step(right, scope, hyps)?;
                Ok(VclProp::And(Box::new(a), Box::new(b)))
            }

            ProofStep::AndElimLeft(inner) => {
                self.rules_used.insert("AndElimLeft".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::And(a, _) => Ok(*a),
                    _ => Err(self.reject("AndElimLeft expects And")),
                }
            }

            ProofStep::AndElimRight(inner) => {
                self.rules_used.insert("AndElimRight".to_string());
                match self.check_step(inner, scope, hyps)? {
                    VclProp::And(_, b) => Ok(*b),
                    _ => Err(self.reject("AndElimRight expects And")),
                }
            }

            ProofStep::ForallIntro { var, ty, body } => {
                self.rules_used.insert("ForallIntro".to_string());
                self.reg.validate_type(ty).map_err(|e| self.map_err(e))?;
                if scope.contains_key(var) || hyps_contain_free_var(hyps, *var) {
                    return Err(self.reject(format!(
                        "ForallIntro variable VarId({}) is not fresh in current scope/context",
                        var.0
                    )));
                }
                let mut inner_scope = scope.clone();
                inner_scope.insert(*var, ty.clone());
                let body_prop = self.check_step(body, &inner_scope, hyps)?;
                Ok(VclProp::Forall {
                    var: *var,
                    ty: ty.clone(),
                    body: Box::new(body_prop),
                })
            }

            ProofStep::ForallElim {
                forall_proof,
                witness,
            } => {
                self.rules_used.insert("ForallElim".to_string());
                let VclProp::Forall { var, ty, body } =
                    self.check_step(forall_proof, scope, hyps)?
                else {
                    return Err(self.reject("ForallElim expects Forall proposition"));
                };
                let witness_ty = self.tc_term(witness, scope, "ForallElim witness")?;
                if witness_ty != ty {
                    return Err(self.reject(format!(
                        "ForallElim witness type mismatch: expected {ty}, got {witness_ty}"
                    )));
                }
                self.check_term_defined_in_hyps(witness, scope, hyps)?;
                self.subst_prop_checked(&body, var, witness, scope, hyps)
            }

            ProofStep::Cut { .. } => {
                unreachable!("Cut chains are peeled iteratively in check_step")
            }

            ProofStep::UseLemma { name, args } => {
                self.rules_used.insert("UseLemma".to_string());
                let lemma = self
                    .verified_lemmas
                    .get(name)
                    .ok_or_else(|| self.reject(format!("unknown or unverified lemma '{name}'")))?;
                if args.len() != lemma.params.len() {
                    return Err(self.reject(format!(
                        "UseLemma '{name}' arity mismatch: expected {}, got {}",
                        lemma.params.len(),
                        args.len()
                    )));
                }
                let mut subst = BTreeMap::new();
                for (arg, (vid, pname, expected_ty)) in args.iter().zip(&lemma.params) {
                    let actual_ty =
                        self.tc_term(arg, scope, &format!("UseLemma '{name}' arg '{pname}'"))?;
                    if &actual_ty != expected_ty {
                        return Err(self.reject(format!(
                            "UseLemma '{name}' argument '{pname}' type mismatch: expected {expected_ty}, got {actual_ty}"
                        )));
                    }
                    subst.insert(*vid, arg.clone());
                }
                let arg_refs: Vec<&VclTerm> = args.iter().collect();
                self.check_terms_defined_in_hyps(&arg_refs, scope, hyps)?;
                for r in &lemma.rules_used {
                    self.rules_used.insert(r.clone());
                }
                self.subst_prop_many_checked(&lemma.statement, &subst, scope, hyps)
            }

            ProofStep::Contradiction {
                hyp_a,
                hyp_b,
                target,
            } => {
                self.rules_used.insert("Contradiction".to_string());
                self.tc_prop(target, scope)?;
                self.check_prop_defined_in_hyps(target, scope, hyps)?;
                let pa = self.check_step(hyp_a, scope, hyps)?;
                let pb = self.check_step(hyp_b, scope, hyps)?;
                if is_contradictory_pair(&pa, &pb) {
                    Ok(target.clone())
                } else {
                    Err(self.reject("Contradiction hypotheses do not form a valid contradiction"))
                }
            }

            ProofStep::NotIntro {
                hyp_name,
                prop,
                proof_of_false,
            } => {
                self.rules_used.insert("NotIntro".to_string());
                self.tc_prop(prop, scope)?;
                self.check_prop_defined_in_hyps(prop, scope, hyps)?;
                let mut inner_hyps = hyps.clone();
                inner_hyps.insert(hyp_name.clone(), (**prop).clone());
                let derived = self.check_step(proof_of_false, scope, &inner_hyps)?;
                if is_absurd_prop(&derived) {
                    Ok(VclProp::Not(prop.clone()))
                } else {
                    Err(self.reject("NotIntro proof_of_false did not derive an absurd proposition"))
                }
            }

            ProofStep::ByContradiction {
                hyp_name,
                target,
                proof_of_false,
            } => {
                self.rules_used.insert("ByContradiction".to_string());
                self.tc_prop(target, scope)?;
                self.check_prop_defined_in_hyps(target, scope, hyps)?;
                let mut inner_hyps = hyps.clone();
                inner_hyps.insert(hyp_name.clone(), VclProp::Not(target.clone()));
                let derived = self.check_step(proof_of_false, scope, &inner_hyps)?;
                if is_absurd_prop(&derived) {
                    Ok((**target).clone())
                } else {
                    Err(self.reject(
                        "ByContradiction proof_of_false did not derive an absurd proposition",
                    ))
                }
            }

            ProofStep::IntAntisym { le_proof, ge_proof } => {
                self.rules_used.insert("IntAntisym".to_string());
                let le_prop = self.check_step(le_proof, scope, hyps)?;
                let ge_prop = self.check_step(ge_proof, scope, hyps)?;
                let Some((a1, b1)) = self.extract_int_le_pair(&le_prop, scope) else {
                    return Err(
                        self.reject("IntAntisym first premise must prove an Int `a <= b` bound")
                    );
                };
                let Some((b2, a2)) = self.extract_int_le_pair(&ge_prop, scope) else {
                    return Err(
                        self.reject("IntAntisym second premise must prove an Int `b <= a` bound")
                    );
                };
                if terms_alpha_eq(&a1, &a2) && terms_alpha_eq(&b1, &b2) {
                    Ok(VclProp::Eq(a1, b1))
                } else {
                    Err(self.reject(
                        "IntAntisym premises do not match opposite `a <= b` and `b <= a` bounds",
                    ))
                }
            }

            ProofStep::CaseSplit {
                cond,
                true_hyp,
                then_proof,
                false_hyp,
                else_proof,
            } => {
                self.rules_used.insert("CaseSplit".to_string());
                let cond_ty = self.tc_term(cond, scope, "CaseSplit condition")?;
                if cond_ty != VclType::Bool {
                    return Err(
                        self.reject(format!("CaseSplit condition must be Bool, got {cond_ty}"))
                    );
                }
                self.check_term_defined_in_hyps(cond, scope, hyps)?;

                let mut then_hyps = hyps.clone();
                then_hyps.insert(
                    true_hyp.clone(),
                    VclProp::Eq(cond.clone(), VclTerm::bool_lit(true)),
                );
                let then_prop = self.check_step(then_proof, scope, &then_hyps)?;

                let mut else_hyps = hyps.clone();
                else_hyps.insert(
                    false_hyp.clone(),
                    VclProp::Eq(cond.clone(), VclTerm::bool_lit(false)),
                );
                let else_prop = self.check_step(else_proof, scope, &else_hyps)?;

                if !props_alpha_eq(&then_prop, &else_prop) {
                    return Err(self.reject(
                        "CaseSplit then and else branches derived different propositions",
                    ));
                }
                Ok(then_prop)
            }

            ProofStep::MatchSplit { scrutinee, arms } => {
                self.rules_used.insert("MatchSplit".to_string());
                let scrut_ty = self.tc_term(scrutinee, scope, "MatchSplit scrutinee")?;
                self.check_term_defined_in_hyps(scrutinee, scope, hyps)?;
                if arms.is_empty() {
                    return Err(self.reject("MatchSplit requires at least one arm"));
                }

                let expected_ctors = expected_constructors(&scrut_ty, &self.reg)
                    .ok_or_else(|| {
                        self.reject(format!(
                            "MatchSplit only supports Enum, Option, Step, or Bool scrutinees, got {scrut_ty}"
                        ))
                    })?;

                let mut covered_ctors = BTreeSet::new();
                let mut common_prop: Option<VclProp> = None;

                for arm in arms {
                    let mut used = BTreeSet::new();
                    collect_context_vars(scope, hyps, &mut used);
                    collect_all_vars_term(scrutinee, &mut used);
                    collect_pattern_vars(&arm.pattern, &mut used);
                    collect_all_vars_step(&arm.proof, &mut used);
                    let mut alloc = FreshVarAllocator::new(used);
                    let mut arm_bindings = BTreeMap::new();
                    let mut arm_local_vars = BTreeSet::new();

                    let (ctor_key, ctor_term) = self.check_match_split_pattern(
                        &arm.pattern,
                        &scrut_ty,
                        scope,
                        hyps,
                        &mut arm_bindings,
                        &mut arm_local_vars,
                        &mut alloc,
                    )?;

                    if !covered_ctors.insert(ctor_key) {
                        return Err(self.reject(format!(
                            "MatchSplit duplicate arm for constructor #{ctor_key}"
                        )));
                    }

                    let mut arm_scope = scope.clone();
                    arm_scope.extend(arm_bindings);
                    let mut arm_hyps = hyps.clone();
                    arm_hyps.insert(
                        arm.eq_hyp_name.clone(),
                        VclProp::Eq(scrutinee.clone(), ctor_term),
                    );

                    let arm_prop = self.check_step(&arm.proof, &arm_scope, &arm_hyps)?;

                    let arm_fv = free_vars_prop(&arm_prop);
                    if let Some(leaked) = arm_local_vars.iter().find(|v| arm_fv.contains(v)) {
                        return Err(self.reject(format!(
                            "MatchSplit arm conclusion leaks pattern-bound variable VarId({})",
                            leaked.0
                        )));
                    }

                    if let Some(prev) = &common_prop {
                        if !props_alpha_eq(prev, &arm_prop) {
                            return Err(
                                self.reject("MatchSplit arms derived different propositions")
                            );
                        }
                    } else {
                        common_prop = Some(arm_prop);
                    }
                }

                if covered_ctors.len() != expected_ctors {
                    return Err(self.reject(format!(
                        "MatchSplit is non-exhaustive: covered {} of {} constructors for {scrut_ty}",
                        covered_ctors.len(),
                        expected_ctors
                    )));
                }

                Ok(common_prop.expect("non-empty arms"))
            }

            ProofStep::DefUnfold {
                callee,
                args,
                precond_proofs,
            } => {
                self.rules_used.insert("DefUnfold".to_string());
                let def =
                    self.reg.defs.get(callee).copied().ok_or_else(|| {
                        self.reject(format!("DefUnfold unknown DefId({})", callee.0))
                    })?;
                if args.len() != def.params.len() {
                    return Err(self.reject(format!(
                        "DefUnfold '{}' arity mismatch: expected {}, got {}",
                        def.name,
                        def.params.len(),
                        args.len()
                    )));
                }

                let mut subst = BTreeMap::new();
                for (arg, (vid, pname, expected_ty)) in args.iter().zip(&def.params) {
                    let actual_ty = self.tc_term(
                        arg,
                        scope,
                        &format!("DefUnfold '{}' arg '{pname}'", def.name),
                    )?;
                    if &actual_ty != expected_ty {
                        return Err(self.reject(format!(
                            "DefUnfold '{}' argument '{pname}' type mismatch: expected {expected_ty}, got {actual_ty}",
                            def.name
                        )));
                    }
                    subst.insert(*vid, arg.clone());
                }
                let arg_refs: Vec<&VclTerm> = args.iter().collect();
                self.check_terms_defined_in_hyps(&arg_refs, scope, hyps)?;

                let reqs: Vec<&VclTerm> = def.requires.iter().collect();
                if precond_proofs.len() != reqs.len() {
                    return Err(self.reject(format!(
                        "DefUnfold '{}' expects {} precondition proof(s), got {}",
                        def.name,
                        reqs.len(),
                        precond_proofs.len()
                    )));
                }

                for (req_term, pre_proof) in reqs.iter().zip(precond_proofs) {
                    let expected_req =
                        self.subst_term_many_checked(req_term, &subst, scope, hyps)?;
                    let derived = self.check_step(pre_proof, scope, hyps)?;
                    let ok = match &derived {
                        VclProp::BoolTrue(t) => terms_alpha_eq(t, &expected_req),
                        VclProp::Eq(
                            t,
                            VclTerm::Lit {
                                value: VclValue::Bool(true),
                                ..
                            },
                        )
                        | VclProp::Eq(
                            VclTerm::Lit {
                                value: VclValue::Bool(true),
                                ..
                            },
                            t,
                        ) => terms_alpha_eq(t, &expected_req),
                        _ => false,
                    };
                    if !ok {
                        return Err(self.reject(format!(
                            "DefUnfold '{}' precondition proof does not discharge requires clause",
                            def.name
                        )));
                    }
                }

                let unfolded = self.subst_term_many_checked(&def.body, &subst, scope, hyps)?;
                Ok(VclProp::Eq(
                    VclTerm::Call {
                        callee: *callee,
                        args: args.clone(),
                        origin: None,
                    },
                    unfolded,
                ))
            }

            ProofStep::Rewrite {
                eq_proof,
                dir,
                base_proof,
                result_prop,
            } => {
                self.rules_used.insert("Rewrite".to_string());
                let VclProp::Eq(l, r) = self.check_step(eq_proof, scope, hyps)? else {
                    return Err(self.reject("Rewrite eq_proof must derive Eq"));
                };
                let (src, dst) = match dir {
                    RewriteDir::LeftToRight => (&l, &r),
                    RewriteDir::RightToLeft => (&r, &l),
                };
                let base_prop = self.check_step(base_proof, scope, hyps)?;
                self.tc_prop(result_prop, scope)?;
                self.check_prop_defined_in_hyps(result_prop, scope, hyps)?;

                if !can_rewrite_prop(
                    &base_prop,
                    result_prop,
                    src,
                    dst,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    0,
                ) {
                    return Err(self.reject(
                        "Rewrite result_prop is not validly obtained from base_proof by replacing free occurrences of equation side",
                    ));
                }
                Ok(result_prop.clone())
            }

            ProofStep::LinearArith {
                goal,
                hyps: weighted_hyps,
            } => {
                self.rules_used.insert("LinearArith".to_string());
                self.tc_prop(goal, scope)?;
                self.check_prop_defined_in_hyps(goal, scope, hyps)?;
                self.verify_linear_arith(goal, weighted_hyps, scope, hyps)?;
                Ok(goal.clone())
            }

            ProofStep::ListInduct {
                var,
                elem_ty,
                predicate,
                base,
                head_var,
                tail_var,
                ih_name,
                step,
            } => {
                self.rules_used.insert("ListInduct".to_string());
                self.reg
                    .validate_type(elem_ty)
                    .map_err(|e| self.map_err(e))?;
                let list_ty = VclType::List(Box::new(elem_ty.clone()));

                let mut pred_scope = scope.clone();
                pred_scope.insert(*var, list_ty.clone());
                self.tc_prop(predicate, &pred_scope)?;
                self.check_pred_defined_shadowing(predicate, *var, &pred_scope, hyps)?;

                // Base case: P([])
                let nil_term = VclTerm::ListLit {
                    elem_ty: elem_ty.clone(),
                    items: vec![],
                    origin: None,
                };
                let expected_base =
                    self.subst_prop_checked(predicate, *var, &nil_term, scope, hyps)?;
                let actual_base = self.check_step(base, scope, hyps)?;
                if !props_alpha_eq(&actual_base, &expected_base) {
                    return Err(self
                        .reject("ListInduct base case does not prove predicate on empty list []"));
                }

                // Step case: fresh head_var, tail_var and ih: P(tail_var) |- P(cons(head_var, tail_var))
                if head_var == tail_var {
                    return Err(self.reject("ListInduct head_var and tail_var must be distinct"));
                }
                if scope.contains_key(head_var) || hyps_contain_free_var(hyps, *head_var) {
                    return Err(self.reject(format!(
                        "ListInduct head_var VarId({}) is not fresh",
                        head_var.0
                    )));
                }
                if scope.contains_key(tail_var) || hyps_contain_free_var(hyps, *tail_var) {
                    return Err(self.reject(format!(
                        "ListInduct tail_var VarId({}) is not fresh",
                        tail_var.0
                    )));
                }

                let mut step_scope = scope.clone();
                step_scope.insert(*head_var, elem_ty.clone());
                step_scope.insert(*tail_var, list_ty.clone());

                let ih_prop = self.subst_prop_checked(
                    predicate,
                    *var,
                    &VclTerm::var(*tail_var),
                    &step_scope,
                    hyps,
                )?;
                let cons_term =
                    VclTerm::list_cons(VclTerm::var(*head_var), VclTerm::var(*tail_var));
                let expected_step =
                    self.subst_prop_checked(predicate, *var, &cons_term, &step_scope, hyps)?;

                let mut step_hyps = hyps.clone();
                step_hyps.insert(ih_name.clone(), ih_prop);

                let actual_step = self.check_step(step, &step_scope, &step_hyps)?;
                if !props_alpha_eq(&actual_step, &expected_step) {
                    return Err(self.reject(
                        "ListInduct step case does not prove predicate on cons(head, tail)",
                    ));
                }

                Ok(VclProp::Forall {
                    var: *var,
                    ty: list_ty,
                    body: Box::new(predicate.clone()),
                })
            }

            ProofStep::MapInduct {
                var,
                key_ty,
                val_ty,
                predicate,
                base,
                rest_var,
                key_var,
                val_var,
                fresh_name,
                ih_name,
                step,
            } => {
                self.rules_used.insert("MapInduct".to_string());
                if !is_ordered_map_key_type(key_ty) {
                    return Err(self.reject(format!(
                        "MapInduct key type '{key_ty}' is not an ordered map key type"
                    )));
                }
                self.reg
                    .validate_type(key_ty)
                    .map_err(|e| self.map_err(e))?;
                self.reg
                    .validate_type(val_ty)
                    .map_err(|e| self.map_err(e))?;
                let map_ty = VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()));

                let mut pred_scope = scope.clone();
                pred_scope.insert(*var, map_ty.clone());
                self.tc_prop(predicate, &pred_scope)?;
                self.check_pred_defined_shadowing(predicate, *var, &pred_scope, hyps)?;

                // Base case: P(Map{})
                let empty_map = VclTerm::MapLit {
                    key_ty: key_ty.clone(),
                    val_ty: val_ty.clone(),
                    entries: vec![],
                    origin: None,
                };
                let expected_base =
                    self.subst_prop_checked(predicate, *var, &empty_map, scope, hyps)?;
                let actual_base = self.check_step(base, scope, hyps)?;
                if !props_alpha_eq(&actual_base, &expected_base) {
                    return Err(
                        self.reject("MapInduct base case does not prove predicate on empty Map{}")
                    );
                }

                // Step case freshness checks
                if rest_var == key_var || rest_var == val_var || key_var == val_var {
                    return Err(self.reject(
                        "MapInduct rest_var, key_var, and val_var must be pairwise distinct",
                    ));
                }
                if fresh_name == ih_name {
                    return Err(self.reject("MapInduct fresh_name and ih_name must be distinct"));
                }
                for (label, v) in [
                    ("rest_var", *rest_var),
                    ("key_var", *key_var),
                    ("val_var", *val_var),
                ] {
                    if scope.contains_key(&v) || hyps_contain_free_var(hyps, v) {
                        return Err(
                            self.reject(format!("MapInduct {label} VarId({}) is not fresh", v.0))
                        );
                    }
                }

                let mut step_scope = scope.clone();
                step_scope.insert(*rest_var, map_ty.clone());
                step_scope.insert(*key_var, key_ty.clone());
                step_scope.insert(*val_var, val_ty.clone());

                let fresh_prop = VclProp::Eq(
                    VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(VclTerm::var(*rest_var)),
                            key: Box::new(VclTerm::var(*key_var)),
                        },
                        origin: None,
                    },
                    VclTerm::bool_lit(false),
                );
                let ih_prop = self.subst_prop_checked(
                    predicate,
                    *var,
                    &VclTerm::var(*rest_var),
                    &step_scope,
                    hyps,
                )?;
                let insert_term = VclTerm::Container {
                    op: VclContainerOp::MapSet {
                        map: Box::new(VclTerm::var(*rest_var)),
                        key: Box::new(VclTerm::var(*key_var)),
                        val: Box::new(VclTerm::var(*val_var)),
                    },
                    origin: None,
                };
                let expected_step =
                    self.subst_prop_checked(predicate, *var, &insert_term, &step_scope, hyps)?;

                let mut step_hyps = hyps.clone();
                step_hyps.insert(fresh_name.clone(), fresh_prop);
                step_hyps.insert(ih_name.clone(), ih_prop);

                let actual_step = self.check_step(step, &step_scope, &step_hyps)?;
                if !props_alpha_eq(&actual_step, &expected_step) {
                    return Err(self.reject(
                        "MapInduct step case does not prove predicate on map_set(rest, k, v)",
                    ));
                }

                Ok(VclProp::Forall {
                    var: *var,
                    ty: map_ty,
                    body: Box::new(predicate.clone()),
                })
            }

            ProofStep::CheckedPred(term) => {
                self.rules_used.insert("CheckedPred".to_string());
                let term_ty = self.tc_term(term, scope, "CheckedPred")?;
                let VclType::Checked { pred, .. } = term_ty else {
                    return Err(self.reject(format!(
                        "CheckedPred expects a term of type Checked<T, P>, got {term_ty}"
                    )));
                };
                self.check_term_defined_in_hyps(term, scope, hyps)?;
                Ok(VclProp::BoolTrue(VclTerm::Call {
                    callee: pred,
                    args: vec![VclTerm::CheckedValue {
                        expr: Box::new(term.clone()),
                        origin: None,
                    }],
                    origin: None,
                }))
            }
        }
    }

    fn verify_reduce_rule(
        &self,
        from: &VclTerm,
        to: &VclTerm,
        from_ty: &VclType,
        rule: &ReduceRule,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let check_eq = |expected: &VclTerm, rule_name: &str| -> Result<(), KernelError> {
            if terms_alpha_eq(to, expected) {
                Ok(())
            } else {
                Err(self.reject(format!(
                    "StepReduce({rule_name}) target term does not match reduced result"
                )))
            }
        };

        match rule {
            ReduceRule::LetBeta => match from {
                VclTerm::Let { var, val, body, .. } => {
                    let reduced = self.subst_term_checked(body, *var, val, scope, hyps)?;
                    check_eq(&reduced, "LetBeta")
                }
                _ => Err(self.reject("LetBeta requires a `let` term")),
            },

            ReduceRule::IfTrue => match from {
                VclTerm::If {
                    cond:
                        box_lit_true,
                    then_branch,
                    ..
                } if is_bool_lit(box_lit_true, true) => check_eq(then_branch, "IfTrue"),
                _ => Err(self.reject("IfTrue requires `if true then a else b`")),
            },

            ReduceRule::IfFalse => match from {
                VclTerm::If {
                    cond,
                    else_branch,
                    ..
                } if is_bool_lit(cond, false) => check_eq(else_branch, "IfFalse"),
                _ => Err(self.reject("IfFalse requires `if false then a else b`")),
            },

            ReduceRule::TupleProj => match from {
                VclTerm::TupleProj { tuple, index, .. } => match tuple.as_ref() {
                    VclTerm::TupleLit { items, .. } if *index < items.len() => {
                        check_eq(&items[*index], "TupleProj")
                    }
                    VclTerm::Lit {
                        value: VclValue::Tuple(vs),
                        ..
                    } if *index < vs.len() => check_eq(
                        &VclTerm::Lit {
                            value: vs[*index].clone(),
                            origin: None,
                        },
                        "TupleProj",
                    ),
                    _ => Err(self.reject("TupleProj requires projection on a concrete TupleLit")),
                },
                _ => Err(self.reject("TupleProj requires a TupleProj term")),
            },

            ReduceRule::FieldProj => match from {
                VclTerm::FieldProj {
                    base, field_idx, ..
                } => match base.as_ref() {
                    VclTerm::StructLit { fields, .. } if *field_idx < fields.len() => {
                        check_eq(&fields[*field_idx], "FieldProj")
                    }
                    VclTerm::Lit {
                        value: VclValue::Struct { fields, .. },
                        ..
                    } if *field_idx < fields.len() => check_eq(
                        &VclTerm::Lit {
                            value: fields[*field_idx].clone(),
                            origin: None,
                        },
                        "FieldProj",
                    ),
                    _ => Err(self.reject("FieldProj requires projection on a concrete StructLit")),
                },
                _ => Err(self.reject("FieldProj requires a FieldProj term")),
            },

            ReduceRule::MatchCtor => match from {
                VclTerm::Match {
                    scrutinee, arms, ..
                } => {
                    let first_arm_irrefutable = arms.first().is_some_and(|arm| {
                        arm.guard.is_none()
                            && matches!(arm.pattern, VclPattern::Bind(_) | VclPattern::Wildcard)
                    });
                    if !first_arm_irrefutable && !is_concrete_ctor_term(scrutinee) {
                        return Err(self.reject(
                            "MatchCtor requires scrutinee to be a concrete constructor term",
                        ));
                    }
                    for arm in arms {
                        match match_pattern_symbolic(&arm.pattern, scrutinee) {
                            SymbolicMatch::Disjoint => continue,
                            SymbolicMatch::Unknown => {
                                return Err(self.reject(
                                    "MatchCtor cannot rule out an earlier arm before matching arm",
                                ));
                            }
                            SymbolicMatch::Matched(bindings) => {
                                if arm.guard.is_some() {
                                    return Err(self.reject(
                                        "MatchCtor cannot reduce a guarded match arm",
                                    ));
                                }
                                let reduced = self.subst_term_many_checked(
                                    &arm.body, &bindings, scope, hyps,
                                )?;
                                return check_eq(&reduced, "MatchCtor");
                            }
                        }
                    }
                    Err(self.reject("MatchCtor found no matching arm"))
                }
                _ => Err(self.reject("MatchCtor requires a Match term")),
            },

            ReduceRule::ListConcatNil => match from {
                VclTerm::Container {
                    op: VclContainerOp::ListConcat { lhs, rhs },
                    ..
                } if is_empty_list(lhs) => check_eq(rhs, "ListConcatNil"),
                _ => Err(self.reject("ListConcatNil requires `[] ++ ys`")),
            },

            ReduceRule::ListConcatCons => match from {
                VclTerm::Container {
                    op: VclContainerOp::ListConcat { lhs, rhs },
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(lhs) else {
                        return Err(self.reject("ListConcatCons requires `cons(h, t) ++ ys`"));
                    };
                    let reduced = VclTerm::list_cons(
                        head,
                        VclTerm::Container {
                            op: VclContainerOp::ListConcat {
                                lhs: Box::new(tail),
                                rhs: rhs.clone(),
                            },
                            origin: None,
                        },
                    );
                    check_eq(&reduced, "ListConcatCons")
                }
                _ => Err(self.reject("ListConcatCons requires `cons(h, t) ++ ys`")),
            },

            ReduceRule::ListSumNil => match from {
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt { list },
                    ..
                } if is_empty_list(list) => check_eq(&VclTerm::int_lit(0), "ListSumNil"),
                _ => Err(self.reject("ListSumNil requires `list_sum([])`")),
            },

            ReduceRule::ListSumCons => match from {
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt { list },
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(list) else {
                        return Err(self.reject("ListSumCons requires `list_sum(cons(h, t))`"));
                    };
                    let reduced = VclTerm::Binary {
                        op: VclBinOp::Add,
                        lhs: Box::new(head),
                        rhs: Box::new(VclTerm::Container {
                            op: VclContainerOp::ListSumInt {
                                list: Box::new(tail),
                            },
                            origin: None,
                        }),
                        origin: None,
                    };
                    check_eq(&reduced, "ListSumCons")
                }
                _ => Err(self.reject("ListSumCons requires `list_sum(cons(h, t))`")),
            },

            ReduceRule::ListMapNil => match from {
                VclTerm::ListMap { list, .. } if is_empty_list(list) => {
                    if is_empty_list(to) {
                        Ok(())
                    } else {
                        Err(self.reject("ListMapNil target must be empty list `[]`"))
                    }
                }
                _ => Err(self.reject("ListMapNil requires `list_map([], f, env)`")),
            },

            ReduceRule::ListMapCons => match from {
                VclTerm::ListMap {
                    list,
                    map_def,
                    env_args,
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(list) else {
                        return Err(self.reject("ListMapCons requires `list_map(cons(h, t), f, env)`"));
                    };
                    let mut call_args = env_args.clone();
                    call_args.push(head);
                    let reduced = VclTerm::list_cons(
                        VclTerm::Call {
                            callee: *map_def,
                            args: call_args,
                            origin: None,
                        },
                        VclTerm::ListMap {
                            list: Box::new(tail),
                            map_def: *map_def,
                            env_args: env_args.clone(),
                            origin: None,
                        },
                    );
                    check_eq(&reduced, "ListMapCons")
                }
                _ => Err(self.reject("ListMapCons requires `list_map(cons(h, t), f, env)`")),
            },

            ReduceRule::ListFilterNil => match from {
                VclTerm::ListFilter { list, .. } if is_empty_list(list) => {
                    if is_empty_list(to) {
                        Ok(())
                    } else {
                        Err(self.reject("ListFilterNil target must be empty list `[]`"))
                    }
                }
                _ => Err(self.reject("ListFilterNil requires `list_filter([], f, env)`")),
            },

            ReduceRule::ListFilterCons => match from {
                VclTerm::ListFilter {
                    list,
                    pred_def,
                    env_args,
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(list) else {
                        return Err(self.reject(
                            "ListFilterCons requires `list_filter(cons(h, t), f, env)`",
                        ));
                    };
                    let mut call_args = env_args.clone();
                    call_args.push(head.clone());
                    let tail_filtered = VclTerm::ListFilter {
                        list: Box::new(tail),
                        pred_def: *pred_def,
                        env_args: env_args.clone(),
                        origin: None,
                    };
                    let reduced = VclTerm::If {
                        cond: Box::new(VclTerm::Call {
                            callee: *pred_def,
                            args: call_args,
                            origin: None,
                        }),
                        then_branch: Box::new(VclTerm::list_cons(head, tail_filtered.clone())),
                        else_branch: Box::new(tail_filtered),
                        origin: None,
                    };
                    check_eq(&reduced, "ListFilterCons")
                }
                _ => Err(self.reject("ListFilterCons requires `list_filter(cons(h, t), f, env)`")),
            },

            ReduceRule::ListFoldNil => match from {
                VclTerm::ListFold { coll, init, .. } if is_empty_list(coll) => {
                    check_eq(init, "ListFoldNil")
                }
                _ => Err(self.reject("ListFoldNil requires `list_fold([], init, f, env)`")),
            },

            ReduceRule::ListFoldCons => match from {
                VclTerm::ListFold {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(coll) else {
                        return Err(self.reject(
                            "ListFoldCons requires `list_fold(cons(h, t), init, f, env)`",
                        ));
                    };
                    let mut call_args = env_args.clone();
                    call_args.push((**init).clone());
                    call_args.push(head);
                    let reduced = VclTerm::ListFold {
                        coll: Box::new(tail),
                        init: Box::new(VclTerm::Call {
                            callee: *step_def,
                            args: call_args,
                            origin: None,
                        }),
                        step_def: *step_def,
                        env_args: env_args.clone(),
                        origin: None,
                    };
                    check_eq(&reduced, "ListFoldCons")
                }
                _ => Err(self.reject("ListFoldCons requires `list_fold(cons(h, t), init, f, env)`")),
            },

            ReduceRule::FoldUntilNil => match from {
                VclTerm::FoldUntil { coll, init, .. } if is_empty_list(coll) => {
                    let VclType::Step { ret_ty, state_ty } = from_ty else {
                        return Err(self.reject("FoldUntilNil expects Step return type"));
                    };
                    let reduced = VclTerm::StepContinue {
                        ret_ty: (**ret_ty).clone(),
                        state_ty: (**state_ty).clone(),
                        state: init.clone(),
                        origin: None,
                    };
                    check_eq(&reduced, "FoldUntilNil")
                }
                _ => Err(self.reject("FoldUntilNil requires `fold_until([], st, step, env)`")),
            },

            ReduceRule::FoldUntilCons => match from {
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    let Some((head, tail)) = as_list_cons(coll) else {
                        return Err(self.reject(
                            "FoldUntilCons requires `fold_until(cons(h, t), st, step, env)`",
                        ));
                    };
                    let VclType::Step { ret_ty, state_ty } = from_ty else {
                        return Err(self.reject("FoldUntilCons expects Step return type"));
                    };
                    let mut used = BTreeSet::new();
                    collect_context_vars(scope, hyps, &mut used);
                    collect_all_vars_term(from, &mut used);
                    collect_all_vars_term(to, &mut used);
                    let mut alloc = FreshVarAllocator::new(used);
                    let r_var = alloc.alloc().map_err(|e| self.map_err(e))?;
                    let s2_var = alloc.alloc().map_err(|e| self.map_err(e))?;

                    let mut call_args = env_args.clone();
                    call_args.push((**init).clone());
                    call_args.push(head);
                    let scrut = Box::new(VclTerm::Call {
                        callee: *step_def,
                        args: call_args,
                        origin: None,
                    });
                    let ret_arm = VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_var))),
                        guard: None,
                        body: VclTerm::StepReturn {
                            ret_ty: (**ret_ty).clone(),
                            state_ty: (**state_ty).clone(),
                            value: Box::new(VclTerm::var(r_var)),
                            origin: None,
                        },
                    };
                    let cont_arm = VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(s2_var))),
                        guard: None,
                        body: VclTerm::FoldUntil {
                            coll: Box::new(tail),
                            init: Box::new(VclTerm::var(s2_var)),
                            step_def: *step_def,
                            env_args: env_args.clone(),
                            origin: None,
                        },
                    };

                    let reduced_ret_first = VclTerm::Match {
                        scrutinee: scrut.clone(),
                        arms: vec![ret_arm.clone(), cont_arm.clone()],
                        origin: None,
                    };
                    let reduced_cont_first = VclTerm::Match {
                        scrutinee: scrut,
                        arms: vec![cont_arm, ret_arm],
                        origin: None,
                    };
                    if terms_alpha_eq(to, &reduced_ret_first)
                        || terms_alpha_eq(to, &reduced_cont_first)
                    {
                        Ok(())
                    } else {
                        Err(self.reject(
                            "StepReduce(FoldUntilCons) target does not match reduced fold_until match",
                        ))
                    }
                }
                _ => Err(self.reject(
                    "FoldUntilCons requires `fold_until(cons(h, t), st, step, env)`",
                )),
            },

            ReduceRule::MapContainsEmpty => match from {
                VclTerm::Container {
                    op: VclContainerOp::MapContains { map, .. },
                    ..
                } if is_empty_map(map) => check_eq(&VclTerm::bool_lit(false), "MapContainsEmpty"),
                _ => Err(self.reject("MapContainsEmpty requires `map_contains(Map{}, k)`")),
            },

            ReduceRule::MapContainsInsert => match from {
                VclTerm::Container {
                    op:
                        VclContainerOp::MapContains {
                            map,
                            key: query_key,
                        },
                    ..
                } => match map.as_ref() {
                    VclTerm::Container {
                        op:
                            VclContainerOp::MapSet {
                                map: rest,
                                key: k0,
                                ..
                            },
                        ..
                    } => {
                        let reduced_lr = VclTerm::If {
                            cond: Box::new(VclTerm::Binary {
                                op: VclBinOp::Eq,
                                lhs: query_key.clone(),
                                rhs: k0.clone(),
                                origin: None,
                            }),
                            then_branch: Box::new(VclTerm::bool_lit(true)),
                            else_branch: Box::new(VclTerm::Container {
                                op: VclContainerOp::MapContains {
                                    map: rest.clone(),
                                    key: query_key.clone(),
                                },
                                origin: None,
                            }),
                            origin: None,
                        };
                        let reduced_rl = VclTerm::If {
                            cond: Box::new(VclTerm::Binary {
                                op: VclBinOp::Eq,
                                lhs: k0.clone(),
                                rhs: query_key.clone(),
                                origin: None,
                            }),
                            then_branch: Box::new(VclTerm::bool_lit(true)),
                            else_branch: Box::new(VclTerm::Container {
                                op: VclContainerOp::MapContains {
                                    map: rest.clone(),
                                    key: query_key.clone(),
                                },
                                origin: None,
                            }),
                            origin: None,
                        };
                        if terms_alpha_eq(to, &reduced_lr) || terms_alpha_eq(to, &reduced_rl) {
                            Ok(())
                        } else {
                            Err(self.reject(
                                "StepReduce(MapContainsInsert) target does not match reduced if-expression",
                            ))
                        }
                    }
                    _ => Err(self.reject(
                        "MapContainsInsert requires `map_contains(map_set(m, k0, v0), k)`",
                    )),
                },
                _ => Err(self.reject(
                    "MapContainsInsert requires `map_contains(map_set(m, k0, v0), k)`",
                )),
            },

            ReduceRule::MapValuesEmpty => match from {
                VclTerm::Container {
                    op: VclContainerOp::MapValues { map },
                    ..
                } if is_empty_map(map) => {
                    if is_empty_list(to) {
                        Ok(())
                    } else {
                        Err(self.reject("MapValuesEmpty target must be empty list `[]`"))
                    }
                }
                _ => Err(self.reject("MapValuesEmpty requires `map_values(Map{})`")),
            },

            ReduceRule::MapMapValuesEmpty => match from {
                VclTerm::MapMapValues { map, .. } if is_empty_map(map) => {
                    if is_empty_map(to) {
                        Ok(())
                    } else {
                        Err(self.reject("MapMapValuesEmpty target must be empty map `Map{}`"))
                    }
                }
                _ => Err(self.reject(
                    "MapMapValuesEmpty requires `map_map_values(Map{}, f, env)`",
                )),
            },

            ReduceRule::MapSumInsertFresh { fresh_hyp } => match from {
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt { list },
                    ..
                } => match list.as_ref() {
                    VclTerm::Container {
                        op: VclContainerOp::MapValues { map },
                        ..
                    } => match map.as_ref() {
                        VclTerm::Container {
                            op:
                                VclContainerOp::MapSet {
                                    map: rest,
                                    key: k,
                                    val: v,
                                },
                            ..
                        } => {
                            let hyp_prop = hyps.get(fresh_hyp).ok_or_else(|| {
                                self.reject(format!(
                                    "MapSumInsertFresh references unknown hypothesis '{fresh_hyp}'"
                                ))
                            })?;
                            if !prop_proves_map_absent(hyp_prop, rest, k) {
                                return Err(self.reject(format!(
                                    "MapSumInsertFresh hypothesis '{fresh_hyp}' does not prove `map_contains(rest, k) == false`"
                                )));
                            }
                            let reduced = VclTerm::Binary {
                                op: VclBinOp::Add,
                                lhs: v.clone(),
                                rhs: Box::new(VclTerm::Container {
                                    op: VclContainerOp::ListSumInt {
                                        list: Box::new(VclTerm::Container {
                                            op: VclContainerOp::MapValues { map: rest.clone() },
                                            origin: None,
                                        }),
                                    },
                                    origin: None,
                                }),
                                origin: None,
                            };
                            check_eq(&reduced, "MapSumInsertFresh")
                        }
                        _ => Err(self.reject(
                            "MapSumInsertFresh requires `list_sum(map_values(map_set(rest, k, v)))`",
                        )),
                    },
                    _ => Err(self.reject(
                        "MapSumInsertFresh requires `list_sum(map_values(map_set(rest, k, v)))`",
                    )),
                },
                _ => Err(self.reject(
                    "MapSumInsertFresh requires `list_sum(map_values(map_set(rest, k, v)))`",
                )),
            },

            ReduceRule::MapMapValuesInsert => match from {
                VclTerm::MapMapValues {
                    map,
                    map_def,
                    env_args,
                    ..
                } => match map.as_ref() {
                    VclTerm::Container {
                        op:
                            VclContainerOp::MapSet {
                                map: rest,
                                key: k,
                                val: v,
                            },
                        ..
                    } => {
                        let mut call_args = env_args.clone();
                        call_args.push((**k).clone());
                        call_args.push((**v).clone());
                        let reduced = VclTerm::Container {
                            op: VclContainerOp::MapSet {
                                map: Box::new(VclTerm::MapMapValues {
                                    map: rest.clone(),
                                    map_def: *map_def,
                                    env_args: env_args.clone(),
                                    origin: None,
                                }),
                                key: k.clone(),
                                val: Box::new(VclTerm::Call {
                                    callee: *map_def,
                                    args: call_args,
                                    origin: None,
                                }),
                            },
                            origin: None,
                        };
                        check_eq(&reduced, "MapMapValuesInsert")
                    }
                    _ => Err(self.reject(
                        "MapMapValuesInsert requires `map_map_values(map_set(rest, k, v), f, env)`",
                    )),
                },
                _ => Err(self.reject(
                    "MapMapValuesInsert requires `map_map_values(map_set(rest, k, v), f, env)`",
                )),
            },

            ReduceRule::MapContainsMapValues => match from {
                VclTerm::Container {
                    op: VclContainerOp::MapContains { map, key: q },
                    ..
                } => match map.as_ref() {
                    VclTerm::MapMapValues { map: inner_m, .. } => {
                        let reduced = VclTerm::Container {
                            op: VclContainerOp::MapContains {
                                map: inner_m.clone(),
                                key: q.clone(),
                            },
                            origin: None,
                        };
                        check_eq(&reduced, "MapContainsMapValues")
                    }
                    _ => Err(self.reject(
                        "MapContainsMapValues requires `map_contains(map_map_values(m, f, env), q)`",
                    )),
                },
                _ => Err(self.reject(
                    "MapContainsMapValues requires `map_contains(map_map_values(m, f, env), q)`",
                )),
            },

            ReduceRule::BoolNotTrue => match from {
                VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr,
                    ..
                } if is_bool_lit(expr, true) => check_eq(&VclTerm::bool_lit(false), "BoolNotTrue"),
                _ => Err(self.reject("BoolNotTrue requires `!true`")),
            },

            ReduceRule::BoolNotFalse => match from {
                VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr,
                    ..
                } if is_bool_lit(expr, false) => check_eq(&VclTerm::bool_lit(true), "BoolNotFalse"),
                _ => Err(self.reject("BoolNotFalse requires `!false`")),
            },

            ReduceRule::BoolEqRefl => match from {
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs,
                    rhs,
                    ..
                } if terms_alpha_eq(lhs, rhs) => check_eq(&VclTerm::bool_lit(true), "BoolEqRefl"),
                _ => Err(self.reject("BoolEqRefl requires `(x == x)`")),
            },

            ReduceRule::CheckedValueFromProved => match from {
                VclTerm::CheckedValue { expr, .. } => match expr.as_ref() {
                    VclTerm::CheckedFromProved { expr: inner, .. } => {
                        check_eq(inner, "CheckedValueFromProved")
                    }
                    _ => Err(self.reject(
                        "CheckedValueFromProved requires `checked_value(checked_from_proved(e))`",
                    )),
                },
                _ => Err(self.reject("CheckedValueFromProved requires a `CheckedValue` term")),
            },
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_match_split_pattern(
        &self,
        pat: &VclPattern,
        scrut_ty: &VclType,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        arm_bindings: &mut BTreeMap<VarId, VclType>,
        arm_local_vars: &mut BTreeSet<VarId>,
        alloc: &mut FreshVarAllocator,
    ) -> Result<(usize, VclTerm), KernelError> {
        match (scrut_ty, pat) {
            (VclType::Bool, VclPattern::Lit(VclValue::Bool(b))) => {
                let key = usize::from(*b);
                Ok((key, VclTerm::bool_lit(*b)))
            }
            (VclType::Option(elem_ty), VclPattern::OptionNone) => Ok((
                0,
                VclTerm::NoneLit {
                    elem_ty: (**elem_ty).clone(),
                    origin: None,
                },
            )),
            (VclType::Option(elem_ty), VclPattern::OptionSome(inner)) => {
                let inner_term = self.extract_irrefutable_subpat(
                    inner,
                    elem_ty,
                    scope,
                    hyps,
                    arm_bindings,
                    arm_local_vars,
                    alloc,
                )?;
                Ok((
                    1,
                    VclTerm::SomeLit {
                        elem_ty: (**elem_ty).clone(),
                        value: Box::new(inner_term),
                        origin: None,
                    },
                ))
            }
            (VclType::Step { ret_ty, state_ty }, VclPattern::StepContinue(inner)) => {
                let inner_term = self.extract_irrefutable_subpat(
                    inner,
                    state_ty,
                    scope,
                    hyps,
                    arm_bindings,
                    arm_local_vars,
                    alloc,
                )?;
                Ok((
                    0,
                    VclTerm::StepContinue {
                        ret_ty: (**ret_ty).clone(),
                        state_ty: (**state_ty).clone(),
                        state: Box::new(inner_term),
                        origin: None,
                    },
                ))
            }
            (VclType::Step { ret_ty, state_ty }, VclPattern::StepReturn(inner)) => {
                let inner_term = self.extract_irrefutable_subpat(
                    inner,
                    ret_ty,
                    scope,
                    hyps,
                    arm_bindings,
                    arm_local_vars,
                    alloc,
                )?;
                Ok((
                    1,
                    VclTerm::StepReturn {
                        ret_ty: (**ret_ty).clone(),
                        state_ty: (**state_ty).clone(),
                        value: Box::new(inner_term),
                        origin: None,
                    },
                ))
            }
            (
                VclType::Enum(eid),
                VclPattern::EnumVariant {
                    enum_id,
                    variant_idx,
                    payload,
                },
            ) => {
                if enum_id != eid {
                    return Err(self.reject(format!(
                        "MatchSplit arm enum mismatch: expected Enum#{}, got Enum#{}",
                        eid.0, enum_id.0
                    )));
                }
                let edecl = self
                    .reg
                    .enums
                    .get(eid)
                    .ok_or_else(|| self.reject(format!("unknown Enum#{}", eid.0)))?;
                let Some((vname, expected_pty)) = edecl.variants.get(*variant_idx) else {
                    return Err(self.reject(format!(
                        "MatchSplit variant index {variant_idx} out of bounds for '{}'",
                        edecl.name
                    )));
                };
                let ctor_payload = match (expected_pty, payload) {
                    (None, None) => None,
                    (Some(pty), Some(inner)) => {
                        let inner_term = self.extract_irrefutable_subpat(
                            inner,
                            pty,
                            scope,
                            hyps,
                            arm_bindings,
                            arm_local_vars,
                            alloc,
                        )?;
                        Some(Box::new(inner_term))
                    }
                    _ => {
                        return Err(self.reject(format!(
                            "MatchSplit payload arity mismatch for '{}::{}'",
                            edecl.name, vname
                        )));
                    }
                };
                Ok((
                    *variant_idx,
                    VclTerm::EnumLit {
                        id: *eid,
                        variant_idx: *variant_idx,
                        payload: ctor_payload,
                        origin: None,
                    },
                ))
            }
            _ => Err(self.reject(format!(
                "MatchSplit arm pattern must be a constructor pattern for {scrut_ty}"
            ))),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn extract_irrefutable_subpat(
        &self,
        pat: &VclPattern,
        expected_ty: &VclType,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        arm_bindings: &mut BTreeMap<VarId, VclType>,
        arm_local_vars: &mut BTreeSet<VarId>,
        alloc: &mut FreshVarAllocator,
    ) -> Result<VclTerm, KernelError> {
        match pat {
            VclPattern::Bind(vid) => {
                if scope.contains_key(vid) || hyps_contain_free_var(hyps, *vid) {
                    return Err(self.reject(format!(
                        "MatchSplit pattern variable VarId({}) is not fresh",
                        vid.0
                    )));
                }
                if !arm_local_vars.insert(*vid) {
                    return Err(self.reject(format!(
                        "MatchSplit duplicate pattern variable VarId({})",
                        vid.0
                    )));
                }
                arm_bindings.insert(*vid, expected_ty.clone());
                Ok(VclTerm::var(*vid))
            }
            VclPattern::Wildcard => {
                if *expected_ty == VclType::Unit {
                    Ok(VclTerm::unit_lit())
                } else {
                    let fresh = alloc.alloc().map_err(|e| self.map_err(e))?;
                    arm_local_vars.insert(fresh);
                    arm_bindings.insert(fresh, expected_ty.clone());
                    Ok(VclTerm::var(fresh))
                }
            }
            VclPattern::Lit(VclValue::Unit) if *expected_ty == VclType::Unit => {
                Ok(VclTerm::unit_lit())
            }
            VclPattern::Tuple(subpats) => {
                let VclType::Tuple(elem_tys) = expected_ty else {
                    return Err(self.reject(format!(
                        "MatchSplit tuple subpattern does not match type {expected_ty}"
                    )));
                };
                if subpats.len() != elem_tys.len() {
                    return Err(self.reject("MatchSplit tuple subpattern arity mismatch"));
                }
                let mut items = Vec::with_capacity(subpats.len());
                for (sp, ety) in subpats.iter().zip(elem_tys) {
                    items.push(self.extract_irrefutable_subpat(
                        sp,
                        ety,
                        scope,
                        hyps,
                        arm_bindings,
                        arm_local_vars,
                        alloc,
                    )?);
                }
                Ok(VclTerm::TupleLit {
                    items,
                    origin: None,
                })
            }
            _ => Err(self.reject(
                "MatchSplit constructor payload pattern must be irrefutable (Bind, Wildcard, Unit, or Tuple thereof)",
            )),
        }
    }

    fn verify_linear_arith(
        &self,
        goal: &VclProp,
        weighted_hyps: &[(String, BigInt)],
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<(), KernelError> {
        let mut extracted_hyps: Vec<(LinearConstraint, &BigInt)> =
            Vec::with_capacity(weighted_hyps.len());
        for (hyp_name, weight) in weighted_hyps {
            let hyp_prop = hyps.get(hyp_name).ok_or_else(|| {
                self.reject(format!("LinearArith unknown hypothesis '{hyp_name}'"))
            })?;
            let constraint = self
                .extract_linear_constraint(hyp_prop, scope)
                .ok_or_else(|| {
                    self.reject(format!(
                        "LinearArith hypothesis '{hyp_name}' is not a linear Int equality or inequality"
                    ))
                })?;
            extracted_hyps.push((constraint, weight));
        }

        let goal_constraint = self.extract_linear_constraint(goal, scope);

        let mut atom_ids: BTreeMap<&[u8], u64> = BTreeMap::new();
        let mut next_atom_id = 0u64;

        let core_hyps: Vec<self_linear_arith::WeightedConstraint> = extracted_hyps
            .iter()
            .map(|(c, weight)| {
                let constraint = match c {
                    LinearConstraint::EqZero(form) => self_linear_arith::LinearConstraint::EqZero(
                        intern_affine_form(form, &mut atom_ids, &mut next_atom_id),
                    ),
                    LinearConstraint::GeZero(form) => self_linear_arith::LinearConstraint::GeZero(
                        intern_affine_form(form, &mut atom_ids, &mut next_atom_id),
                    ),
                };
                self_linear_arith::WeightedConstraint {
                    constraint,
                    weight: (*weight).clone(),
                }
            })
            .collect();

        let core_goal = goal_constraint.as_ref().map(|c| match c {
            LinearConstraint::EqZero(form) => self_linear_arith::LinearConstraint::EqZero(
                intern_affine_form(form, &mut atom_ids, &mut next_atom_id),
            ),
            LinearConstraint::GeZero(form) => self_linear_arith::LinearConstraint::GeZero(
                intern_affine_form(form, &mut atom_ids, &mut next_atom_id),
            ),
        });

        match self_linear_arith::check_farkas_cert(&core_hyps, &core_goal) {
            self_linear_arith::FarkasVerdict::Valid => Ok(()),
            self_linear_arith::FarkasVerdict::NegativeWeightOnInequality => {
                Err(self.reject("LinearArith negative weight on inequality hypothesis"))
            }
            self_linear_arith::FarkasVerdict::NonLinearGoal => {
                Err(self.reject("LinearArith goal is not a linear Int equality or inequality"))
            }
            self_linear_arith::FarkasVerdict::InequalityUsedForEqualityGoal => {
                Err(self.reject("LinearArith equality goal cannot use inequality hypotheses"))
            }
            self_linear_arith::FarkasVerdict::NonZeroResidual => {
                Err(self.reject("LinearArith residual check failed"))
            }
        }
    }

    fn extract_int_le_pair(
        &self,
        prop: &VclProp,
        scope: &BTreeMap<VarId, VclType>,
    ) -> Option<(VclTerm, VclTerm)> {
        let (inner_term, truth_val) = unwrap_bool_prop(prop)?;
        let VclTerm::Binary { op, lhs, rhs, .. } = inner_term else {
            return None;
        };
        if self.tc_term(&lhs, scope, "IntAntisym lhs").ok()? != VclType::Int
            || self.tc_term(&rhs, scope, "IntAntisym rhs").ok()? != VclType::Int
        {
            return None;
        }
        match (op, truth_val) {
            (VclBinOp::Le, true) | (VclBinOp::Gt, false) => Some((*lhs, *rhs)),
            (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => Some((*rhs, *lhs)),
            _ => None,
        }
    }

    fn extract_linear_constraint(
        &self,
        prop: &VclProp,
        scope: &BTreeMap<VarId, VclType>,
    ) -> Option<LinearConstraint> {
        if let VclProp::Eq(lhs, rhs) = prop
            && let Ok(VclType::Int) = self.tc_term(lhs, scope, "LinearArith Eq lhs")
            && let Ok(VclType::Int) = self.tc_term(rhs, scope, "LinearArith Eq rhs")
        {
            let mut form = self.affine_of_int_term(lhs);
            let rhs_form = self.affine_of_int_term(rhs);
            form.add_scaled(&rhs_form, &BigInt::from(-1));
            return Some(LinearConstraint::EqZero(form));
        }

        let (inner_term, truth_val) = unwrap_bool_prop(prop)?;
        let VclTerm::Binary { op, lhs, rhs, .. } = inner_term else {
            return None;
        };
        if self.tc_term(&lhs, scope, "LinearArith cmp lhs").ok()? != VclType::Int
            || self.tc_term(&rhs, scope, "LinearArith cmp rhs").ok()? != VclType::Int
        {
            return None;
        }

        let a = self.affine_of_int_term(&lhs);
        let b = self.affine_of_int_term(&rhs);

        match (op, truth_val) {
            (VclBinOp::Eq, true) | (VclBinOp::Ne, false) => {
                let mut f = a;
                f.add_scaled(&b, &BigInt::from(-1));
                Some(LinearConstraint::EqZero(f))
            }
            (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => {
                let mut f = a;
                f.add_scaled(&b, &BigInt::from(-1));
                Some(LinearConstraint::GeZero(f))
            }
            (VclBinOp::Gt, true) | (VclBinOp::Le, false) => {
                let mut f = a;
                f.add_scaled(&b, &BigInt::from(-1));
                f.constant -= BigInt::from(1);
                Some(LinearConstraint::GeZero(f))
            }
            (VclBinOp::Le, true) | (VclBinOp::Gt, false) => {
                let mut f = b;
                f.add_scaled(&a, &BigInt::from(-1));
                Some(LinearConstraint::GeZero(f))
            }
            (VclBinOp::Lt, true) | (VclBinOp::Ge, false) => {
                let mut f = b;
                f.add_scaled(&a, &BigInt::from(-1));
                f.constant -= BigInt::from(1);
                Some(LinearConstraint::GeZero(f))
            }
            _ => None,
        }
    }

    fn affine_of_int_term(&self, term: &VclTerm) -> AffineForm {
        match term {
            VclTerm::Lit {
                value: VclValue::Int(n),
                ..
            } => AffineForm {
                coeffs: BTreeMap::new(),
                constant: n.clone(),
            },
            VclTerm::Unary {
                op: VclUnaryOp::Neg,
                expr,
                ..
            } => {
                let inner = self.affine_of_int_term(expr);
                let mut out = AffineForm::default();
                out.add_scaled(&inner, &BigInt::from(-1));
                out
            }
            VclTerm::Binary {
                op: VclBinOp::Add,
                lhs,
                rhs,
                ..
            } => {
                let mut out = self.affine_of_int_term(lhs);
                let r = self.affine_of_int_term(rhs);
                out.add_scaled(&r, &BigInt::from(1));
                out
            }
            VclTerm::Binary {
                op: VclBinOp::Sub,
                lhs,
                rhs,
                ..
            } => {
                let mut out = self.affine_of_int_term(lhs);
                let r = self.affine_of_int_term(rhs);
                out.add_scaled(&r, &BigInt::from(-1));
                out
            }
            VclTerm::Binary {
                op: VclBinOp::Mul,
                lhs,
                rhs,
                ..
            } => {
                let al = self.affine_of_int_term(lhs);
                let ar = self.affine_of_int_term(rhs);
                if al.coeffs.is_empty() {
                    let mut out = AffineForm::default();
                    out.add_scaled(&ar, &al.constant);
                    out
                } else if ar.coeffs.is_empty() {
                    let mut out = AffineForm::default();
                    out.add_scaled(&al, &ar.constant);
                    out
                } else {
                    AffineForm::atom(canonical_term_key(term))
                }
            }
            other => AffineForm::atom(canonical_term_key(other)),
        }
    }
}

/// Close a theorem statement over its declared universally quantified parameters in order.
pub fn close_theorem_prop(params: &[(VarId, String, VclType)], statement: &VclProp) -> VclProp {
    let mut prop = statement.clone();
    for (vid, _, ty) in params.iter().rev() {
        prop = VclProp::Forall {
            var: *vid,
            ty: ty.clone(),
            body: Box::new(prop),
        };
    }
    prop
}

fn admitted_to_vcl_env(env: &AdmittedEnv) -> VclEnv {
    VclEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: env.structs.values().cloned().collect(),
        enums: env.enums.values().cloned().collect(),
        defs: env.defs.values().map(|a| a.def.clone()).collect(),
    }
}

/// Independently verify all helper definitions, lemmas, and theorems in `proof_mod`
/// without any contract-law obligations (every verified theorem is issued as `UserTheorem`).
pub fn check_proof(
    env: &AdmittedEnv,
    proof_mod: &ProofModule,
    max_eval_steps: u64,
) -> Result<Vec<UniversalCertificate>, KernelError> {
    check_proof_against_obligations(env, &[], proof_mod, max_eval_steps)
}

/// Independently verify all helper definitions, lemmas, and theorems in `proof_mod`
/// against independently generated source `obligations`, emitting one `UniversalCertificate`
/// per verified theorem bound to the original `env`.
pub fn check_proof_against_obligations(
    env: &AdmittedEnv,
    obligations: &[ProofObligation],
    proof_mod: &ProofModule,
    max_eval_steps: u64,
) -> Result<Vec<UniversalCertificate>, KernelError> {
    check_proof_against_obligations_with_source(env, obligations, proof_mod, max_eval_steps, "vpf")
}

/// Like [`check_proof_against_obligations`], tagging emitted certificates with an explicit
/// `proof_source` label (e.g. `"vpf"` or `"alethe-reconstructed"`). Every step is still
/// independently verified by the kernel with identical soundness rules.
pub fn check_proof_against_obligations_with_source(
    env: &AdmittedEnv,
    obligations: &[ProofObligation],
    proof_mod: &ProofModule,
    max_eval_steps: u64,
    proof_source: &str,
) -> Result<Vec<UniversalCertificate>, KernelError> {
    // 0. Validate every obligation strictly in the original program `env`
    //    (closed, well-typed, well-defined, non-duplicate, non-ambiguous, no helper_defs).
    let base_pretty_env = admitted_to_vcl_env(env);
    let empty_lemmas = BTreeMap::new();
    let mut seen_ob_ids = BTreeSet::new();
    let mut seen_ob_display_ids = BTreeSet::new();
    let mut seen_ob_short_keys = BTreeSet::new();
    let mut validated_obligations: Vec<(&ProofObligation, String)> =
        Vec::with_capacity(obligations.len());

    for ob in obligations {
        let ob_label = ob.id.display_id();
        if ob.id.property_kind == PropertyKind::UserTheorem {
            return Err(KernelError::ProofRejected {
                theorem: ob_label,
                reason: format!(
                    "ProofObligation must be a source obligation kind (ContractLaw, ContractEnsures, AdapterOk, CheckerSoundness, or CheckedConstruct), got {}",
                    ob.id.property_kind
                ),
            });
        }
        if !seen_ob_ids.insert(&ob.id) {
            return Err(KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!("duplicate ProofObligation '{ob_label}'"),
            });
        }
        if !seen_ob_display_ids.insert(ob_label.clone()) {
            return Err(KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!("ambiguous ProofObligation display id '{ob_label}'"),
            });
        }
        let short_key = (ob.target_def, ob.id.theorem_key());
        if !seen_ob_short_keys.insert(short_key) {
            return Err(KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!(
                    "ambiguous ProofObligation theorem key '{}' for DefId({})",
                    ob.id.theorem_key(),
                    ob.target_def.0
                ),
            });
        }
        let target_adef = env
            .get(ob.target_def)
            .ok_or_else(|| KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!(
                    "ProofObligation target DefId({}) does not exist in admitted environment",
                    ob.target_def.0
                ),
            })?;
        if target_adef.def.name != ob.id.target_name {
            return Err(KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!(
                    "ProofObligation target name '{}' does not match DefId({}) name '{}'",
                    ob.id.target_name, ob.target_def.0, target_adef.def.name
                ),
            });
        }
        if target_adef.def.version != ob.id.target_version {
            return Err(KernelError::ProofRejected {
                theorem: ob_label.clone(),
                reason: format!(
                    "ProofObligation target version {:?} does not match DefId({}) version {:?}",
                    ob.id.target_version, ob.target_def.0, target_adef.def.version
                ),
            });
        }

        let ob_checker = ProofChecker {
            extended_env: env,
            reg: TypeRegistry::from_admitted(env),
            verified_lemmas: &empty_lemmas,
            theorem_name: &ob_label,
            max_eval_steps,
            rules_used: BTreeSet::new(),
        };
        let empty_scope = BTreeMap::new();
        ob_checker.tc_prop(&ob.goal, &empty_scope)?;
        ob_checker.check_prop_defined(&ob.goal, &empty_scope, &PathFacts::default())?;

        let ob_digest = compute_obligation_digest(env, ob);
        validated_obligations.push((ob, ob_digest));
    }

    // 1. Conservative definitional extension check for helper_defs.
    let owned_extended: Option<AdmittedEnv> = if proof_mod.helper_defs.is_empty() {
        None
    } else {
        let mut all_defs: Vec<VclDef> = env.defs.values().map(|a| a.def.clone()).collect();
        for helper in &proof_mod.helper_defs {
            if env.defs.contains_key(&helper.id) {
                return Err(KernelError::ProofRejected {
                    theorem: proof_mod.module_name.clone(),
                    reason: format!(
                        "helper definition '{}' collides with existing program DefId({})",
                        helper.name, helper.id.0
                    ),
                });
            }
            all_defs.push(helper.clone());
        }
        let extended_raw = VclEnv {
            source_policy_digest: env.source_policy_digest.clone(),
            structs: env.structs.values().cloned().collect(),
            enums: env.enums.values().cloned().collect(),
            defs: all_defs,
        };
        let admitted_ext = admit_env(&extended_raw).map_err(|e| KernelError::ProofRejected {
            theorem: proof_mod.module_name.clone(),
            reason: format!("helper definition admission failed: {e}"),
        })?;
        Some(admitted_ext)
    };

    let extended_env = owned_extended.as_ref().unwrap_or(env);
    let ext_pretty_env = if owned_extended.is_some() {
        admitted_to_vcl_env(extended_env)
    } else {
        base_pretty_env.clone()
    };
    let proof_digest = compute_proof_digest(proof_mod);

    // 2. Verify lemmas strictly in declaration order (no forward or cyclic references).
    let mut verified_lemmas: BTreeMap<String, VerifiedLemma> = BTreeMap::new();
    for lemma in &proof_mod.lemmas {
        if verified_lemmas.contains_key(&lemma.name) {
            return Err(KernelError::ProofRejected {
                theorem: lemma.name.clone(),
                reason: format!("duplicate lemma name '{}'", lemma.name),
            });
        }

        let mut checker = ProofChecker {
            extended_env,
            reg: TypeRegistry::from_admitted(extended_env),
            verified_lemmas: &verified_lemmas,
            theorem_name: &lemma.name,
            max_eval_steps,
            rules_used: BTreeSet::new(),
        };

        let mut scope = BTreeMap::new();
        for (vid, pname, ty) in &lemma.params {
            checker
                .reg
                .validate_type(ty)
                .map_err(|e| checker.map_err(e))?;
            if scope.insert(*vid, ty.clone()).is_some() {
                return Err(
                    checker.reject(format!("duplicate parameter '{pname}' VarId({})", vid.0))
                );
            }
        }

        checker.tc_prop(&lemma.statement, &scope)?;
        checker.check_prop_defined(&lemma.statement, &scope, &PathFacts::default())?;
        let derived = checker.check_step(&lemma.proof, &scope, &BTreeMap::new())?;
        if !props_alpha_eq(&derived, &lemma.statement) {
            return Err(checker.reject(format!(
                "lemma '{}' proof conclusion does not match declared statement",
                lemma.name
            )));
        }

        verified_lemmas.insert(
            lemma.name.clone(),
            VerifiedLemma {
                params: lemma.params.clone(),
                statement: lemma.statement.clone(),
                rules_used: checker.rules_used,
            },
        );
    }

    // 3. Verify each theorem and emit UniversalCertificate bound to original `env`.
    let mut seen_theorems = BTreeSet::new();
    let mut certs = Vec::with_capacity(proof_mod.theorems.len());

    for thm in &proof_mod.theorems {
        if !seen_theorems.insert(thm.theorem_id.clone()) {
            return Err(KernelError::ProofRejected {
                theorem: thm.theorem_id.clone(),
                reason: format!("duplicate theorem_id '{}'", thm.theorem_id),
            });
        }

        let target_adef = env
            .get(thm.target_def)
            .ok_or_else(|| KernelError::ProofRejected {
                theorem: thm.theorem_id.clone(),
                reason: format!(
                    "unknown target definition DefId({}) in program environment",
                    thm.target_def.0
                ),
            })?;

        if let Some(expected_digest) = &thm.expected_target_digest
            && &target_adef.digest != expected_digest
        {
            return Err(KernelError::GoalBindingMismatch {
                reason: format!(
                    "theorem '{}' target '{}' digest '{}' does not match expected '{}'",
                    thm.theorem_id, target_adef.def.name, target_adef.digest, expected_digest
                ),
            });
        }

        let mut checker = ProofChecker {
            extended_env,
            reg: TypeRegistry::from_admitted(extended_env),
            verified_lemmas: &verified_lemmas,
            theorem_name: &thm.theorem_id,
            max_eval_steps,
            rules_used: BTreeSet::new(),
        };

        let mut scope = BTreeMap::new();
        let mut var_names = BTreeMap::new();
        for (vid, pname, ty) in &thm.params {
            checker
                .reg
                .validate_type(ty)
                .map_err(|e| checker.map_err(e))?;
            if scope.insert(*vid, ty.clone()).is_some() {
                return Err(
                    checker.reject(format!("duplicate parameter '{pname}' VarId({})", vid.0))
                );
            }
            var_names.insert(*vid, pname.clone());
        }

        checker.tc_prop(&thm.statement, &scope)?;
        checker.check_prop_defined(&thm.statement, &scope, &PathFacts::default())?;
        let derived = checker.check_step(&thm.proof, &scope, &BTreeMap::new())?;
        if !props_alpha_eq(&derived, &thm.statement) {
            return Err(checker.reject(format!(
                "theorem '{}' proof conclusion does not match declared statement",
                thm.theorem_id
            )));
        }

        let closed_proved = close_theorem_prop(&thm.params, &thm.statement);
        let matching_obs: Vec<&(&ProofObligation, String)> = validated_obligations
            .iter()
            .filter(|(ob, _)| {
                ob.target_def == thm.target_def
                    && (ob.id.theorem_key() == thm.theorem_id
                        || ob.id.display_id() == thm.theorem_id)
            })
            .collect();

        if matching_obs.len() > 1 {
            return Err(checker.reject(format!(
                "theorem '{}' ambiguously matches {} source obligations",
                thm.theorem_id,
                matching_obs.len()
            )));
        }

        let (property_kind, obligation_id, obligation_digest, proved_proposition, assumptions) =
            if let Some(&(ob, ob_digest)) = matching_obs.first() {
                if !props_alpha_eq(&closed_proved, &ob.goal) {
                    return Err(checker.reject(format!(
                        "theorem '{}' proved proposition does not match {} obligation '{}': expected {}, proved {}",
                        thm.theorem_id,
                        ob.id.property_kind,
                        ob.id.display_id(),
                        format_prop(&ob.goal, &base_pretty_env, &BTreeMap::new()),
                        format_prop(&closed_proved, &ext_pretty_env, &var_names),
                    )));
                }
                (
                    ob.id.property_kind,
                    Some(ob.id.clone()),
                    Some(ob_digest.clone()),
                    format_prop(&closed_proved, &base_pretty_env, &var_names),
                    vec![
                        "SIR-to-VCL lowering faithfully preserves source program semantics"
                            .to_string(),
                        "Frontend and SIR-to-VCL lowering faithfully translate source contract/law obligation into VCL goal"
                            .to_string(),
                    ],
                )
            } else {
                (
                    PropertyKind::UserTheorem,
                    None,
                    None,
                    format_prop(&closed_proved, &ext_pretty_env, &var_names),
                    vec![
                        "SIR-to-VCL lowering faithfully preserves source program semantics"
                            .to_string(),
                    ],
                )
            };

        certs.push(UniversalCertificate {
            vcl_version: VCL_VERSION.to_string(),
            property_kind,
            theorem_id: thm.theorem_id.clone(),
            obligation_id,
            obligation_digest,
            proved_proposition,
            target_def: thm.target_def,
            target_name: target_adef.def.name.clone(),
            target_version: target_adef.def.version.clone(),
            target_digest: target_adef.digest.clone(),
            env_digest: env.env_digest().to_string(),
            proof_digest: proof_digest.clone(),
            scope: "UniversalProved".to_string(),
            assumptions,
            rules_used: checker.rules_used.into_iter().collect(),
            proof_source: Some(proof_source.to_string()),
        });
    }

    Ok(certs)
}

fn add_prop_to_facts(prop: &VclProp, facts: &mut PathFacts) {
    match prop {
        VclProp::BoolTrue(t) => {
            *facts = facts.with_true_cond(t);
        }
        VclProp::Not(inner) => match inner.as_ref() {
            VclProp::BoolTrue(t) => {
                *facts = facts.with_false_cond(t);
            }
            VclProp::Eq(a, b) => {
                let ne_term = VclTerm::Binary {
                    op: VclBinOp::Ne,
                    lhs: Box::new(a.clone()),
                    rhs: Box::new(b.clone()),
                    origin: None,
                };
                *facts = facts.with_true_cond(&ne_term);
            }
            _ => {}
        },
        VclProp::And(a, b) => {
            add_prop_to_facts(a, facts);
            add_prop_to_facts(b, facts);
        }
        VclProp::Eq(a, b) => match (a, b) {
            (
                t,
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            )
            | (
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
                t,
            ) => {
                *facts = facts.with_true_cond(t);
            }
            (
                t,
                VclTerm::Lit {
                    value: VclValue::Bool(false),
                    ..
                },
            )
            | (
                VclTerm::Lit {
                    value: VclValue::Bool(false),
                    ..
                },
                t,
            ) => {
                *facts = facts.with_false_cond(t);
            }
            _ => {
                let eq_term = VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: Box::new(a.clone()),
                    rhs: Box::new(b.clone()),
                    origin: None,
                };
                *facts = facts.with_true_cond(&eq_term);
            }
        },
        VclProp::Implies(_, _) | VclProp::Forall { .. } => {}
    }
}

// -----------------------------------------------------------------------------
// Affine Linear Arithmetic Normalizer
// -----------------------------------------------------------------------------

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct AffineForm {
    coeffs: BTreeMap<Vec<u8>, BigInt>,
    constant: BigInt,
}

impl AffineForm {
    fn atom(key: Vec<u8>) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(key, BigInt::from(1));
        Self {
            coeffs,
            constant: BigInt::zero(),
        }
    }

    fn add_scaled(&mut self, other: &AffineForm, factor: &BigInt) {
        if factor.is_zero() {
            return;
        }
        self.constant += &other.constant * factor;
        for (k, v) in &other.coeffs {
            let delta = v * factor;
            if delta.is_zero() {
                continue;
            }
            let entry = self.coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry += delta;
            if entry.is_zero() {
                self.coeffs.remove(k);
            }
        }
    }
}

enum LinearConstraint {
    EqZero(AffineForm),
    GeZero(AffineForm),
}

fn intern_affine_form<'a>(
    form: &'a AffineForm,
    atom_ids: &mut BTreeMap<&'a [u8], u64>,
    next_atom_id: &mut u64,
) -> self_linear_arith::AffineForm {
    let mut coeffs = vouch_rt::BTreeMap::new();
    for (k, v) in &form.coeffs {
        let id = if let Some(&existing) = atom_ids.get(k.as_slice()) {
            existing
        } else {
            let fresh = *next_atom_id;
            *next_atom_id = next_atom_id
                .checked_add(1)
                .expect("LinearArith atom ID overflow");
            atom_ids.insert(k.as_slice(), fresh);
            fresh
        };
        coeffs.insert(id, v.clone());
    }
    self_linear_arith::AffineForm {
        coeffs,
        constant: form.constant.clone(),
    }
}

// -----------------------------------------------------------------------------
// Boolean, Constructor, and Pattern Helpers
// -----------------------------------------------------------------------------

fn is_bool_lit(term: &VclTerm, expected: bool) -> bool {
    matches!(
        term,
        VclTerm::Lit {
            value: VclValue::Bool(b),
            ..
        } if *b == expected
    )
}

fn is_empty_list(term: &VclTerm) -> bool {
    matches!(
        term,
        VclTerm::ListLit { items, .. } if items.is_empty()
    ) || matches!(
        term,
        VclTerm::Lit {
            value: VclValue::List { items, .. },
            ..
        } if items.is_empty()
    )
}

fn as_list_cons(term: &VclTerm) -> Option<(VclTerm, VclTerm)> {
    match term {
        VclTerm::ListCons { head, tail, .. } => Some(((**head).clone(), (**tail).clone())),
        VclTerm::ListLit { elem_ty, items, .. } if !items.is_empty() => Some((
            items[0].clone(),
            VclTerm::ListLit {
                elem_ty: elem_ty.clone(),
                items: items[1..].to_vec(),
                origin: None,
            },
        )),
        VclTerm::Lit {
            value: VclValue::List { elem_ty, items },
            ..
        } if !items.is_empty() => Some((
            VclTerm::Lit {
                value: items[0].clone(),
                origin: None,
            },
            VclTerm::Lit {
                value: VclValue::List {
                    elem_ty: elem_ty.clone(),
                    items: items[1..].to_vec(),
                },
                origin: None,
            },
        )),
        _ => None,
    }
}

fn is_empty_map(term: &VclTerm) -> bool {
    matches!(
        term,
        VclTerm::MapLit { entries, .. } if entries.is_empty()
    ) || matches!(
        term,
        VclTerm::Lit {
            value: VclValue::Map { entries, .. },
            ..
        } if entries.is_empty()
    )
}

fn unwrap_bool_prop(prop: &VclProp) -> Option<(VclTerm, bool)> {
    let (mut term, mut truth) = match prop {
        VclProp::BoolTrue(t) => (t.clone(), true),
        VclProp::Eq(
            t,
            VclTerm::Lit {
                value: VclValue::Bool(b),
                ..
            },
        ) => (t.clone(), *b),
        VclProp::Eq(
            VclTerm::Lit {
                value: VclValue::Bool(b),
                ..
            },
            t,
        ) => (t.clone(), *b),
        VclProp::Not(inner) => {
            let (t, b) = unwrap_bool_prop(inner)?;
            (t, !b)
        }
        _ => return None,
    };

    while let VclTerm::Unary {
        op: VclUnaryOp::Not,
        expr,
        ..
    } = term
    {
        term = *expr;
        truth = !truth;
    }

    Some((term, truth))
}

fn prop_proves_map_absent(prop: &VclProp, rest: &VclTerm, key: &VclTerm) -> bool {
    let expected = VclTerm::Container {
        op: VclContainerOp::MapContains {
            map: Box::new(rest.clone()),
            key: Box::new(key.clone()),
        },
        origin: None,
    };
    matches!(
        unwrap_bool_prop(prop),
        Some((t, false)) if terms_alpha_eq(&t, &expected)
    )
}

fn expected_constructors(ty: &VclType, reg: &TypeRegistry<'_>) -> Option<usize> {
    match ty {
        VclType::Bool => Some(2),
        VclType::Option(_) => Some(2),
        VclType::Step { .. } => Some(2),
        VclType::Enum(eid) => reg.enums.get(eid).map(|e| e.variants.len()),
        _ => None,
    }
}

fn is_concrete_ctor_term(term: &VclTerm) -> bool {
    matches!(
        term,
        VclTerm::EnumLit { .. }
            | VclTerm::SomeLit { .. }
            | VclTerm::NoneLit { .. }
            | VclTerm::StepContinue { .. }
            | VclTerm::StepReturn { .. }
            | VclTerm::TupleLit { .. }
            | VclTerm::Lit {
                value: VclValue::Bool(_)
                    | VclValue::Unit
                    | VclValue::Int(_)
                    | VclValue::I64(_)
                    | VclValue::U64(_)
                    | VclValue::U32(_)
                    | VclValue::U8(_)
                    | VclValue::Bytes(_)
                    | VclValue::Enum { .. }
                    | VclValue::Option { .. }
                    | VclValue::Step { .. }
                    | VclValue::Tuple(_),
                ..
            }
    )
}

enum SymbolicMatch {
    Matched(BTreeMap<VarId, VclTerm>),
    Disjoint,
    Unknown,
}

fn match_pattern_symbolic(pat: &VclPattern, scrut: &VclTerm) -> SymbolicMatch {
    match pat {
        VclPattern::Wildcard => SymbolicMatch::Matched(BTreeMap::new()),
        VclPattern::Bind(vid) => {
            let mut m = BTreeMap::new();
            m.insert(*vid, scrut.clone());
            SymbolicMatch::Matched(m)
        }
        VclPattern::Lit(pv) => match scrut {
            VclTerm::Lit { value: sv, .. } => {
                if pv == sv {
                    SymbolicMatch::Matched(BTreeMap::new())
                } else {
                    SymbolicMatch::Disjoint
                }
            }
            _ => SymbolicMatch::Unknown,
        },
        VclPattern::Tuple(ps) => {
            let sub_terms: Vec<VclTerm> = match scrut {
                VclTerm::TupleLit { items, .. } => items.clone(),
                VclTerm::Lit {
                    value: VclValue::Tuple(vs),
                    ..
                } => vs
                    .iter()
                    .map(|v| VclTerm::Lit {
                        value: v.clone(),
                        origin: None,
                    })
                    .collect(),
                _ => return SymbolicMatch::Unknown,
            };
            if ps.len() != sub_terms.len() {
                return SymbolicMatch::Disjoint;
            }
            let mut merged = BTreeMap::new();
            let mut any_unknown = false;
            for (p, t) in ps.iter().zip(&sub_terms) {
                match match_pattern_symbolic(p, t) {
                    SymbolicMatch::Disjoint => return SymbolicMatch::Disjoint,
                    SymbolicMatch::Unknown => any_unknown = true,
                    SymbolicMatch::Matched(b) => merged.extend(b),
                }
            }
            if any_unknown {
                SymbolicMatch::Unknown
            } else {
                SymbolicMatch::Matched(merged)
            }
        }
        VclPattern::OptionSome(inner) => match scrut {
            VclTerm::SomeLit { value, .. } => match_pattern_symbolic(inner, value),
            VclTerm::Lit {
                value: VclValue::Option { value: Some(v), .. },
                ..
            } => match_pattern_symbolic(
                inner,
                &VclTerm::Lit {
                    value: (**v).clone(),
                    origin: None,
                },
            ),
            VclTerm::NoneLit { .. }
            | VclTerm::Lit {
                value: VclValue::Option { value: None, .. },
                ..
            } => SymbolicMatch::Disjoint,
            _ => SymbolicMatch::Unknown,
        },
        VclPattern::OptionNone => match scrut {
            VclTerm::NoneLit { .. }
            | VclTerm::Lit {
                value: VclValue::Option { value: None, .. },
                ..
            } => SymbolicMatch::Matched(BTreeMap::new()),
            VclTerm::SomeLit { .. }
            | VclTerm::Lit {
                value: VclValue::Option { value: Some(_), .. },
                ..
            } => SymbolicMatch::Disjoint,
            _ => SymbolicMatch::Unknown,
        },
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => match scrut {
            VclTerm::EnumLit {
                id,
                variant_idx: sv,
                payload: sp,
                ..
            } => {
                if enum_id != id || variant_idx != sv {
                    return SymbolicMatch::Disjoint;
                }
                match (payload, sp) {
                    (None, None) => SymbolicMatch::Matched(BTreeMap::new()),
                    (Some(p), Some(s)) => match_pattern_symbolic(p, s),
                    _ => SymbolicMatch::Disjoint,
                }
            }
            VclTerm::Lit {
                value:
                    VclValue::Enum {
                        id,
                        variant_idx: sv,
                        payload: sp,
                    },
                ..
            } => {
                if enum_id != id || variant_idx != sv {
                    return SymbolicMatch::Disjoint;
                }
                match (payload, sp) {
                    (None, None) => SymbolicMatch::Matched(BTreeMap::new()),
                    (Some(p), Some(v)) => match_pattern_symbolic(
                        p,
                        &VclTerm::Lit {
                            value: (**v).clone(),
                            origin: None,
                        },
                    ),
                    _ => SymbolicMatch::Disjoint,
                }
            }
            _ => SymbolicMatch::Unknown,
        },
        VclPattern::StepContinue(inner) => match scrut {
            VclTerm::StepContinue { state, .. } => match_pattern_symbolic(inner, state),
            VclTerm::Lit {
                value:
                    VclValue::Step {
                        is_return: false,
                        payload,
                        ..
                    },
                ..
            } => match_pattern_symbolic(
                inner,
                &VclTerm::Lit {
                    value: (**payload).clone(),
                    origin: None,
                },
            ),
            VclTerm::StepReturn { .. }
            | VclTerm::Lit {
                value: VclValue::Step {
                    is_return: true, ..
                },
                ..
            } => SymbolicMatch::Disjoint,
            _ => SymbolicMatch::Unknown,
        },
        VclPattern::StepReturn(inner) => match scrut {
            VclTerm::StepReturn { value, .. } => match_pattern_symbolic(inner, value),
            VclTerm::Lit {
                value:
                    VclValue::Step {
                        is_return: true,
                        payload,
                        ..
                    },
                ..
            } => match_pattern_symbolic(
                inner,
                &VclTerm::Lit {
                    value: (**payload).clone(),
                    origin: None,
                },
            ),
            VclTerm::StepContinue { .. }
            | VclTerm::Lit {
                value: VclValue::Step {
                    is_return: false, ..
                },
                ..
            } => SymbolicMatch::Disjoint,
            _ => SymbolicMatch::Unknown,
        },
    }
}

fn is_contradictory_pair(pa: &VclProp, pb: &VclProp) -> bool {
    if is_absurd_prop(pa) || is_absurd_prop(pb) {
        return true;
    }
    if let VclProp::Not(inner) = pa
        && props_alpha_eq(inner, pb)
    {
        return true;
    }
    if let VclProp::Not(inner) = pb
        && props_alpha_eq(inner, pa)
    {
        return true;
    }
    if let (Some((t1, b1)), Some((t2, b2))) = (unwrap_bool_prop(pa), unwrap_bool_prop(pb))
        && b1 != b2
        && terms_alpha_eq(&t1, &t2)
    {
        return true;
    }
    if let (VclProp::Eq(a1, a2), VclProp::Eq(b1, b2)) = (pa, pb) {
        let orientations = [
            (a1, a2, b1, b2),
            (a1, a2, b2, b1),
            (a2, a1, b1, b2),
            (a2, a1, b2, b1),
        ];
        for (x1, c1, x2, c2) in orientations {
            if terms_alpha_eq(x1, x2) && terms_disjoint_ctors(c1, c2) {
                return true;
            }
        }
    }
    false
}

fn is_absurd_prop(prop: &VclProp) -> bool {
    match prop {
        VclProp::BoolTrue(t) => is_bool_lit(t, false),
        VclProp::Not(inner) => match inner.as_ref() {
            VclProp::Eq(a, b) => terms_alpha_eq(a, b),
            VclProp::BoolTrue(t) => is_bool_lit(t, true),
            _ => false,
        },
        VclProp::Eq(a, b) => terms_disjoint_ctors(a, b),
        _ => false,
    }
}

fn terms_disjoint_ctors(a: &VclTerm, b: &VclTerm) -> bool {
    match (a, b) {
        (VclTerm::Lit { value: va, .. }, VclTerm::Lit { value: vb, .. }) => va != vb,
        (
            VclTerm::EnumLit {
                id: id1,
                variant_idx: v1,
                ..
            },
            VclTerm::EnumLit {
                id: id2,
                variant_idx: v2,
                ..
            },
        ) => id1 == id2 && v1 != v2,
        (
            VclTerm::EnumLit {
                id: id1,
                variant_idx: v1,
                ..
            },
            VclTerm::Lit {
                value:
                    VclValue::Enum {
                        id: id2,
                        variant_idx: v2,
                        ..
                    },
                ..
            },
        )
        | (
            VclTerm::Lit {
                value:
                    VclValue::Enum {
                        id: id1,
                        variant_idx: v1,
                        ..
                    },
                ..
            },
            VclTerm::EnumLit {
                id: id2,
                variant_idx: v2,
                ..
            },
        ) => id1 == id2 && v1 != v2,
        (VclTerm::SomeLit { .. }, VclTerm::NoneLit { .. })
        | (VclTerm::NoneLit { .. }, VclTerm::SomeLit { .. })
        | (
            VclTerm::SomeLit { .. },
            VclTerm::Lit {
                value: VclValue::Option { value: None, .. },
                ..
            },
        )
        | (
            VclTerm::Lit {
                value: VclValue::Option { value: None, .. },
                ..
            },
            VclTerm::SomeLit { .. },
        )
        | (
            VclTerm::NoneLit { .. },
            VclTerm::Lit {
                value: VclValue::Option { value: Some(_), .. },
                ..
            },
        )
        | (
            VclTerm::Lit {
                value: VclValue::Option { value: Some(_), .. },
                ..
            },
            VclTerm::NoneLit { .. },
        ) => true,
        (VclTerm::StepContinue { .. }, VclTerm::StepReturn { .. })
        | (VclTerm::StepReturn { .. }, VclTerm::StepContinue { .. })
        | (
            VclTerm::StepContinue { .. },
            VclTerm::Lit {
                value: VclValue::Step {
                    is_return: true, ..
                },
                ..
            },
        )
        | (
            VclTerm::Lit {
                value: VclValue::Step {
                    is_return: true, ..
                },
                ..
            },
            VclTerm::StepContinue { .. },
        )
        | (
            VclTerm::StepReturn { .. },
            VclTerm::Lit {
                value: VclValue::Step {
                    is_return: false, ..
                },
                ..
            },
        )
        | (
            VclTerm::Lit {
                value: VclValue::Step {
                    is_return: false, ..
                },
                ..
            },
            VclTerm::StepReturn { .. },
        ) => true,
        (VclTerm::ListCons { .. }, other) | (other, VclTerm::ListCons { .. })
            if is_empty_list(other) =>
        {
            true
        }
        (VclTerm::ListLit { items: ia, .. }, VclTerm::ListLit { items: ib, .. }) => {
            ia.len() != ib.len()
        }
        _ => false,
    }
}

// -----------------------------------------------------------------------------
// Alpha-Equivalence & Contextual Rewrite Matching
// -----------------------------------------------------------------------------

pub fn terms_alpha_eq(a: &VclTerm, b: &VclTerm) -> bool {
    terms_alpha_eq_inner(a, b, &BTreeMap::new(), &BTreeMap::new(), 0)
}

pub fn props_alpha_eq(a: &VclProp, b: &VclProp) -> bool {
    props_alpha_eq_inner(a, b, &BTreeMap::new(), &BTreeMap::new(), 0)
}

fn props_alpha_eq_inner(
    a: &VclProp,
    b: &VclProp,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    match (a, b) {
        (VclProp::Eq(a1, a2), VclProp::Eq(b1, b2)) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(a2, b2, a_bound, b_bound, depth)
        }
        (VclProp::BoolTrue(a1), VclProp::BoolTrue(b1)) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
        }
        (VclProp::Not(a1), VclProp::Not(b1)) => {
            props_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
        }
        (VclProp::And(a1, a2), VclProp::And(b1, b2))
        | (VclProp::Implies(a1, a2), VclProp::Implies(b1, b2)) => {
            props_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
                && props_alpha_eq_inner(a2, b2, a_bound, b_bound, depth)
        }
        (
            VclProp::Forall {
                var: va,
                ty: ta,
                body: ba,
            },
            VclProp::Forall {
                var: vb,
                ty: tb,
                body: bb,
            },
        ) => {
            if ta != tb {
                return false;
            }
            let mut ab = a_bound.clone();
            let mut bb_map = b_bound.clone();
            ab.insert(*va, depth);
            bb_map.insert(*vb, depth);
            props_alpha_eq_inner(ba, bb, &ab, &bb_map, depth + 1)
        }
        _ => false,
    }
}

fn patterns_alpha_eq(
    pa: &VclPattern,
    pb: &VclPattern,
    a_bound: &mut BTreeMap<VarId, u32>,
    b_bound: &mut BTreeMap<VarId, u32>,
    depth: &mut u32,
) -> bool {
    match (pa, pb) {
        (VclPattern::Wildcard, VclPattern::Wildcard) => true,
        (VclPattern::Bind(va), VclPattern::Bind(vb)) => {
            a_bound.insert(*va, *depth);
            b_bound.insert(*vb, *depth);
            *depth += 1;
            true
        }
        (VclPattern::Lit(la), VclPattern::Lit(lb)) => la == lb,
        (VclPattern::Tuple(psa), VclPattern::Tuple(psb)) => {
            psa.len() == psb.len()
                && psa
                    .iter()
                    .zip(psb)
                    .all(|(x, y)| patterns_alpha_eq(x, y, a_bound, b_bound, depth))
        }
        (VclPattern::OptionSome(x), VclPattern::OptionSome(y)) => {
            patterns_alpha_eq(x, y, a_bound, b_bound, depth)
        }
        (VclPattern::OptionNone, VclPattern::OptionNone) => true,
        (
            VclPattern::EnumVariant {
                enum_id: ea,
                variant_idx: va,
                payload: pla,
            },
            VclPattern::EnumVariant {
                enum_id: eb,
                variant_idx: vb,
                payload: plb,
            },
        ) => {
            ea == eb
                && va == vb
                && match (pla, plb) {
                    (None, None) => true,
                    (Some(x), Some(y)) => patterns_alpha_eq(x, y, a_bound, b_bound, depth),
                    _ => false,
                }
        }
        (VclPattern::StepContinue(x), VclPattern::StepContinue(y))
        | (VclPattern::StepReturn(x), VclPattern::StepReturn(y)) => {
            patterns_alpha_eq(x, y, a_bound, b_bound, depth)
        }
        _ => false,
    }
}

fn terms_alpha_eq_inner(
    a: &VclTerm,
    b: &VclTerm,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    match (a, b) {
        (VclTerm::Lit { value: va, .. }, VclTerm::Lit { value: vb, .. }) => va == vb,
        (VclTerm::Var { id: ia, .. }, VclTerm::Var { id: ib, .. }) => {
            match (a_bound.get(ia), b_bound.get(ib)) {
                (Some(da), Some(db)) => da == db,
                (None, None) => ia == ib,
                _ => false,
            }
        }
        (
            VclTerm::Let {
                var: va,
                ty: ta,
                val: vala,
                body: bodya,
                ..
            },
            VclTerm::Let {
                var: vb,
                ty: tb,
                val: valb,
                body: bodyb,
                ..
            },
        ) => {
            if ta != tb || !terms_alpha_eq_inner(vala, valb, a_bound, b_bound, depth) {
                return false;
            }
            let mut ab = a_bound.clone();
            let mut bb = b_bound.clone();
            ab.insert(*va, depth);
            bb.insert(*vb, depth);
            terms_alpha_eq_inner(bodya, bodyb, &ab, &bb, depth + 1)
        }
        (
            VclTerm::Unary {
                op: oa, expr: ea, ..
            },
            VclTerm::Unary {
                op: ob, expr: eb, ..
            },
        ) => oa == ob && terms_alpha_eq_inner(ea, eb, a_bound, b_bound, depth),
        (
            VclTerm::Binary {
                op: oa,
                lhs: la,
                rhs: ra,
                ..
            },
            VclTerm::Binary {
                op: ob,
                lhs: lb,
                rhs: rb,
                ..
            },
        ) => {
            oa == ob
                && terms_alpha_eq_inner(la, lb, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(ra, rb, a_bound, b_bound, depth)
        }
        (
            VclTerm::If {
                cond: ca,
                then_branch: ta,
                else_branch: ea,
                ..
            },
            VclTerm::If {
                cond: cb,
                then_branch: tb,
                else_branch: eb,
                ..
            },
        ) => {
            terms_alpha_eq_inner(ca, cb, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(ta, tb, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(ea, eb, a_bound, b_bound, depth)
        }
        (
            VclTerm::Call {
                callee: ca,
                args: aa,
                ..
            },
            VclTerm::Call {
                callee: cb,
                args: ab,
                ..
            },
        ) => {
            ca == cb
                && aa.len() == ab.len()
                && aa
                    .iter()
                    .zip(ab)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (VclTerm::TupleLit { items: ia, .. }, VclTerm::TupleLit { items: ib, .. }) => {
            ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::TupleProj {
                tuple: ta,
                index: ia,
                ..
            },
            VclTerm::TupleProj {
                tuple: tb,
                index: ib,
                ..
            },
        ) => ia == ib && terms_alpha_eq_inner(ta, tb, a_bound, b_bound, depth),
        (
            VclTerm::SomeLit {
                elem_ty: ta,
                value: va,
                ..
            },
            VclTerm::SomeLit {
                elem_ty: tb,
                value: vb,
                ..
            },
        ) => ta == tb && terms_alpha_eq_inner(va, vb, a_bound, b_bound, depth),
        (VclTerm::NoneLit { elem_ty: ta, .. }, VclTerm::NoneLit { elem_ty: tb, .. }) => ta == tb,
        (
            VclTerm::ListLit {
                elem_ty: ta,
                items: ia,
                ..
            },
            VclTerm::ListLit {
                elem_ty: tb,
                items: ib,
                ..
            },
        ) => {
            ta == tb
                && ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::ListCons {
                head: ha, tail: ta, ..
            },
            VclTerm::ListCons {
                head: hb, tail: tb, ..
            },
        ) => {
            terms_alpha_eq_inner(ha, hb, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(ta, tb, a_bound, b_bound, depth)
        }
        (
            VclTerm::MapLit {
                key_ty: ka,
                val_ty: va,
                entries: ea,
                ..
            },
            VclTerm::MapLit {
                key_ty: kb,
                val_ty: vb,
                entries: eb,
                ..
            },
        ) => {
            ka == kb
                && va == vb
                && ea.len() == eb.len()
                && ea.iter().zip(eb).all(|((k1, v1), (k2, v2))| {
                    terms_alpha_eq_inner(k1, k2, a_bound, b_bound, depth)
                        && terms_alpha_eq_inner(v1, v2, a_bound, b_bound, depth)
                })
        }
        (
            VclTerm::StructLit {
                id: ida,
                fields: fa,
                ..
            },
            VclTerm::StructLit {
                id: idb,
                fields: fb,
                ..
            },
        ) => {
            ida == idb
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(fb)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::FieldProj {
                base: ba,
                field_idx: fa,
                ..
            },
            VclTerm::FieldProj {
                base: bb,
                field_idx: fb,
                ..
            },
        ) => fa == fb && terms_alpha_eq_inner(ba, bb, a_bound, b_bound, depth),
        (
            VclTerm::EnumLit {
                id: ida,
                variant_idx: va,
                payload: pa,
                ..
            },
            VclTerm::EnumLit {
                id: idb,
                variant_idx: vb,
                payload: pb,
                ..
            },
        ) => {
            ida == idb
                && va == vb
                && match (pa, pb) {
                    (None, None) => true,
                    (Some(x), Some(y)) => terms_alpha_eq_inner(x, y, a_bound, b_bound, depth),
                    _ => false,
                }
        }
        (
            VclTerm::StepContinue {
                ret_ty: ra,
                state_ty: sa,
                state: sta,
                ..
            },
            VclTerm::StepContinue {
                ret_ty: rb,
                state_ty: sb,
                state: stb,
                ..
            },
        ) => ra == rb && sa == sb && terms_alpha_eq_inner(sta, stb, a_bound, b_bound, depth),
        (
            VclTerm::StepReturn {
                ret_ty: ra,
                state_ty: sa,
                value: va,
                ..
            },
            VclTerm::StepReturn {
                ret_ty: rb,
                state_ty: sb,
                value: vb,
                ..
            },
        ) => ra == rb && sa == sb && terms_alpha_eq_inner(va, vb, a_bound, b_bound, depth),
        (
            VclTerm::Match {
                scrutinee: sa,
                arms: aa,
                ..
            },
            VclTerm::Match {
                scrutinee: sb,
                arms: ab,
                ..
            },
        ) => {
            if !terms_alpha_eq_inner(sa, sb, a_bound, b_bound, depth) || aa.len() != ab.len() {
                return false;
            }
            aa.iter().zip(ab).all(|(arma, armb)| {
                let mut ab_map = a_bound.clone();
                let mut bb_map = b_bound.clone();
                let mut d = depth;
                if !patterns_alpha_eq(
                    &arma.pattern,
                    &armb.pattern,
                    &mut ab_map,
                    &mut bb_map,
                    &mut d,
                ) {
                    return false;
                }
                let guard_ok = match (&arma.guard, &armb.guard) {
                    (None, None) => true,
                    (Some(ga), Some(gb)) => terms_alpha_eq_inner(ga, gb, &ab_map, &bb_map, d),
                    _ => false,
                };
                guard_ok && terms_alpha_eq_inner(&arma.body, &armb.body, &ab_map, &bb_map, d)
            })
        }
        (VclTerm::Container { op: oa, .. }, VclTerm::Container { op: ob, .. }) => {
            container_ops_alpha_eq(oa, ob, a_bound, b_bound, depth)
        }
        (
            VclTerm::FoldUntil {
                coll: ca,
                init: ia,
                step_def: sa,
                env_args: ea,
                ..
            },
            VclTerm::FoldUntil {
                coll: cb,
                init: ib,
                step_def: sb,
                env_args: eb,
                ..
            },
        )
        | (
            VclTerm::ListFold {
                coll: ca,
                init: ia,
                step_def: sa,
                env_args: ea,
                ..
            },
            VclTerm::ListFold {
                coll: cb,
                init: ib,
                step_def: sb,
                env_args: eb,
                ..
            },
        ) => {
            sa == sb
                && ea.len() == eb.len()
                && terms_alpha_eq_inner(ca, cb, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(ia, ib, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::ListMap {
                list: la,
                map_def: da,
                env_args: ea,
                ..
            },
            VclTerm::ListMap {
                list: lb,
                map_def: db,
                env_args: eb,
                ..
            },
        )
        | (
            VclTerm::ListFilter {
                list: la,
                pred_def: da,
                env_args: ea,
                ..
            },
            VclTerm::ListFilter {
                list: lb,
                pred_def: db,
                env_args: eb,
                ..
            },
        ) => {
            da == db
                && ea.len() == eb.len()
                && terms_alpha_eq_inner(la, lb, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::MapMapValues {
                map: ma,
                map_def: da,
                env_args: ea,
                ..
            },
            VclTerm::MapMapValues {
                map: mb,
                map_def: db,
                env_args: eb,
                ..
            },
        ) => {
            da == db
                && ea.len() == eb.len()
                && terms_alpha_eq_inner(ma, mb, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| terms_alpha_eq_inner(x, y, a_bound, b_bound, depth))
        }
        (
            VclTerm::CheckedCheck {
                inner_ty: ta,
                pred: pa,
                expr: ea,
                ..
            },
            VclTerm::CheckedCheck {
                inner_ty: tb,
                pred: pb,
                expr: eb,
                ..
            },
        )
        | (
            VclTerm::CheckedFromProved {
                inner_ty: ta,
                pred: pa,
                expr: ea,
                ..
            },
            VclTerm::CheckedFromProved {
                inner_ty: tb,
                pred: pb,
                expr: eb,
                ..
            },
        ) => ta == tb && pa == pb && terms_alpha_eq_inner(ea, eb, a_bound, b_bound, depth),
        (VclTerm::CheckedValue { expr: ea, .. }, VclTerm::CheckedValue { expr: eb, .. }) => {
            terms_alpha_eq_inner(ea, eb, a_bound, b_bound, depth)
        }
        (
            VclTerm::IntCast {
                expr: ea,
                from_ty: fa,
                to_ty: ta,
                checked: ca,
                ..
            },
            VclTerm::IntCast {
                expr: eb,
                from_ty: fb,
                to_ty: tb,
                checked: cb,
                ..
            },
        ) => {
            fa == fb
                && ta == tb
                && ca == cb
                && terms_alpha_eq_inner(ea, eb, a_bound, b_bound, depth)
        }
        _ => false,
    }
}

fn container_ops_alpha_eq(
    a: &VclContainerOp,
    b: &VclContainerOp,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    match (a, b) {
        (
            VclContainerOp::ListConcat { lhs: a1, rhs: a2 },
            VclContainerOp::ListConcat { lhs: b1, rhs: b2 },
        )
        | (
            VclContainerOp::ListGet {
                list: a1,
                index: a2,
            },
            VclContainerOp::ListGet {
                list: b1,
                index: b2,
            },
        )
        | (
            VclContainerOp::ListContains { list: a1, elem: a2 },
            VclContainerOp::ListContains { list: b1, elem: b2 },
        )
        | (
            VclContainerOp::ListPush { list: a1, elem: a2 },
            VclContainerOp::ListPush { list: b1, elem: b2 },
        )
        | (
            VclContainerOp::MapContains { map: a1, key: a2 },
            VclContainerOp::MapContains { map: b1, key: b2 },
        )
        | (
            VclContainerOp::MapGet { map: a1, key: a2 },
            VclContainerOp::MapGet { map: b1, key: b2 },
        )
        | (
            VclContainerOp::MapRemove { map: a1, key: a2 },
            VclContainerOp::MapRemove { map: b1, key: b2 },
        ) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(a2, b2, a_bound, b_bound, depth)
        }
        (VclContainerOp::ListLen { list: a1 }, VclContainerOp::ListLen { list: b1 })
        | (VclContainerOp::ListSumInt { list: a1 }, VclContainerOp::ListSumInt { list: b1 })
        | (VclContainerOp::MapLen { map: a1 }, VclContainerOp::MapLen { map: b1 })
        | (VclContainerOp::MapKeys { map: a1 }, VclContainerOp::MapKeys { map: b1 })
        | (VclContainerOp::MapValues { map: a1 }, VclContainerOp::MapValues { map: b1 })
        | (VclContainerOp::BytesLen { bytes: a1 }, VclContainerOp::BytesLen { bytes: b1 })
        | (
            VclContainerOp::BytesIsEmpty { bytes: a1 },
            VclContainerOp::BytesIsEmpty { bytes: b1 },
        )
        | (VclContainerOp::BytesToList { bytes: a1 }, VclContainerOp::BytesToList { bytes: b1 })
        | (
            VclContainerOp::BytesFromList { list: a1 },
            VclContainerOp::BytesFromList { list: b1 },
        ) => terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth),
        (
            VclContainerOp::BytesGet {
                bytes: a1,
                index: a2,
            },
            VclContainerOp::BytesGet {
                bytes: b1,
                index: b2,
            },
        ) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(a2, b2, a_bound, b_bound, depth)
        }
        (
            VclContainerOp::MapSet {
                map: a1,
                key: a2,
                val: a3,
            },
            VclContainerOp::MapSet {
                map: b1,
                key: b2,
                val: b3,
            },
        )
        | (
            VclContainerOp::BytesSlice {
                bytes: a1,
                start: a2,
                end: a3,
            },
            VclContainerOp::BytesSlice {
                bytes: b1,
                start: b2,
                end: b3,
            },
        ) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(a2, b2, a_bound, b_bound, depth)
                && terms_alpha_eq_inner(a3, b3, a_bound, b_bound, depth)
        }
        _ => false,
    }
}

fn can_rewrite_prop(
    a: &VclProp,
    b: &VclProp,
    src: &VclTerm,
    dst: &VclTerm,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    match (a, b) {
        (VclProp::Eq(a1, a2), VclProp::Eq(b1, b2)) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a2, b2, src, dst, a_bound, b_bound, depth)
        }
        (VclProp::BoolTrue(a1), VclProp::BoolTrue(b1)) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
        }
        (VclProp::Not(a1), VclProp::Not(b1)) => {
            can_rewrite_prop(a1, b1, src, dst, a_bound, b_bound, depth)
        }
        (VclProp::And(a1, a2), VclProp::And(b1, b2))
        | (VclProp::Implies(a1, a2), VclProp::Implies(b1, b2)) => {
            can_rewrite_prop(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_prop(a2, b2, src, dst, a_bound, b_bound, depth)
        }
        (
            VclProp::Forall {
                var: va,
                ty: ta,
                body: ba,
            },
            VclProp::Forall {
                var: vb,
                ty: tb,
                body: bb,
            },
        ) => {
            if ta != tb {
                return false;
            }
            let mut ab = a_bound.clone();
            let mut bb_map = b_bound.clone();
            ab.insert(*va, depth);
            bb_map.insert(*vb, depth);
            can_rewrite_prop(ba, bb, src, dst, &ab, &bb_map, depth + 1)
        }
        _ => false,
    }
}

fn can_rewrite_term(
    a: &VclTerm,
    b: &VclTerm,
    src: &VclTerm,
    dst: &VclTerm,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    // 1. Direct outer-scope replacement: neither `a` nor `b` may mention any locally bound var.
    let a_fv = free_vars_term(a);
    let b_fv = free_vars_term(b);
    let a_clean = a_fv.iter().all(|v| !a_bound.contains_key(v));
    let b_clean = b_fv.iter().all(|v| !b_bound.contains_key(v));
    if a_clean && b_clean && terms_alpha_eq(a, src) && terms_alpha_eq(b, dst) {
        return true;
    }

    // 2. Structural congruence.
    match (a, b) {
        (VclTerm::Lit { value: va, .. }, VclTerm::Lit { value: vb, .. }) => va == vb,
        (VclTerm::Var { id: ia, .. }, VclTerm::Var { id: ib, .. }) => {
            match (a_bound.get(ia), b_bound.get(ib)) {
                (Some(da), Some(db)) => da == db,
                (None, None) => ia == ib,
                _ => false,
            }
        }
        (
            VclTerm::Let {
                var: va,
                ty: ta,
                val: vala,
                body: bodya,
                ..
            },
            VclTerm::Let {
                var: vb,
                ty: tb,
                val: valb,
                body: bodyb,
                ..
            },
        ) => {
            if ta != tb || !can_rewrite_term(vala, valb, src, dst, a_bound, b_bound, depth) {
                return false;
            }
            let mut ab = a_bound.clone();
            let mut bb = b_bound.clone();
            ab.insert(*va, depth);
            bb.insert(*vb, depth);
            can_rewrite_term(bodya, bodyb, src, dst, &ab, &bb, depth + 1)
        }
        (
            VclTerm::Unary {
                op: oa, expr: ea, ..
            },
            VclTerm::Unary {
                op: ob, expr: eb, ..
            },
        ) => oa == ob && can_rewrite_term(ea, eb, src, dst, a_bound, b_bound, depth),
        (
            VclTerm::Binary {
                op: oa,
                lhs: la,
                rhs: ra,
                ..
            },
            VclTerm::Binary {
                op: ob,
                lhs: lb,
                rhs: rb,
                ..
            },
        ) => {
            oa == ob
                && can_rewrite_term(la, lb, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(ra, rb, src, dst, a_bound, b_bound, depth)
        }
        (
            VclTerm::If {
                cond: ca,
                then_branch: ta,
                else_branch: ea,
                ..
            },
            VclTerm::If {
                cond: cb,
                then_branch: tb,
                else_branch: eb,
                ..
            },
        ) => {
            can_rewrite_term(ca, cb, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(ta, tb, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(ea, eb, src, dst, a_bound, b_bound, depth)
        }
        (
            VclTerm::Call {
                callee: ca,
                args: aa,
                ..
            },
            VclTerm::Call {
                callee: cb,
                args: ab,
                ..
            },
        ) => {
            ca == cb
                && aa.len() == ab.len()
                && aa
                    .iter()
                    .zip(ab)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (VclTerm::TupleLit { items: ia, .. }, VclTerm::TupleLit { items: ib, .. }) => {
            ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::TupleProj {
                tuple: ta,
                index: ia,
                ..
            },
            VclTerm::TupleProj {
                tuple: tb,
                index: ib,
                ..
            },
        ) => ia == ib && can_rewrite_term(ta, tb, src, dst, a_bound, b_bound, depth),
        (
            VclTerm::SomeLit {
                elem_ty: ta,
                value: va,
                ..
            },
            VclTerm::SomeLit {
                elem_ty: tb,
                value: vb,
                ..
            },
        ) => ta == tb && can_rewrite_term(va, vb, src, dst, a_bound, b_bound, depth),
        (VclTerm::NoneLit { elem_ty: ta, .. }, VclTerm::NoneLit { elem_ty: tb, .. }) => ta == tb,
        (
            VclTerm::ListLit {
                elem_ty: ta,
                items: ia,
                ..
            },
            VclTerm::ListLit {
                elem_ty: tb,
                items: ib,
                ..
            },
        ) => {
            ta == tb
                && ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::ListCons {
                head: ha, tail: ta, ..
            },
            VclTerm::ListCons {
                head: hb, tail: tb, ..
            },
        ) => {
            can_rewrite_term(ha, hb, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(ta, tb, src, dst, a_bound, b_bound, depth)
        }
        (
            VclTerm::MapLit {
                key_ty: ka,
                val_ty: va,
                entries: ea,
                ..
            },
            VclTerm::MapLit {
                key_ty: kb,
                val_ty: vb,
                entries: eb,
                ..
            },
        ) => {
            ka == kb
                && va == vb
                && ea.len() == eb.len()
                && ea.iter().zip(eb).all(|((k1, v1), (k2, v2))| {
                    can_rewrite_term(k1, k2, src, dst, a_bound, b_bound, depth)
                        && can_rewrite_term(v1, v2, src, dst, a_bound, b_bound, depth)
                })
        }
        (
            VclTerm::StructLit {
                id: ida,
                fields: fa,
                ..
            },
            VclTerm::StructLit {
                id: idb,
                fields: fb,
                ..
            },
        ) => {
            ida == idb
                && fa.len() == fb.len()
                && fa
                    .iter()
                    .zip(fb)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::FieldProj {
                base: ba,
                field_idx: fa,
                ..
            },
            VclTerm::FieldProj {
                base: bb,
                field_idx: fb,
                ..
            },
        ) => fa == fb && can_rewrite_term(ba, bb, src, dst, a_bound, b_bound, depth),
        (
            VclTerm::EnumLit {
                id: ida,
                variant_idx: va,
                payload: pa,
                ..
            },
            VclTerm::EnumLit {
                id: idb,
                variant_idx: vb,
                payload: pb,
                ..
            },
        ) => {
            ida == idb
                && va == vb
                && match (pa, pb) {
                    (None, None) => true,
                    (Some(x), Some(y)) => can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth),
                    _ => false,
                }
        }
        (
            VclTerm::StepContinue {
                ret_ty: ra,
                state_ty: sa,
                state: sta,
                ..
            },
            VclTerm::StepContinue {
                ret_ty: rb,
                state_ty: sb,
                state: stb,
                ..
            },
        ) => ra == rb && sa == sb && can_rewrite_term(sta, stb, src, dst, a_bound, b_bound, depth),
        (
            VclTerm::StepReturn {
                ret_ty: ra,
                state_ty: sa,
                value: va,
                ..
            },
            VclTerm::StepReturn {
                ret_ty: rb,
                state_ty: sb,
                value: vb,
                ..
            },
        ) => ra == rb && sa == sb && can_rewrite_term(va, vb, src, dst, a_bound, b_bound, depth),
        (
            VclTerm::Match {
                scrutinee: sa,
                arms: aa,
                ..
            },
            VclTerm::Match {
                scrutinee: sb,
                arms: ab,
                ..
            },
        ) => {
            if !can_rewrite_term(sa, sb, src, dst, a_bound, b_bound, depth) || aa.len() != ab.len()
            {
                return false;
            }
            aa.iter().zip(ab).all(|(arma, armb)| {
                let mut ab_map = a_bound.clone();
                let mut bb_map = b_bound.clone();
                let mut d = depth;
                if !patterns_alpha_eq(
                    &arma.pattern,
                    &armb.pattern,
                    &mut ab_map,
                    &mut bb_map,
                    &mut d,
                ) {
                    return false;
                }
                let guard_ok = match (&arma.guard, &armb.guard) {
                    (None, None) => true,
                    (Some(ga), Some(gb)) => can_rewrite_term(ga, gb, src, dst, &ab_map, &bb_map, d),
                    _ => false,
                };
                guard_ok && can_rewrite_term(&arma.body, &armb.body, src, dst, &ab_map, &bb_map, d)
            })
        }
        (VclTerm::Container { op: oa, .. }, VclTerm::Container { op: ob, .. }) => {
            can_rewrite_container_op(oa, ob, src, dst, a_bound, b_bound, depth)
        }
        (
            VclTerm::FoldUntil {
                coll: ca,
                init: ia,
                step_def: sa,
                env_args: ea,
                ..
            },
            VclTerm::FoldUntil {
                coll: cb,
                init: ib,
                step_def: sb,
                env_args: eb,
                ..
            },
        )
        | (
            VclTerm::ListFold {
                coll: ca,
                init: ia,
                step_def: sa,
                env_args: ea,
                ..
            },
            VclTerm::ListFold {
                coll: cb,
                init: ib,
                step_def: sb,
                env_args: eb,
                ..
            },
        ) => {
            sa == sb
                && ea.len() == eb.len()
                && can_rewrite_term(ca, cb, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(ia, ib, src, dst, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::ListMap {
                list: la,
                map_def: da,
                env_args: ea,
                ..
            },
            VclTerm::ListMap {
                list: lb,
                map_def: db,
                env_args: eb,
                ..
            },
        )
        | (
            VclTerm::ListFilter {
                list: la,
                pred_def: da,
                env_args: ea,
                ..
            },
            VclTerm::ListFilter {
                list: lb,
                pred_def: db,
                env_args: eb,
                ..
            },
        ) => {
            da == db
                && ea.len() == eb.len()
                && can_rewrite_term(la, lb, src, dst, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::MapMapValues {
                map: ma,
                map_def: da,
                env_args: ea,
                ..
            },
            VclTerm::MapMapValues {
                map: mb,
                map_def: db,
                env_args: eb,
                ..
            },
        ) => {
            da == db
                && ea.len() == eb.len()
                && can_rewrite_term(ma, mb, src, dst, a_bound, b_bound, depth)
                && ea
                    .iter()
                    .zip(eb)
                    .all(|(x, y)| can_rewrite_term(x, y, src, dst, a_bound, b_bound, depth))
        }
        (
            VclTerm::CheckedCheck {
                inner_ty: ta,
                pred: pa,
                expr: ea,
                ..
            },
            VclTerm::CheckedCheck {
                inner_ty: tb,
                pred: pb,
                expr: eb,
                ..
            },
        )
        | (
            VclTerm::CheckedFromProved {
                inner_ty: ta,
                pred: pa,
                expr: ea,
                ..
            },
            VclTerm::CheckedFromProved {
                inner_ty: tb,
                pred: pb,
                expr: eb,
                ..
            },
        ) => ta == tb && pa == pb && can_rewrite_term(ea, eb, src, dst, a_bound, b_bound, depth),
        (VclTerm::CheckedValue { expr: ea, .. }, VclTerm::CheckedValue { expr: eb, .. }) => {
            can_rewrite_term(ea, eb, src, dst, a_bound, b_bound, depth)
        }
        (
            VclTerm::IntCast {
                expr: ea,
                from_ty: fa,
                to_ty: ta,
                checked: ca,
                ..
            },
            VclTerm::IntCast {
                expr: eb,
                from_ty: fb,
                to_ty: tb,
                checked: cb,
                ..
            },
        ) => {
            fa == fb
                && ta == tb
                && ca == cb
                && can_rewrite_term(ea, eb, src, dst, a_bound, b_bound, depth)
        }
        _ => false,
    }
}

fn can_rewrite_container_op(
    a: &VclContainerOp,
    b: &VclContainerOp,
    src: &VclTerm,
    dst: &VclTerm,
    a_bound: &BTreeMap<VarId, u32>,
    b_bound: &BTreeMap<VarId, u32>,
    depth: u32,
) -> bool {
    match (a, b) {
        (
            VclContainerOp::ListConcat { lhs: a1, rhs: a2 },
            VclContainerOp::ListConcat { lhs: b1, rhs: b2 },
        )
        | (
            VclContainerOp::ListGet {
                list: a1,
                index: a2,
            },
            VclContainerOp::ListGet {
                list: b1,
                index: b2,
            },
        )
        | (
            VclContainerOp::ListContains { list: a1, elem: a2 },
            VclContainerOp::ListContains { list: b1, elem: b2 },
        )
        | (
            VclContainerOp::ListPush { list: a1, elem: a2 },
            VclContainerOp::ListPush { list: b1, elem: b2 },
        )
        | (
            VclContainerOp::MapContains { map: a1, key: a2 },
            VclContainerOp::MapContains { map: b1, key: b2 },
        )
        | (
            VclContainerOp::MapGet { map: a1, key: a2 },
            VclContainerOp::MapGet { map: b1, key: b2 },
        )
        | (
            VclContainerOp::MapRemove { map: a1, key: a2 },
            VclContainerOp::MapRemove { map: b1, key: b2 },
        ) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a2, b2, src, dst, a_bound, b_bound, depth)
        }
        (VclContainerOp::ListLen { list: a1 }, VclContainerOp::ListLen { list: b1 })
        | (VclContainerOp::ListSumInt { list: a1 }, VclContainerOp::ListSumInt { list: b1 })
        | (VclContainerOp::MapLen { map: a1 }, VclContainerOp::MapLen { map: b1 })
        | (VclContainerOp::MapKeys { map: a1 }, VclContainerOp::MapKeys { map: b1 })
        | (VclContainerOp::MapValues { map: a1 }, VclContainerOp::MapValues { map: b1 })
        | (VclContainerOp::BytesLen { bytes: a1 }, VclContainerOp::BytesLen { bytes: b1 })
        | (
            VclContainerOp::BytesIsEmpty { bytes: a1 },
            VclContainerOp::BytesIsEmpty { bytes: b1 },
        )
        | (VclContainerOp::BytesToList { bytes: a1 }, VclContainerOp::BytesToList { bytes: b1 })
        | (
            VclContainerOp::BytesFromList { list: a1 },
            VclContainerOp::BytesFromList { list: b1 },
        ) => can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth),
        (
            VclContainerOp::BytesGet {
                bytes: a1,
                index: a2,
            },
            VclContainerOp::BytesGet {
                bytes: b1,
                index: b2,
            },
        ) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a2, b2, src, dst, a_bound, b_bound, depth)
        }
        (
            VclContainerOp::BytesSlice {
                bytes: a1,
                start: a2,
                end: a3,
            },
            VclContainerOp::BytesSlice {
                bytes: b1,
                start: b2,
                end: b3,
            },
        ) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a2, b2, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a3, b3, src, dst, a_bound, b_bound, depth)
        }
        (
            VclContainerOp::MapSet {
                map: a1,
                key: a2,
                val: a3,
            },
            VclContainerOp::MapSet {
                map: b1,
                key: b2,
                val: b3,
            },
        ) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a2, b2, src, dst, a_bound, b_bound, depth)
                && can_rewrite_term(a3, b3, src, dst, a_bound, b_bound, depth)
        }
        _ => false,
    }
}

// -----------------------------------------------------------------------------
// Free Variables & Capture-Avoiding Substitution
// -----------------------------------------------------------------------------

fn hyps_contain_free_var(hyps: &BTreeMap<String, VclProp>, var: VarId) -> bool {
    hyps.values().any(|p| free_vars_prop(p).contains(&var))
}

fn free_vars_prop(prop: &VclProp) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    collect_free_vars_prop(prop, &BTreeSet::new(), &mut out);
    out
}

fn collect_free_vars_prop(prop: &VclProp, bound: &BTreeSet<VarId>, out: &mut BTreeSet<VarId>) {
    match prop {
        VclProp::Eq(a, b) => {
            collect_free_vars_term(a, bound, out);
            collect_free_vars_term(b, bound, out);
        }
        VclProp::BoolTrue(t) => collect_free_vars_term(t, bound, out),
        VclProp::Not(p) => collect_free_vars_prop(p, bound, out),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_free_vars_prop(a, bound, out);
            collect_free_vars_prop(b, bound, out);
        }
        VclProp::Forall { var, body, .. } => {
            let mut inner = bound.clone();
            inner.insert(*var);
            collect_free_vars_prop(body, &inner, out);
        }
    }
}

pub(crate) fn free_vars_term(term: &VclTerm) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    collect_free_vars_term(term, &BTreeSet::new(), &mut out);
    out
}

fn collect_free_vars_term(
    root: &VclTerm,
    initial_bound: &BTreeSet<VarId>,
    out: &mut BTreeSet<VarId>,
) {
    enum Work<'a> {
        Term(&'a VclTerm),
        InsertBound(Vec<VarId>),
        RestoreBound(Vec<VarId>),
    }

    let mut bound = initial_bound.clone();
    let mut work: Vec<Work<'_>> = vec![Work::Term(root)];

    while let Some(item) = work.pop() {
        match item {
            Work::InsertBound(vars) => {
                for v in vars {
                    bound.insert(v);
                }
            }
            Work::RestoreBound(added) => {
                for v in added {
                    bound.remove(&v);
                }
            }
            Work::Term(term) => match term {
                VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
                VclTerm::Var { id, .. } => {
                    if !bound.contains(id) {
                        out.insert(*id);
                    }
                }
                VclTerm::Let { var, val, body, .. } => {
                    if bound.contains(var) {
                        work.push(Work::Term(body));
                        work.push(Work::Term(val));
                    } else {
                        work.push(Work::RestoreBound(vec![*var]));
                        work.push(Work::Term(body));
                        work.push(Work::InsertBound(vec![*var]));
                        work.push(Work::Term(val));
                    }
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
                | VclTerm::IntCast { expr, .. } => work.push(Work::Term(expr)),
                VclTerm::Binary { lhs, rhs, .. }
                | VclTerm::ListCons {
                    head: lhs,
                    tail: rhs,
                    ..
                } => {
                    work.push(Work::Term(rhs));
                    work.push(Work::Term(lhs));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    work.push(Work::Term(else_branch));
                    work.push(Work::Term(then_branch));
                    work.push(Work::Term(cond));
                }
                VclTerm::Call { args, .. }
                | VclTerm::TupleLit { items: args, .. }
                | VclTerm::ListLit { items: args, .. }
                | VclTerm::StructLit { fields: args, .. } => {
                    for a in args.iter().rev() {
                        work.push(Work::Term(a));
                    }
                }
                VclTerm::MapLit { entries, .. } => {
                    for (k, v) in entries.iter().rev() {
                        work.push(Work::Term(v));
                        work.push(Work::Term(k));
                    }
                }
                VclTerm::EnumLit { payload, .. } => {
                    if let Some(p) = payload {
                        work.push(Work::Term(p));
                    }
                }
                VclTerm::Match {
                    scrutinee, arms, ..
                } => {
                    for arm in arms.iter().rev() {
                        let mut pvars = BTreeSet::new();
                        collect_pattern_vars(&arm.pattern, &mut pvars);
                        let newly_added: Vec<VarId> =
                            pvars.into_iter().filter(|v| !bound.contains(v)).collect();
                        if !newly_added.is_empty() {
                            work.push(Work::RestoreBound(newly_added.clone()));
                        }
                        work.push(Work::Term(&arm.body));
                        if let Some(g) = &arm.guard {
                            work.push(Work::Term(g));
                        }
                        if !newly_added.is_empty() {
                            work.push(Work::InsertBound(newly_added));
                        }
                    }
                    work.push(Work::Term(scrutinee));
                }
                VclTerm::Container { op, .. } => match op {
                    VclContainerOp::ListConcat { lhs: a, rhs: b }
                    | VclContainerOp::ListGet { list: a, index: b }
                    | VclContainerOp::ListContains { list: a, elem: b }
                    | VclContainerOp::ListPush { list: a, elem: b }
                    | VclContainerOp::MapContains { map: a, key: b }
                    | VclContainerOp::MapGet { map: a, key: b }
                    | VclContainerOp::MapRemove { map: a, key: b } => {
                        work.push(Work::Term(b));
                        work.push(Work::Term(a));
                    }
                    VclContainerOp::ListLen { list: a }
                    | VclContainerOp::ListSumInt { list: a }
                    | VclContainerOp::MapLen { map: a }
                    | VclContainerOp::MapKeys { map: a }
                    | VclContainerOp::MapValues { map: a }
                    | VclContainerOp::BytesLen { bytes: a }
                    | VclContainerOp::BytesIsEmpty { bytes: a }
                    | VclContainerOp::BytesToList { bytes: a }
                    | VclContainerOp::BytesFromList { list: a } => work.push(Work::Term(a)),
                    VclContainerOp::BytesGet { bytes: a, index: b } => {
                        work.push(Work::Term(b));
                        work.push(Work::Term(a));
                    }
                    VclContainerOp::MapSet { map, key, val }
                    | VclContainerOp::BytesSlice {
                        bytes: map,
                        start: key,
                        end: val,
                    } => {
                        work.push(Work::Term(val));
                        work.push(Work::Term(key));
                        work.push(Work::Term(map));
                    }
                },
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
                    for a in env_args.iter().rev() {
                        work.push(Work::Term(a));
                    }
                    work.push(Work::Term(init));
                    work.push(Work::Term(coll));
                }
                VclTerm::ListMap { list, env_args, .. }
                | VclTerm::ListFilter { list, env_args, .. } => {
                    for a in env_args.iter().rev() {
                        work.push(Work::Term(a));
                    }
                    work.push(Work::Term(list));
                }
                VclTerm::MapMapValues { map, env_args, .. } => {
                    for a in env_args.iter().rev() {
                        work.push(Work::Term(a));
                    }
                    work.push(Work::Term(map));
                }
            },
        }
    }
}

/// Strict fallible fresh-variable allocator.
/// Guarantees every allocated `VarId` is disjoint from the reserved set, immediately registers
/// each allocated ID, and explicitly fails if the `VarId` space is exhausted (never saturating,
/// never silently wrapping onto a used ID, and never panicking).
#[derive(Debug, Clone)]
pub(crate) struct FreshVarAllocator {
    used: BTreeSet<VarId>,
    next_hint: u32,
    max_id: u32,
}

impl FreshVarAllocator {
    pub(crate) fn new(used: BTreeSet<VarId>) -> Self {
        Self::with_max_id(used, u32::MAX)
    }

    pub(crate) fn with_max_id(used: BTreeSet<VarId>, max_id: u32) -> Self {
        let next_hint = used
            .iter()
            .rev()
            .find(|v| v.0 <= max_id)
            .and_then(|v| v.0.checked_add(1))
            .filter(|&h| h <= max_id)
            .unwrap_or(0);
        Self {
            used,
            next_hint,
            max_id,
        }
    }

    pub(crate) fn alloc(&mut self) -> Result<VarId, KernelError> {
        let start = if self.next_hint <= self.max_id {
            self.next_hint
        } else {
            0
        };
        let candidate = (start..=self.max_id)
            .chain(0..start)
            .find(|&id| !self.used.contains(&VarId(id)));
        let Some(id) = candidate else {
            return Err(KernelError::ProofRejected {
                theorem: String::new(),
                reason: "fresh variable ID space exhausted".to_string(),
            });
        };
        let vid = VarId(id);
        self.used.insert(vid);
        self.next_hint = if id < self.max_id { id + 1 } else { 0 };
        Ok(vid)
    }
}

pub fn try_subst_term(
    term: &VclTerm,
    var: VarId,
    replacement: &VclTerm,
) -> Result<VclTerm, KernelError> {
    let mut map = BTreeMap::new();
    map.insert(var, replacement.clone());
    try_subst_term_many(term, &map)
}

pub fn try_subst_prop(
    prop: &VclProp,
    var: VarId,
    replacement: &VclTerm,
) -> Result<VclProp, KernelError> {
    let mut map = BTreeMap::new();
    map.insert(var, replacement.clone());
    try_subst_prop_many(prop, &map)
}

pub fn try_subst_term_many(
    term: &VclTerm,
    subst: &BTreeMap<VarId, VclTerm>,
) -> Result<VclTerm, KernelError> {
    if subst.is_empty() {
        return Ok(term.clone());
    }
    let mut used = BTreeSet::new();
    collect_all_vars_term(term, &mut used);
    for (k, v) in subst {
        used.insert(*k);
        collect_all_vars_term(v, &mut used);
    }
    let mut alloc = FreshVarAllocator::new(used);
    try_subst_term_with_alloc(term, subst, &mut alloc)
}

pub fn try_subst_prop_many(
    prop: &VclProp,
    subst: &BTreeMap<VarId, VclTerm>,
) -> Result<VclProp, KernelError> {
    if subst.is_empty() {
        return Ok(prop.clone());
    }
    let mut used = BTreeSet::new();
    collect_all_vars_prop(prop, &mut used);
    for (k, v) in subst {
        used.insert(*k);
        collect_all_vars_term(v, &mut used);
    }
    let mut alloc = FreshVarAllocator::new(used);
    try_subst_prop_with_alloc(prop, subst, &mut alloc)
}

pub fn subst_term(term: &VclTerm, var: VarId, replacement: &VclTerm) -> VclTerm {
    try_subst_term(term, var, replacement).expect("fresh variable ID space exhausted")
}

pub fn subst_prop(prop: &VclProp, var: VarId, replacement: &VclTerm) -> VclProp {
    try_subst_prop(prop, var, replacement).expect("fresh variable ID space exhausted")
}

pub fn subst_term_many(term: &VclTerm, subst: &BTreeMap<VarId, VclTerm>) -> VclTerm {
    try_subst_term_many(term, subst).expect("fresh variable ID space exhausted")
}

pub fn subst_prop_many(prop: &VclProp, subst: &BTreeMap<VarId, VclTerm>) -> VclProp {
    try_subst_prop_many(prop, subst).expect("fresh variable ID space exhausted")
}

fn free_vars_of_subst(subst: &BTreeMap<VarId, VclTerm>) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    for t in subst.values() {
        collect_free_vars_term(t, &BTreeSet::new(), &mut out);
    }
    out
}

pub(crate) fn try_subst_prop_with_alloc(
    prop: &VclProp,
    subst: &BTreeMap<VarId, VclTerm>,
    alloc: &mut FreshVarAllocator,
) -> Result<VclProp, KernelError> {
    match prop {
        VclProp::Eq(a, b) => Ok(VclProp::Eq(
            try_subst_term_with_alloc(a, subst, alloc)?,
            try_subst_term_with_alloc(b, subst, alloc)?,
        )),
        VclProp::BoolTrue(t) => Ok(VclProp::BoolTrue(try_subst_term_with_alloc(
            t, subst, alloc,
        )?)),
        VclProp::Not(p) => Ok(VclProp::Not(Box::new(try_subst_prop_with_alloc(
            p, subst, alloc,
        )?))),
        VclProp::And(a, b) => Ok(VclProp::And(
            Box::new(try_subst_prop_with_alloc(a, subst, alloc)?),
            Box::new(try_subst_prop_with_alloc(b, subst, alloc)?),
        )),
        VclProp::Implies(a, b) => Ok(VclProp::Implies(
            Box::new(try_subst_prop_with_alloc(a, subst, alloc)?),
            Box::new(try_subst_prop_with_alloc(b, subst, alloc)?),
        )),
        VclProp::Forall { var, ty, body } => {
            let mut inner_subst = subst.clone();
            inner_subst.remove(var);
            let inner_fv = free_vars_of_subst(&inner_subst);
            if inner_fv.contains(var) {
                let fresh = alloc.alloc()?;
                inner_subst.insert(*var, VclTerm::var(fresh));
                Ok(VclProp::Forall {
                    var: fresh,
                    ty: ty.clone(),
                    body: Box::new(try_subst_prop_with_alloc(body, &inner_subst, alloc)?),
                })
            } else {
                Ok(VclProp::Forall {
                    var: *var,
                    ty: ty.clone(),
                    body: Box::new(try_subst_prop_with_alloc(body, &inner_subst, alloc)?),
                })
            }
        }
    }
}

fn try_rename_pattern_for_capture(
    pat: &VclPattern,
    avoid: &BTreeSet<VarId>,
    inner_subst: &mut BTreeMap<VarId, VclTerm>,
    alloc: &mut FreshVarAllocator,
) -> Result<VclPattern, KernelError> {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => Ok(pat.clone()),
        VclPattern::Bind(vid) => {
            if avoid.contains(vid) {
                let fresh = alloc.alloc()?;
                inner_subst.insert(*vid, VclTerm::var(fresh));
                Ok(VclPattern::Bind(fresh))
            } else {
                Ok(VclPattern::Bind(*vid))
            }
        }
        VclPattern::Tuple(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(try_rename_pattern_for_capture(
                    p,
                    avoid,
                    inner_subst,
                    alloc,
                )?);
            }
            Ok(VclPattern::Tuple(out))
        }
        VclPattern::OptionSome(p) => Ok(VclPattern::OptionSome(Box::new(
            try_rename_pattern_for_capture(p, avoid, inner_subst, alloc)?,
        ))),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            let new_payload = match payload {
                Some(p) => Some(Box::new(try_rename_pattern_for_capture(
                    p,
                    avoid,
                    inner_subst,
                    alloc,
                )?)),
                None => None,
            };
            Ok(VclPattern::EnumVariant {
                enum_id: *enum_id,
                variant_idx: *variant_idx,
                payload: new_payload,
            })
        }
        VclPattern::StepContinue(p) => Ok(VclPattern::StepContinue(Box::new(
            try_rename_pattern_for_capture(p, avoid, inner_subst, alloc)?,
        ))),
        VclPattern::StepReturn(p) => Ok(VclPattern::StepReturn(Box::new(
            try_rename_pattern_for_capture(p, avoid, inner_subst, alloc)?,
        ))),
    }
}

pub(crate) fn try_subst_term_with_alloc(
    term: &VclTerm,
    subst: &BTreeMap<VarId, VclTerm>,
    alloc: &mut FreshVarAllocator,
) -> Result<VclTerm, KernelError> {
    match term {
        VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => Ok(term.clone()),
        VclTerm::Var { id, .. } => Ok(subst.get(id).cloned().unwrap_or_else(|| term.clone())),
        VclTerm::Let {
            var,
            ty,
            val,
            body,
            origin,
        } => {
            let new_val = try_subst_term_with_alloc(val, subst, alloc)?;
            let mut inner_subst = subst.clone();
            inner_subst.remove(var);
            let inner_fv = free_vars_of_subst(&inner_subst);
            let new_var = if inner_fv.contains(var) {
                let fresh = alloc.alloc()?;
                inner_subst.insert(*var, VclTerm::var(fresh));
                fresh
            } else {
                *var
            };
            let new_body = try_subst_term_with_alloc(body, &inner_subst, alloc)?;
            Ok(VclTerm::Let {
                var: new_var,
                ty: ty.clone(),
                val: Box::new(new_val),
                body: Box::new(new_body),
                origin: origin.clone(),
            })
        }
        VclTerm::Unary { op, expr, origin } => Ok(VclTerm::Unary {
            op: *op,
            expr: Box::new(try_subst_term_with_alloc(expr, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => Ok(VclTerm::Binary {
            op: *op,
            lhs: Box::new(try_subst_term_with_alloc(lhs, subst, alloc)?),
            rhs: Box::new(try_subst_term_with_alloc(rhs, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => Ok(VclTerm::If {
            cond: Box::new(try_subst_term_with_alloc(cond, subst, alloc)?),
            then_branch: Box::new(try_subst_term_with_alloc(then_branch, subst, alloc)?),
            else_branch: Box::new(try_subst_term_with_alloc(else_branch, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::Call {
                callee: *callee,
                args: new_args,
                origin: origin.clone(),
            })
        }
        VclTerm::TupleLit { items, origin } => {
            let mut new_items = Vec::with_capacity(items.len());
            for i in items {
                new_items.push(try_subst_term_with_alloc(i, subst, alloc)?);
            }
            Ok(VclTerm::TupleLit {
                items: new_items,
                origin: origin.clone(),
            })
        }
        VclTerm::TupleProj {
            tuple,
            index,
            origin,
        } => Ok(VclTerm::TupleProj {
            tuple: Box::new(try_subst_term_with_alloc(tuple, subst, alloc)?),
            index: *index,
            origin: origin.clone(),
        }),
        VclTerm::SomeLit {
            elem_ty,
            value,
            origin,
        } => Ok(VclTerm::SomeLit {
            elem_ty: elem_ty.clone(),
            value: Box::new(try_subst_term_with_alloc(value, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::ListLit {
            elem_ty,
            items,
            origin,
        } => {
            let mut new_items = Vec::with_capacity(items.len());
            for i in items {
                new_items.push(try_subst_term_with_alloc(i, subst, alloc)?);
            }
            Ok(VclTerm::ListLit {
                elem_ty: elem_ty.clone(),
                items: new_items,
                origin: origin.clone(),
            })
        }
        VclTerm::ListCons { head, tail, origin } => Ok(VclTerm::ListCons {
            head: Box::new(try_subst_term_with_alloc(head, subst, alloc)?),
            tail: Box::new(try_subst_term_with_alloc(tail, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            origin,
        } => {
            let mut new_entries = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                new_entries.push((
                    try_subst_term_with_alloc(k, subst, alloc)?,
                    try_subst_term_with_alloc(v, subst, alloc)?,
                ));
            }
            Ok(VclTerm::MapLit {
                key_ty: key_ty.clone(),
                val_ty: val_ty.clone(),
                entries: new_entries,
                origin: origin.clone(),
            })
        }
        VclTerm::StructLit { id, fields, origin } => {
            let mut new_fields = Vec::with_capacity(fields.len());
            for f in fields {
                new_fields.push(try_subst_term_with_alloc(f, subst, alloc)?);
            }
            Ok(VclTerm::StructLit {
                id: *id,
                fields: new_fields,
                origin: origin.clone(),
            })
        }
        VclTerm::FieldProj {
            base,
            field_idx,
            origin,
        } => Ok(VclTerm::FieldProj {
            base: Box::new(try_subst_term_with_alloc(base, subst, alloc)?),
            field_idx: *field_idx,
            origin: origin.clone(),
        }),
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            origin,
        } => {
            let new_payload = match payload {
                Some(p) => Some(Box::new(try_subst_term_with_alloc(p, subst, alloc)?)),
                None => None,
            };
            Ok(VclTerm::EnumLit {
                id: *id,
                variant_idx: *variant_idx,
                payload: new_payload,
                origin: origin.clone(),
            })
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            origin,
        } => Ok(VclTerm::StepContinue {
            ret_ty: ret_ty.clone(),
            state_ty: state_ty.clone(),
            state: Box::new(try_subst_term_with_alloc(state, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            origin,
        } => Ok(VclTerm::StepReturn {
            ret_ty: ret_ty.clone(),
            state_ty: state_ty.clone(),
            value: Box::new(try_subst_term_with_alloc(value, subst, alloc)?),
            origin: origin.clone(),
        }),
        other => try_subst_term_compound(other, subst, alloc),
    }
}

#[inline(never)]
fn try_subst_term_compound(
    term: &VclTerm,
    subst: &BTreeMap<VarId, VclTerm>,
    alloc: &mut FreshVarAllocator,
) -> Result<VclTerm, KernelError> {
    match term {
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => {
            let new_scrut = try_subst_term_with_alloc(scrutinee, subst, alloc)?;
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                let mut inner_subst = subst.clone();
                for pv in &pat_vars {
                    inner_subst.remove(pv);
                }
                let avoid = free_vars_of_subst(&inner_subst);
                let new_pat =
                    try_rename_pattern_for_capture(&arm.pattern, &avoid, &mut inner_subst, alloc)?;
                let new_guard = match &arm.guard {
                    Some(g) => Some(try_subst_term_with_alloc(g, &inner_subst, alloc)?),
                    None => None,
                };
                let new_body = try_subst_term_with_alloc(&arm.body, &inner_subst, alloc)?;
                new_arms.push(VclMatchArm {
                    pattern: new_pat,
                    guard: new_guard,
                    body: new_body,
                });
            }
            Ok(VclTerm::Match {
                scrutinee: Box::new(new_scrut),
                arms: new_arms,
                origin: origin.clone(),
            })
        }
        VclTerm::Container { op, origin } => Ok(VclTerm::Container {
            op: try_subst_container_op(op, subst, alloc)?,
            origin: origin.clone(),
        }),
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let mut new_env = Vec::with_capacity(env_args.len());
            for a in env_args {
                new_env.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::FoldUntil {
                coll: Box::new(try_subst_term_with_alloc(coll, subst, alloc)?),
                init: Box::new(try_subst_term_with_alloc(init, subst, alloc)?),
                step_def: *step_def,
                env_args: new_env,
                origin: origin.clone(),
            })
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let mut new_env = Vec::with_capacity(env_args.len());
            for a in env_args {
                new_env.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::ListFold {
                coll: Box::new(try_subst_term_with_alloc(coll, subst, alloc)?),
                init: Box::new(try_subst_term_with_alloc(init, subst, alloc)?),
                step_def: *step_def,
                env_args: new_env,
                origin: origin.clone(),
            })
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            origin,
        } => {
            let mut new_env = Vec::with_capacity(env_args.len());
            for a in env_args {
                new_env.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::ListMap {
                list: Box::new(try_subst_term_with_alloc(list, subst, alloc)?),
                map_def: *map_def,
                env_args: new_env,
                origin: origin.clone(),
            })
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            origin,
        } => {
            let mut new_env = Vec::with_capacity(env_args.len());
            for a in env_args {
                new_env.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::ListFilter {
                list: Box::new(try_subst_term_with_alloc(list, subst, alloc)?),
                pred_def: *pred_def,
                env_args: new_env,
                origin: origin.clone(),
            })
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => {
            let mut new_env = Vec::with_capacity(env_args.len());
            for a in env_args {
                new_env.push(try_subst_term_with_alloc(a, subst, alloc)?);
            }
            Ok(VclTerm::MapMapValues {
                map: Box::new(try_subst_term_with_alloc(map, subst, alloc)?),
                map_def: *map_def,
                env_args: new_env,
                origin: origin.clone(),
            })
        }
        VclTerm::CheckedCheck {
            inner_ty,
            pred,
            expr,
            origin,
        } => Ok(VclTerm::CheckedCheck {
            inner_ty: inner_ty.clone(),
            pred: *pred,
            expr: Box::new(try_subst_term_with_alloc(expr, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::CheckedFromProved {
            site_id,
            inner_ty,
            pred,
            expr,
            origin,
        } => Ok(VclTerm::CheckedFromProved {
            site_id: *site_id,
            inner_ty: inner_ty.clone(),
            pred: *pred,
            expr: Box::new(try_subst_term_with_alloc(expr, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::CheckedValue { expr, origin } => Ok(VclTerm::CheckedValue {
            expr: Box::new(try_subst_term_with_alloc(expr, subst, alloc)?),
            origin: origin.clone(),
        }),
        VclTerm::IntCast {
            expr,
            from_ty,
            to_ty,
            checked,
            origin,
        } => Ok(VclTerm::IntCast {
            expr: Box::new(try_subst_term_with_alloc(expr, subst, alloc)?),
            from_ty: from_ty.clone(),
            to_ty: to_ty.clone(),
            checked: *checked,
            origin: origin.clone(),
        }),
        _ => unreachable!("handled by try_subst_term_with_alloc"),
    }
}

#[inline(never)]
fn try_subst_container_op(
    op: &VclContainerOp,
    subst: &BTreeMap<VarId, VclTerm>,
    alloc: &mut FreshVarAllocator,
) -> Result<VclContainerOp, KernelError> {
    let sub = |t: &VclTerm, a: &mut FreshVarAllocator| -> Result<Box<VclTerm>, KernelError> {
        Ok(Box::new(try_subst_term_with_alloc(t, subst, a)?))
    };
    Ok(match op {
        VclContainerOp::ListConcat { lhs, rhs } => VclContainerOp::ListConcat {
            lhs: sub(lhs, alloc)?,
            rhs: sub(rhs, alloc)?,
        },
        VclContainerOp::ListLen { list } => VclContainerOp::ListLen {
            list: sub(list, alloc)?,
        },
        VclContainerOp::ListGet { list, index } => VclContainerOp::ListGet {
            list: sub(list, alloc)?,
            index: sub(index, alloc)?,
        },
        VclContainerOp::ListContains { list, elem } => VclContainerOp::ListContains {
            list: sub(list, alloc)?,
            elem: sub(elem, alloc)?,
        },
        VclContainerOp::ListPush { list, elem } => VclContainerOp::ListPush {
            list: sub(list, alloc)?,
            elem: sub(elem, alloc)?,
        },
        VclContainerOp::ListSumInt { list } => VclContainerOp::ListSumInt {
            list: sub(list, alloc)?,
        },
        VclContainerOp::MapLen { map } => VclContainerOp::MapLen {
            map: sub(map, alloc)?,
        },
        VclContainerOp::MapContains { map, key } => VclContainerOp::MapContains {
            map: sub(map, alloc)?,
            key: sub(key, alloc)?,
        },
        VclContainerOp::MapGet { map, key } => VclContainerOp::MapGet {
            map: sub(map, alloc)?,
            key: sub(key, alloc)?,
        },
        VclContainerOp::MapSet { map, key, val } => VclContainerOp::MapSet {
            map: sub(map, alloc)?,
            key: sub(key, alloc)?,
            val: sub(val, alloc)?,
        },
        VclContainerOp::MapRemove { map, key } => VclContainerOp::MapRemove {
            map: sub(map, alloc)?,
            key: sub(key, alloc)?,
        },
        VclContainerOp::MapKeys { map } => VclContainerOp::MapKeys {
            map: sub(map, alloc)?,
        },
        VclContainerOp::MapValues { map } => VclContainerOp::MapValues {
            map: sub(map, alloc)?,
        },
        VclContainerOp::BytesLen { bytes } => VclContainerOp::BytesLen {
            bytes: sub(bytes, alloc)?,
        },
        VclContainerOp::BytesIsEmpty { bytes } => VclContainerOp::BytesIsEmpty {
            bytes: sub(bytes, alloc)?,
        },
        VclContainerOp::BytesGet { bytes, index } => VclContainerOp::BytesGet {
            bytes: sub(bytes, alloc)?,
            index: sub(index, alloc)?,
        },
        VclContainerOp::BytesSlice { bytes, start, end } => VclContainerOp::BytesSlice {
            bytes: sub(bytes, alloc)?,
            start: sub(start, alloc)?,
            end: sub(end, alloc)?,
        },
        VclContainerOp::BytesToList { bytes } => VclContainerOp::BytesToList {
            bytes: sub(bytes, alloc)?,
        },
        VclContainerOp::BytesFromList { list } => VclContainerOp::BytesFromList {
            list: sub(list, alloc)?,
        },
    })
}

// -----------------------------------------------------------------------------
// All-VarId Collection (free + bound) for FreshVarAllocator Reservation
// -----------------------------------------------------------------------------

fn collect_context_vars(
    scope: &BTreeMap<VarId, VclType>,
    hyps: &BTreeMap<String, VclProp>,
    out: &mut BTreeSet<VarId>,
) {
    out.extend(scope.keys().copied());
    for p in hyps.values() {
        collect_all_vars_prop(p, out);
    }
}

fn collect_all_vars_term(root: &VclTerm, out: &mut BTreeSet<VarId>) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
            VclTerm::Var { id, .. } => {
                out.insert(*id);
            }
            VclTerm::Let { var, val, body, .. } => {
                out.insert(*var);
                stack.push(val);
                stack.push(body);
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
            | VclTerm::IntCast { expr, .. } => stack.push(expr),
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                stack.push(lhs);
                stack.push(rhs);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(cond);
                stack.push(then_branch);
                stack.push(else_branch);
            }
            VclTerm::Call { args, .. }
            | VclTerm::TupleLit { items: args, .. }
            | VclTerm::ListLit { items: args, .. }
            | VclTerm::StructLit { fields: args, .. } => {
                for a in args {
                    stack.push(a);
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            VclTerm::EnumLit { payload, .. } => {
                if let Some(p) = payload {
                    stack.push(p);
                }
            }
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                stack.push(scrutinee);
                for arm in arms {
                    collect_pattern_vars(&arm.pattern, out);
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                    stack.push(&arm.body);
                }
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListConcat { lhs: a, rhs: b }
                | VclContainerOp::ListGet { list: a, index: b }
                | VclContainerOp::ListContains { list: a, elem: b }
                | VclContainerOp::ListPush { list: a, elem: b }
                | VclContainerOp::MapContains { map: a, key: b }
                | VclContainerOp::MapGet { map: a, key: b }
                | VclContainerOp::MapRemove { map: a, key: b } => {
                    stack.push(a);
                    stack.push(b);
                }
                VclContainerOp::ListLen { list: a }
                | VclContainerOp::ListSumInt { list: a }
                | VclContainerOp::MapLen { map: a }
                | VclContainerOp::MapKeys { map: a }
                | VclContainerOp::MapValues { map: a }
                | VclContainerOp::BytesLen { bytes: a }
                | VclContainerOp::BytesIsEmpty { bytes: a }
                | VclContainerOp::BytesToList { bytes: a }
                | VclContainerOp::BytesFromList { list: a } => stack.push(a),
                VclContainerOp::BytesGet { bytes: a, index: b } => {
                    stack.push(a);
                    stack.push(b);
                }
                VclContainerOp::MapSet { map, key, val }
                | VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                } => {
                    stack.push(map);
                    stack.push(key);
                    stack.push(val);
                }
            },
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
                stack.push(coll);
                stack.push(init);
                for a in env_args {
                    stack.push(a);
                }
            }
            VclTerm::ListMap { list, env_args, .. }
            | VclTerm::ListFilter { list, env_args, .. } => {
                stack.push(list);
                for a in env_args {
                    stack.push(a);
                }
            }
            VclTerm::MapMapValues { map, env_args, .. } => {
                stack.push(map);
                for a in env_args {
                    stack.push(a);
                }
            }
        }
    }
}

fn collect_all_vars_prop(prop: &VclProp, out: &mut BTreeSet<VarId>) {
    match prop {
        VclProp::Eq(a, b) => {
            collect_all_vars_term(a, out);
            collect_all_vars_term(b, out);
        }
        VclProp::BoolTrue(t) => collect_all_vars_term(t, out),
        VclProp::Not(p) => collect_all_vars_prop(p, out),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_all_vars_prop(a, out);
            collect_all_vars_prop(b, out);
        }
        VclProp::Forall { var, body, .. } => {
            out.insert(*var);
            collect_all_vars_prop(body, out);
        }
    }
}

fn collect_all_vars_step(root: &ProofStep, out: &mut BTreeSet<VarId>) {
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        match step {
            ProofStep::Refl(t) | ProofStep::CheckedPred(t) => collect_all_vars_term(t, out),
            ProofStep::Sym(p)
            | ProofStep::BoolTrueIntro(p)
            | ProofStep::BoolTrueElim(p)
            | ProofStep::BoolEqElim(p)
            | ProofStep::BoolEqIntro(p)
            | ProofStep::AndElimLeft(p)
            | ProofStep::AndElimRight(p) => stack.push(p),
            ProofStep::Trans(a, b) | ProofStep::AndIntro(a, b) => {
                stack.push(b);
                stack.push(a);
            }
            ProofStep::Cong { template, holes } => {
                collect_all_vars_term(template, out);
                for (v, p) in holes {
                    out.insert(*v);
                    stack.push(p);
                }
            }
            ProofStep::EvalEq { lhs, rhs } => {
                collect_all_vars_term(lhs, out);
                collect_all_vars_term(rhs, out);
            }
            ProofStep::StepReduce { from, to, .. } => {
                collect_all_vars_term(from, out);
                collect_all_vars_term(to, out);
            }
            ProofStep::Assume(_) => {}
            ProofStep::ImplIntro {
                antecedent, body, ..
            } => {
                collect_all_vars_prop(antecedent, out);
                stack.push(body);
            }
            ProofStep::ModusPonens { imp, ant } => {
                stack.push(ant);
                stack.push(imp);
            }
            ProofStep::ForallIntro { var, body, .. } => {
                out.insert(*var);
                stack.push(body);
            }
            ProofStep::ForallElim {
                forall_proof,
                witness,
            } => {
                stack.push(forall_proof);
                collect_all_vars_term(witness, out);
            }
            ProofStep::Cut {
                prop, proof, cont, ..
            } => {
                collect_all_vars_prop(prop, out);
                stack.push(cont);
                stack.push(proof);
            }
            ProofStep::UseLemma { args, .. } => {
                for a in args {
                    collect_all_vars_term(a, out);
                }
            }
            ProofStep::Contradiction {
                hyp_a,
                hyp_b,
                target,
            } => {
                stack.push(hyp_b);
                stack.push(hyp_a);
                collect_all_vars_prop(target, out);
            }
            ProofStep::NotIntro {
                prop,
                proof_of_false,
                ..
            } => {
                collect_all_vars_prop(prop, out);
                stack.push(proof_of_false);
            }
            ProofStep::ByContradiction {
                target,
                proof_of_false,
                ..
            } => {
                collect_all_vars_prop(target, out);
                stack.push(proof_of_false);
            }
            ProofStep::IntAntisym { le_proof, ge_proof } => {
                stack.push(ge_proof);
                stack.push(le_proof);
            }
            ProofStep::CaseSplit {
                cond,
                then_proof,
                else_proof,
                ..
            } => {
                collect_all_vars_term(cond, out);
                stack.push(else_proof);
                stack.push(then_proof);
            }
            ProofStep::MatchSplit { scrutinee, arms } => {
                collect_all_vars_term(scrutinee, out);
                for a in arms {
                    collect_pattern_vars(&a.pattern, out);
                    stack.push(&a.proof);
                }
            }
            ProofStep::DefUnfold {
                args,
                precond_proofs,
                ..
            } => {
                for a in args {
                    collect_all_vars_term(a, out);
                }
                for p in precond_proofs {
                    stack.push(p);
                }
            }
            ProofStep::Rewrite {
                eq_proof,
                base_proof,
                result_prop,
                ..
            } => {
                stack.push(base_proof);
                stack.push(eq_proof);
                collect_all_vars_prop(result_prop, out);
            }
            ProofStep::LinearArith { goal, .. } => collect_all_vars_prop(goal, out),
            ProofStep::ListInduct {
                var,
                predicate,
                base,
                head_var,
                tail_var,
                step,
                ..
            } => {
                out.insert(*var);
                out.insert(*head_var);
                out.insert(*tail_var);
                collect_all_vars_prop(predicate, out);
                stack.push(step);
                stack.push(base);
            }
            ProofStep::MapInduct {
                var,
                predicate,
                base,
                rest_var,
                key_var,
                val_var,
                step,
                ..
            } => {
                out.insert(*var);
                out.insert(*rest_var);
                out.insert(*key_var);
                out.insert(*val_var);
                collect_all_vars_prop(predicate, out);
                stack.push(step);
                stack.push(base);
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Injective Canonical Serialization (for LinearArith Atoms) & Proof Digest
// -----------------------------------------------------------------------------

fn canonical_term_key(term: &VclTerm) -> Vec<u8> {
    let mut out = Vec::new();
    let mut next_idx = 0u32;
    encode_term_canon(term, &BTreeMap::new(), &mut next_idx, &mut out);
    out
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_usize(out: &mut Vec<u8>, v: usize) {
    out.extend_from_slice(&(v as u64).to_le_bytes());
}

fn push_bytes(out: &mut Vec<u8>, bytes: &[u8]) {
    push_usize(out, bytes.len());
    out.extend_from_slice(bytes);
}

fn encode_type_canon(ty: &VclType, out: &mut Vec<u8>) {
    match ty {
        VclType::Unit => out.push(0),
        VclType::Bool => out.push(1),
        VclType::Int => out.push(2),
        VclType::U64 => out.push(3),
        VclType::Tuple(ts) => {
            out.push(4);
            push_usize(out, ts.len());
            for t in ts {
                encode_type_canon(t, out);
            }
        }
        VclType::Option(t) => {
            out.push(5);
            encode_type_canon(t, out);
        }
        VclType::List(t) => {
            out.push(6);
            encode_type_canon(t, out);
        }
        VclType::Map(k, v) => {
            out.push(7);
            encode_type_canon(k, out);
            encode_type_canon(v, out);
        }
        VclType::Struct(id) => {
            out.push(8);
            push_u32(out, id.0);
        }
        VclType::Enum(id) => {
            out.push(9);
            push_u32(out, id.0);
        }
        VclType::Step { ret_ty, state_ty } => {
            out.push(10);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
        }
        VclType::Checked { inner, pred } => {
            out.push(11);
            encode_type_canon(inner, out);
            push_u32(out, pred.0);
        }
        VclType::I64 => out.push(12),
        VclType::U32 => out.push(13),
        VclType::U8 => out.push(14),
        VclType::Bytes => out.push(15),
    }
}

fn encode_value_canon(val: &VclValue, out: &mut Vec<u8>) {
    match val {
        VclValue::Unit => out.push(0),
        VclValue::Bool(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        VclValue::Int(n) => {
            out.push(2);
            push_bytes(out, &n.to_signed_bytes_le());
        }
        VclValue::U64(u) => {
            out.push(3);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::Tuple(vs) => {
            out.push(4);
            push_usize(out, vs.len());
            for v in vs {
                encode_value_canon(v, out);
            }
        }
        VclValue::Option { elem_ty, value } => {
            out.push(5);
            encode_type_canon(elem_ty, out);
            match value {
                None => out.push(0),
                Some(v) => {
                    out.push(1);
                    encode_value_canon(v, out);
                }
            }
        }
        VclValue::List { elem_ty, items } => {
            out.push(6);
            encode_type_canon(elem_ty, out);
            push_usize(out, items.len());
            for i in items {
                encode_value_canon(i, out);
            }
        }
        VclValue::Map {
            key_ty,
            val_ty,
            entries,
        } => {
            out.push(7);
            encode_type_canon(key_ty, out);
            encode_type_canon(val_ty, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_value_canon(k, out);
                encode_value_canon(v, out);
            }
        }
        VclValue::Struct { id, fields } => {
            out.push(8);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_value_canon(f, out);
            }
        }
        VclValue::Enum {
            id,
            variant_idx,
            payload,
        } => {
            out.push(9);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_value_canon(p, out);
                }
            }
        }
        VclValue::Step {
            ret_ty,
            state_ty,
            is_return,
            payload,
        } => {
            out.push(10);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            out.push(u8::from(*is_return));
            encode_value_canon(payload, out);
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => {
            out.push(11);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_value_canon(value, out);
        }
        VclValue::I64(i) => {
            out.push(12);
            out.extend_from_slice(&i.to_le_bytes());
        }
        VclValue::U32(u) => {
            out.push(13);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::U8(u) => {
            out.push(14);
            out.push(*u);
        }
        VclValue::Bytes(bs) => {
            out.push(15);
            push_bytes(out, bs);
        }
    }
}

fn encode_pattern_canon(
    pat: &VclPattern,
    bound: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match pat {
        VclPattern::Wildcard => out.push(0),
        VclPattern::Bind(vid) => {
            let idx = *next_idx;
            *next_idx += 1;
            bound.insert(*vid, idx);
            out.push(1);
            push_u32(out, idx);
        }
        VclPattern::Lit(v) => {
            out.push(2);
            encode_value_canon(v, out);
        }
        VclPattern::Tuple(ps) => {
            out.push(3);
            push_usize(out, ps.len());
            for p in ps {
                encode_pattern_canon(p, bound, next_idx, out);
            }
        }
        VclPattern::OptionSome(p) => {
            out.push(4);
            encode_pattern_canon(p, bound, next_idx, out);
        }
        VclPattern::OptionNone => out.push(5),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            out.push(6);
            push_u32(out, enum_id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_pattern_canon(p, bound, next_idx, out);
                }
            }
        }
        VclPattern::StepContinue(p) => {
            out.push(7);
            encode_pattern_canon(p, bound, next_idx, out);
        }
        VclPattern::StepReturn(p) => {
            out.push(8);
            encode_pattern_canon(p, bound, next_idx, out);
        }
    }
}

fn encode_term_canon(
    term: &VclTerm,
    bound: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match term {
        VclTerm::Lit { value, .. } => {
            out.push(0);
            encode_value_canon(value, out);
        }
        VclTerm::Var { id, .. } => {
            if let Some(&bidx) = bound.get(id) {
                out.push(1);
                push_u32(out, bidx);
            } else {
                out.push(2);
                push_u32(out, id.0);
            }
        }
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            out.push(3);
            encode_type_canon(ty, out);
            encode_term_canon(val, bound, next_idx, out);
            let idx = *next_idx;
            *next_idx += 1;
            let mut inner = bound.clone();
            inner.insert(*var, idx);
            encode_term_canon(body, &inner, next_idx, out);
        }
        VclTerm::Unary { op, expr, .. } => {
            out.push(4);
            out.push(match op {
                VclUnaryOp::Neg => 0,
                VclUnaryOp::Not => 1,
            });
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            out.push(5);
            out.push(match op {
                VclBinOp::Add => 0,
                VclBinOp::Sub => 1,
                VclBinOp::Mul => 2,
                VclBinOp::Div => 3,
                VclBinOp::Mod => 4,
                VclBinOp::Eq => 5,
                VclBinOp::Ne => 6,
                VclBinOp::Lt => 7,
                VclBinOp::Le => 8,
                VclBinOp::Gt => 9,
                VclBinOp::Ge => 10,
            });
            encode_term_canon(lhs, bound, next_idx, out);
            encode_term_canon(rhs, bound, next_idx, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            out.push(6);
            encode_term_canon(cond, bound, next_idx, out);
            encode_term_canon(then_branch, bound, next_idx, out);
            encode_term_canon(else_branch, bound, next_idx, out);
        }
        VclTerm::Call { callee, args, .. } => {
            out.push(7);
            push_u32(out, callee.0);
            push_usize(out, args.len());
            for a in args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::TupleLit { items, .. } => {
            out.push(8);
            push_usize(out, items.len());
            for i in items {
                encode_term_canon(i, bound, next_idx, out);
            }
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            out.push(9);
            push_usize(out, *index);
            encode_term_canon(tuple, bound, next_idx, out);
        }
        VclTerm::SomeLit { elem_ty, value, .. } => {
            out.push(10);
            encode_type_canon(elem_ty, out);
            encode_term_canon(value, bound, next_idx, out);
        }
        VclTerm::NoneLit { elem_ty, .. } => {
            out.push(11);
            encode_type_canon(elem_ty, out);
        }
        VclTerm::ListLit { elem_ty, items, .. } => {
            out.push(12);
            encode_type_canon(elem_ty, out);
            push_usize(out, items.len());
            for i in items {
                encode_term_canon(i, bound, next_idx, out);
            }
        }
        VclTerm::ListCons { head, tail, .. } => {
            out.push(13);
            encode_term_canon(head, bound, next_idx, out);
            encode_term_canon(tail, bound, next_idx, out);
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            ..
        } => {
            out.push(14);
            encode_type_canon(key_ty, out);
            encode_type_canon(val_ty, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_term_canon(k, bound, next_idx, out);
                encode_term_canon(v, bound, next_idx, out);
            }
        }
        VclTerm::StructLit { id, fields, .. } => {
            out.push(15);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_term_canon(f, bound, next_idx, out);
            }
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            out.push(16);
            push_usize(out, *field_idx);
            encode_term_canon(base, bound, next_idx, out);
        }
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            ..
        } => {
            out.push(17);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_term_canon(p, bound, next_idx, out);
                }
            }
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            ..
        } => {
            out.push(18);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            encode_term_canon(state, bound, next_idx, out);
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            ..
        } => {
            out.push(19);
            encode_type_canon(ret_ty, out);
            encode_type_canon(state_ty, out);
            encode_term_canon(value, bound, next_idx, out);
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            out.push(20);
            encode_term_canon(scrutinee, bound, next_idx, out);
            push_usize(out, arms.len());
            for arm in arms {
                let mut inner = bound.clone();
                encode_pattern_canon(&arm.pattern, &mut inner, next_idx, out);
                match &arm.guard {
                    None => out.push(0),
                    Some(g) => {
                        out.push(1);
                        encode_term_canon(g, &inner, next_idx, out);
                    }
                }
                encode_term_canon(&arm.body, &inner, next_idx, out);
            }
        }
        VclTerm::Container { op, .. } => {
            out.push(21);
            match op {
                VclContainerOp::ListConcat { lhs, rhs } => {
                    out.push(0);
                    encode_term_canon(lhs, bound, next_idx, out);
                    encode_term_canon(rhs, bound, next_idx, out);
                }
                VclContainerOp::ListLen { list } => {
                    out.push(1);
                    encode_term_canon(list, bound, next_idx, out);
                }
                VclContainerOp::ListGet { list, index } => {
                    out.push(2);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(index, bound, next_idx, out);
                }
                VclContainerOp::ListContains { list, elem } => {
                    out.push(3);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(elem, bound, next_idx, out);
                }
                VclContainerOp::ListPush { list, elem } => {
                    out.push(4);
                    encode_term_canon(list, bound, next_idx, out);
                    encode_term_canon(elem, bound, next_idx, out);
                }
                VclContainerOp::ListSumInt { list } => {
                    out.push(5);
                    encode_term_canon(list, bound, next_idx, out);
                }
                VclContainerOp::MapLen { map } => {
                    out.push(6);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::MapContains { map, key } => {
                    out.push(7);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapGet { map, key } => {
                    out.push(8);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapSet { map, key, val } => {
                    out.push(9);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                    encode_term_canon(val, bound, next_idx, out);
                }
                VclContainerOp::MapRemove { map, key } => {
                    out.push(10);
                    encode_term_canon(map, bound, next_idx, out);
                    encode_term_canon(key, bound, next_idx, out);
                }
                VclContainerOp::MapKeys { map } => {
                    out.push(11);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::MapValues { map } => {
                    out.push(12);
                    encode_term_canon(map, bound, next_idx, out);
                }
                VclContainerOp::BytesLen { bytes } => {
                    out.push(13);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesIsEmpty { bytes } => {
                    out.push(14);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesGet { bytes, index } => {
                    out.push(15);
                    encode_term_canon(bytes, bound, next_idx, out);
                    encode_term_canon(index, bound, next_idx, out);
                }
                VclContainerOp::BytesSlice { bytes, start, end } => {
                    out.push(16);
                    encode_term_canon(bytes, bound, next_idx, out);
                    encode_term_canon(start, bound, next_idx, out);
                    encode_term_canon(end, bound, next_idx, out);
                }
                VclContainerOp::BytesToList { bytes } => {
                    out.push(17);
                    encode_term_canon(bytes, bound, next_idx, out);
                }
                VclContainerOp::BytesFromList { list } => {
                    out.push(18);
                    encode_term_canon(list, bound, next_idx, out);
                }
            }
        }
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(22);
            push_u32(out, step_def.0);
            encode_term_canon(coll, bound, next_idx, out);
            encode_term_canon(init, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(23);
            push_u32(out, step_def.0);
            encode_term_canon(coll, bound, next_idx, out);
            encode_term_canon(init, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            ..
        } => {
            out.push(24);
            push_u32(out, map_def.0);
            encode_term_canon(list, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            ..
        } => {
            out.push(25);
            push_u32(out, pred_def.0);
            encode_term_canon(list, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            out.push(26);
            push_u32(out, map_def.0);
            encode_term_canon(map, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_canon(a, bound, next_idx, out);
            }
        }
        VclTerm::CheckedCheck {
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(27);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::CheckedFromProved {
            site_id,
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(28);
            push_u32(out, *site_id);
            encode_type_canon(inner_ty, out);
            push_u32(out, pred.0);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::CheckedValue { expr, .. } => {
            out.push(29);
            encode_term_canon(expr, bound, next_idx, out);
        }
        VclTerm::IntCast {
            expr,
            from_ty,
            to_ty,
            checked,
            ..
        } => {
            out.push(30);
            encode_type_canon(from_ty, out);
            encode_type_canon(to_ty, out);
            out.push(u8::from(*checked));
            encode_term_canon(expr, bound, next_idx, out);
        }
    }
}

fn encode_prop_canon(prop: &VclProp, out: &mut Vec<u8>) {
    let mut next_idx = 0u32;
    let empty = BTreeMap::new();
    match prop {
        VclProp::Eq(a, b) => {
            out.push(0);
            encode_term_canon(a, &empty, &mut next_idx, out);
            encode_term_canon(b, &empty, &mut next_idx, out);
        }
        VclProp::BoolTrue(t) => {
            out.push(1);
            encode_term_canon(t, &empty, &mut next_idx, out);
        }
        VclProp::Not(p) => {
            out.push(2);
            encode_prop_canon(p, out);
        }
        VclProp::And(a, b) => {
            out.push(3);
            encode_prop_canon(a, out);
            encode_prop_canon(b, out);
        }
        VclProp::Implies(a, b) => {
            out.push(4);
            encode_prop_canon(a, out);
            encode_prop_canon(b, out);
        }
        VclProp::Forall { var, ty, body } => {
            out.push(5);
            push_u32(out, var.0);
            encode_type_canon(ty, out);
            encode_prop_canon(body, out);
        }
    }
}

fn encode_reduce_rule(rule: &ReduceRule, out: &mut Vec<u8>) {
    push_bytes(out, rule.rule_tag().as_bytes());
    if let ReduceRule::MapSumInsertFresh { fresh_hyp } = rule {
        push_bytes(out, fresh_hyp.as_bytes());
    }
}

fn encode_step(mut step: &ProofStep, out: &mut Vec<u8>) {
    // Tail-iterate right-nested `Cut` chains to preserve the exact byte stream in O(1) stack.
    while let ProofStep::Cut {
        name,
        prop,
        proof,
        cont,
    } = step
    {
        out.push(18);
        push_bytes(out, name.as_bytes());
        encode_prop_canon(prop, out);
        encode_step(proof, out);
        step = cont;
    }
    let mut next_idx = 0u32;
    let empty = BTreeMap::new();
    match step {
        ProofStep::Refl(t) => {
            out.push(0);
            encode_term_canon(t, &empty, &mut next_idx, out);
        }
        ProofStep::Sym(p) => {
            out.push(1);
            encode_step(p, out);
        }
        ProofStep::Trans(a, b) => {
            out.push(2);
            encode_step(a, out);
            encode_step(b, out);
        }
        ProofStep::Cong { template, holes } => {
            out.push(3);
            encode_term_canon(template, &empty, &mut next_idx, out);
            push_usize(out, holes.len());
            for (v, p) in holes {
                push_u32(out, v.0);
                encode_step(p, out);
            }
        }
        ProofStep::EvalEq { lhs, rhs } => {
            out.push(4);
            encode_term_canon(lhs, &empty, &mut next_idx, out);
            encode_term_canon(rhs, &empty, &mut next_idx, out);
        }
        ProofStep::StepReduce { from, to, rule } => {
            out.push(5);
            encode_term_canon(from, &empty, &mut next_idx, out);
            encode_term_canon(to, &empty, &mut next_idx, out);
            encode_reduce_rule(rule, out);
        }
        ProofStep::BoolTrueIntro(p) => {
            out.push(6);
            encode_step(p, out);
        }
        ProofStep::BoolTrueElim(p) => {
            out.push(7);
            encode_step(p, out);
        }
        ProofStep::BoolEqElim(p) => {
            out.push(8);
            encode_step(p, out);
        }
        ProofStep::BoolEqIntro(p) => {
            out.push(9);
            encode_step(p, out);
        }
        ProofStep::Assume(name) => {
            out.push(10);
            push_bytes(out, name.as_bytes());
        }
        ProofStep::ImplIntro {
            hyp_name,
            antecedent,
            body,
        } => {
            out.push(11);
            push_bytes(out, hyp_name.as_bytes());
            encode_prop_canon(antecedent, out);
            encode_step(body, out);
        }
        ProofStep::ModusPonens { imp, ant } => {
            out.push(12);
            encode_step(imp, out);
            encode_step(ant, out);
        }
        ProofStep::AndIntro(a, b) => {
            out.push(13);
            encode_step(a, out);
            encode_step(b, out);
        }
        ProofStep::AndElimLeft(p) => {
            out.push(14);
            encode_step(p, out);
        }
        ProofStep::AndElimRight(p) => {
            out.push(15);
            encode_step(p, out);
        }
        ProofStep::ForallIntro { var, ty, body } => {
            out.push(16);
            push_u32(out, var.0);
            encode_type_canon(ty, out);
            encode_step(body, out);
        }
        ProofStep::ForallElim {
            forall_proof,
            witness,
        } => {
            out.push(17);
            encode_step(forall_proof, out);
            encode_term_canon(witness, &empty, &mut next_idx, out);
        }
        ProofStep::Cut { .. } => unreachable!("Cut chains are peeled iteratively in encode_step"),
        ProofStep::UseLemma { name, args } => {
            out.push(19);
            push_bytes(out, name.as_bytes());
            push_usize(out, args.len());
            for a in args {
                encode_term_canon(a, &empty, &mut next_idx, out);
            }
        }
        ProofStep::Contradiction {
            hyp_a,
            hyp_b,
            target,
        } => {
            out.push(20);
            encode_step(hyp_a, out);
            encode_step(hyp_b, out);
            encode_prop_canon(target, out);
        }
        ProofStep::CaseSplit {
            cond,
            true_hyp,
            then_proof,
            false_hyp,
            else_proof,
        } => {
            out.push(21);
            encode_term_canon(cond, &empty, &mut next_idx, out);
            push_bytes(out, true_hyp.as_bytes());
            encode_step(then_proof, out);
            push_bytes(out, false_hyp.as_bytes());
            encode_step(else_proof, out);
        }
        ProofStep::MatchSplit { scrutinee, arms } => {
            out.push(22);
            encode_term_canon(scrutinee, &empty, &mut next_idx, out);
            push_usize(out, arms.len());
            for arm in arms {
                let mut bound = BTreeMap::new();
                encode_pattern_canon(&arm.pattern, &mut bound, &mut next_idx, out);
                push_bytes(out, arm.eq_hyp_name.as_bytes());
                encode_step(&arm.proof, out);
            }
        }
        ProofStep::DefUnfold {
            callee,
            args,
            precond_proofs,
        } => {
            out.push(23);
            push_u32(out, callee.0);
            push_usize(out, args.len());
            for a in args {
                encode_term_canon(a, &empty, &mut next_idx, out);
            }
            push_usize(out, precond_proofs.len());
            for p in precond_proofs {
                encode_step(p, out);
            }
        }
        ProofStep::Rewrite {
            eq_proof,
            dir,
            base_proof,
            result_prop,
        } => {
            out.push(24);
            encode_step(eq_proof, out);
            out.push(match dir {
                RewriteDir::LeftToRight => 0,
                RewriteDir::RightToLeft => 1,
            });
            encode_step(base_proof, out);
            encode_prop_canon(result_prop, out);
        }
        ProofStep::LinearArith { goal, hyps } => {
            out.push(25);
            encode_prop_canon(goal, out);
            push_usize(out, hyps.len());
            for (name, w) in hyps {
                push_bytes(out, name.as_bytes());
                push_bytes(out, &w.to_signed_bytes_le());
            }
        }
        ProofStep::ListInduct {
            var,
            elem_ty,
            predicate,
            base,
            head_var,
            tail_var,
            ih_name,
            step,
        } => {
            out.push(26);
            push_u32(out, var.0);
            encode_type_canon(elem_ty, out);
            encode_prop_canon(predicate, out);
            encode_step(base, out);
            push_u32(out, head_var.0);
            push_u32(out, tail_var.0);
            push_bytes(out, ih_name.as_bytes());
            encode_step(step, out);
        }
        ProofStep::MapInduct {
            var,
            key_ty,
            val_ty,
            predicate,
            base,
            rest_var,
            key_var,
            val_var,
            fresh_name,
            ih_name,
            step,
        } => {
            out.push(27);
            push_u32(out, var.0);
            encode_type_canon(key_ty, out);
            encode_type_canon(val_ty, out);
            encode_prop_canon(predicate, out);
            encode_step(base, out);
            push_u32(out, rest_var.0);
            push_u32(out, key_var.0);
            push_u32(out, val_var.0);
            push_bytes(out, fresh_name.as_bytes());
            push_bytes(out, ih_name.as_bytes());
            encode_step(step, out);
        }
        ProofStep::NotIntro {
            hyp_name,
            prop,
            proof_of_false,
        } => {
            out.push(28);
            push_bytes(out, hyp_name.as_bytes());
            encode_prop_canon(prop, out);
            encode_step(proof_of_false, out);
        }
        ProofStep::ByContradiction {
            hyp_name,
            target,
            proof_of_false,
        } => {
            out.push(29);
            push_bytes(out, hyp_name.as_bytes());
            encode_prop_canon(target, out);
            encode_step(proof_of_false, out);
        }
        ProofStep::IntAntisym { le_proof, ge_proof } => {
            out.push(30);
            encode_step(le_proof, out);
            encode_step(ge_proof, out);
        }
        ProofStep::CheckedPred(t) => {
            out.push(31);
            encode_term_canon(t, &empty, &mut next_idx, out);
        }
    }
}

fn encode_def(def: &VclDef, out: &mut Vec<u8>) {
    push_u32(out, def.id.0);
    push_bytes(out, def.name.as_bytes());
    match &def.version {
        None => out.push(0),
        Some(v) => {
            out.push(1);
            push_bytes(out, v.as_bytes());
        }
    }
    push_usize(out, def.params.len());
    for (vid, pname, ty) in &def.params {
        push_u32(out, vid.0);
        push_bytes(out, pname.as_bytes());
        encode_type_canon(ty, out);
    }
    encode_type_canon(&def.ret_ty, out);
    let mut next_idx = 0u32;
    let empty = BTreeMap::new();
    match &def.requires {
        None => out.push(0),
        Some(r) => {
            out.push(1);
            encode_term_canon(r, &empty, &mut next_idx, out);
        }
    }
    encode_term_canon(&def.body, &empty, &mut next_idx, out);
}

fn encode_def_ref_env(callee: DefId, env: &AdmittedEnv, out: &mut Vec<u8>) {
    if let Some(adef) = env.get(callee) {
        out.push(1);
        push_bytes(out, adef.digest.as_bytes());
    } else {
        out.push(0);
        push_u32(out, callee.0);
    }
}

fn encode_type_alpha_canon_env(ty: &VclType, env: &AdmittedEnv, out: &mut Vec<u8>) {
    match ty {
        VclType::Unit => out.push(0),
        VclType::Bool => out.push(1),
        VclType::Int => out.push(2),
        VclType::U64 => out.push(3),
        VclType::Tuple(ts) => {
            out.push(4);
            push_usize(out, ts.len());
            for t in ts {
                encode_type_alpha_canon_env(t, env, out);
            }
        }
        VclType::Option(t) => {
            out.push(5);
            encode_type_alpha_canon_env(t, env, out);
        }
        VclType::List(t) => {
            out.push(6);
            encode_type_alpha_canon_env(t, env, out);
        }
        VclType::Map(k, v) => {
            out.push(7);
            encode_type_alpha_canon_env(k, env, out);
            encode_type_alpha_canon_env(v, env, out);
        }
        VclType::Struct(id) => {
            out.push(8);
            push_u32(out, id.0);
        }
        VclType::Enum(id) => {
            out.push(9);
            push_u32(out, id.0);
        }
        VclType::Step { ret_ty, state_ty } => {
            out.push(10);
            encode_type_alpha_canon_env(ret_ty, env, out);
            encode_type_alpha_canon_env(state_ty, env, out);
        }
        VclType::Checked { inner, pred } => {
            out.push(11);
            encode_type_alpha_canon_env(inner, env, out);
            encode_def_ref_env(*pred, env, out);
        }
        VclType::I64 => out.push(12),
        VclType::U32 => out.push(13),
        VclType::U8 => out.push(14),
        VclType::Bytes => out.push(15),
    }
}

fn encode_value_alpha_canon_env(val: &VclValue, env: &AdmittedEnv, out: &mut Vec<u8>) {
    match val {
        VclValue::Unit => out.push(0),
        VclValue::Bool(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        VclValue::Int(n) => {
            out.push(2);
            push_bytes(out, &n.to_signed_bytes_le());
        }
        VclValue::U64(u) => {
            out.push(3);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::Tuple(vs) => {
            out.push(4);
            push_usize(out, vs.len());
            for v in vs {
                encode_value_alpha_canon_env(v, env, out);
            }
        }
        VclValue::Option { elem_ty, value } => {
            out.push(5);
            encode_type_alpha_canon_env(elem_ty, env, out);
            match value {
                None => out.push(0),
                Some(v) => {
                    out.push(1);
                    encode_value_alpha_canon_env(v, env, out);
                }
            }
        }
        VclValue::List { elem_ty, items } => {
            out.push(6);
            encode_type_alpha_canon_env(elem_ty, env, out);
            push_usize(out, items.len());
            for i in items {
                encode_value_alpha_canon_env(i, env, out);
            }
        }
        VclValue::Map {
            key_ty,
            val_ty,
            entries,
        } => {
            out.push(7);
            encode_type_alpha_canon_env(key_ty, env, out);
            encode_type_alpha_canon_env(val_ty, env, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_value_alpha_canon_env(k, env, out);
                encode_value_alpha_canon_env(v, env, out);
            }
        }
        VclValue::Struct { id, fields } => {
            out.push(8);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_value_alpha_canon_env(f, env, out);
            }
        }
        VclValue::Enum {
            id,
            variant_idx,
            payload,
        } => {
            out.push(9);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_value_alpha_canon_env(p, env, out);
                }
            }
        }
        VclValue::Step {
            ret_ty,
            state_ty,
            is_return,
            payload,
        } => {
            out.push(10);
            encode_type_alpha_canon_env(ret_ty, env, out);
            encode_type_alpha_canon_env(state_ty, env, out);
            out.push(u8::from(*is_return));
            encode_value_alpha_canon_env(payload, env, out);
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => {
            out.push(11);
            encode_type_alpha_canon_env(inner_ty, env, out);
            encode_def_ref_env(*pred, env, out);
            encode_value_alpha_canon_env(value, env, out);
        }
        VclValue::I64(i) => {
            out.push(12);
            out.extend_from_slice(&i.to_le_bytes());
        }
        VclValue::U32(u) => {
            out.push(13);
            out.extend_from_slice(&u.to_le_bytes());
        }
        VclValue::U8(u) => {
            out.push(14);
            out.push(*u);
        }
        VclValue::Bytes(bs) => {
            out.push(15);
            push_bytes(out, bs);
        }
    }
}

fn encode_pattern_alpha_canon_env(
    pat: &VclPattern,
    env: &AdmittedEnv,
    bound: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match pat {
        VclPattern::Wildcard => out.push(0),
        VclPattern::Bind(vid) => {
            let idx = *next_idx;
            *next_idx += 1;
            bound.insert(*vid, idx);
            out.push(1);
            push_u32(out, idx);
        }
        VclPattern::Lit(v) => {
            out.push(2);
            encode_value_alpha_canon_env(v, env, out);
        }
        VclPattern::Tuple(ps) => {
            out.push(3);
            push_usize(out, ps.len());
            for p in ps {
                encode_pattern_alpha_canon_env(p, env, bound, next_idx, out);
            }
        }
        VclPattern::OptionSome(p) => {
            out.push(4);
            encode_pattern_alpha_canon_env(p, env, bound, next_idx, out);
        }
        VclPattern::OptionNone => out.push(5),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            out.push(6);
            push_u32(out, enum_id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_pattern_alpha_canon_env(p, env, bound, next_idx, out);
                }
            }
        }
        VclPattern::StepContinue(p) => {
            out.push(7);
            encode_pattern_alpha_canon_env(p, env, bound, next_idx, out);
        }
        VclPattern::StepReturn(p) => {
            out.push(8);
            encode_pattern_alpha_canon_env(p, env, bound, next_idx, out);
        }
    }
}

fn encode_term_alpha_canon_env(
    term: &VclTerm,
    env: &AdmittedEnv,
    bound: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match term {
        VclTerm::Lit { value, .. } => {
            out.push(0);
            encode_value_alpha_canon_env(value, env, out);
        }
        VclTerm::Var { id, .. } => {
            if let Some(&bidx) = bound.get(id) {
                out.push(1);
                push_u32(out, bidx);
            } else {
                out.push(2);
                push_u32(out, id.0);
            }
        }
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            out.push(3);
            encode_type_alpha_canon_env(ty, env, out);
            encode_term_alpha_canon_env(val, env, bound, next_idx, out);
            let idx = *next_idx;
            *next_idx += 1;
            let mut inner = bound.clone();
            inner.insert(*var, idx);
            encode_term_alpha_canon_env(body, env, &inner, next_idx, out);
        }
        VclTerm::Unary { op, expr, .. } => {
            out.push(4);
            out.push(match op {
                VclUnaryOp::Neg => 0,
                VclUnaryOp::Not => 1,
            });
            encode_term_alpha_canon_env(expr, env, bound, next_idx, out);
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            out.push(5);
            out.push(match op {
                VclBinOp::Add => 0,
                VclBinOp::Sub => 1,
                VclBinOp::Mul => 2,
                VclBinOp::Div => 3,
                VclBinOp::Mod => 4,
                VclBinOp::Eq => 5,
                VclBinOp::Ne => 6,
                VclBinOp::Lt => 7,
                VclBinOp::Le => 8,
                VclBinOp::Gt => 9,
                VclBinOp::Ge => 10,
            });
            encode_term_alpha_canon_env(lhs, env, bound, next_idx, out);
            encode_term_alpha_canon_env(rhs, env, bound, next_idx, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            out.push(6);
            encode_term_alpha_canon_env(cond, env, bound, next_idx, out);
            encode_term_alpha_canon_env(then_branch, env, bound, next_idx, out);
            encode_term_alpha_canon_env(else_branch, env, bound, next_idx, out);
        }
        VclTerm::Call { callee, args, .. } => {
            out.push(7);
            encode_def_ref_env(*callee, env, out);
            push_usize(out, args.len());
            for a in args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::TupleLit { items, .. } => {
            out.push(8);
            push_usize(out, items.len());
            for i in items {
                encode_term_alpha_canon_env(i, env, bound, next_idx, out);
            }
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            out.push(9);
            push_usize(out, *index);
            encode_term_alpha_canon_env(tuple, env, bound, next_idx, out);
        }
        VclTerm::SomeLit { elem_ty, value, .. } => {
            out.push(10);
            encode_type_alpha_canon_env(elem_ty, env, out);
            encode_term_alpha_canon_env(value, env, bound, next_idx, out);
        }
        VclTerm::NoneLit { elem_ty, .. } => {
            out.push(11);
            encode_type_alpha_canon_env(elem_ty, env, out);
        }
        VclTerm::ListLit { elem_ty, items, .. } => {
            out.push(12);
            encode_type_alpha_canon_env(elem_ty, env, out);
            push_usize(out, items.len());
            for i in items {
                encode_term_alpha_canon_env(i, env, bound, next_idx, out);
            }
        }
        VclTerm::ListCons { head, tail, .. } => {
            out.push(13);
            encode_term_alpha_canon_env(head, env, bound, next_idx, out);
            encode_term_alpha_canon_env(tail, env, bound, next_idx, out);
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            ..
        } => {
            out.push(14);
            encode_type_alpha_canon_env(key_ty, env, out);
            encode_type_alpha_canon_env(val_ty, env, out);
            push_usize(out, entries.len());
            for (k, v) in entries {
                encode_term_alpha_canon_env(k, env, bound, next_idx, out);
                encode_term_alpha_canon_env(v, env, bound, next_idx, out);
            }
        }
        VclTerm::StructLit { id, fields, .. } => {
            out.push(15);
            push_u32(out, id.0);
            push_usize(out, fields.len());
            for f in fields {
                encode_term_alpha_canon_env(f, env, bound, next_idx, out);
            }
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            out.push(16);
            push_usize(out, *field_idx);
            encode_term_alpha_canon_env(base, env, bound, next_idx, out);
        }
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            ..
        } => {
            out.push(17);
            push_u32(out, id.0);
            push_usize(out, *variant_idx);
            match payload {
                None => out.push(0),
                Some(p) => {
                    out.push(1);
                    encode_term_alpha_canon_env(p, env, bound, next_idx, out);
                }
            }
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            ..
        } => {
            out.push(18);
            encode_type_alpha_canon_env(ret_ty, env, out);
            encode_type_alpha_canon_env(state_ty, env, out);
            encode_term_alpha_canon_env(state, env, bound, next_idx, out);
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            ..
        } => {
            out.push(19);
            encode_type_alpha_canon_env(ret_ty, env, out);
            encode_type_alpha_canon_env(state_ty, env, out);
            encode_term_alpha_canon_env(value, env, bound, next_idx, out);
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            out.push(20);
            encode_term_alpha_canon_env(scrutinee, env, bound, next_idx, out);
            push_usize(out, arms.len());
            for arm in arms {
                let mut inner = bound.clone();
                encode_pattern_alpha_canon_env(&arm.pattern, env, &mut inner, next_idx, out);
                match &arm.guard {
                    None => out.push(0),
                    Some(g) => {
                        out.push(1);
                        encode_term_alpha_canon_env(g, env, &inner, next_idx, out);
                    }
                }
                encode_term_alpha_canon_env(&arm.body, env, &inner, next_idx, out);
            }
        }
        VclTerm::Container { op, .. } => {
            out.push(21);
            match op {
                VclContainerOp::ListConcat { lhs, rhs } => {
                    out.push(0);
                    encode_term_alpha_canon_env(lhs, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(rhs, env, bound, next_idx, out);
                }
                VclContainerOp::ListLen { list } => {
                    out.push(1);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                }
                VclContainerOp::ListGet { list, index } => {
                    out.push(2);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(index, env, bound, next_idx, out);
                }
                VclContainerOp::ListContains { list, elem } => {
                    out.push(3);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(elem, env, bound, next_idx, out);
                }
                VclContainerOp::ListPush { list, elem } => {
                    out.push(4);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(elem, env, bound, next_idx, out);
                }
                VclContainerOp::ListSumInt { list } => {
                    out.push(5);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                }
                VclContainerOp::MapLen { map } => {
                    out.push(6);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                }
                VclContainerOp::MapContains { map, key } => {
                    out.push(7);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(key, env, bound, next_idx, out);
                }
                VclContainerOp::MapGet { map, key } => {
                    out.push(8);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(key, env, bound, next_idx, out);
                }
                VclContainerOp::MapSet { map, key, val } => {
                    out.push(9);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(key, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(val, env, bound, next_idx, out);
                }
                VclContainerOp::MapRemove { map, key } => {
                    out.push(10);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(key, env, bound, next_idx, out);
                }
                VclContainerOp::MapKeys { map } => {
                    out.push(11);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                }
                VclContainerOp::MapValues { map } => {
                    out.push(12);
                    encode_term_alpha_canon_env(map, env, bound, next_idx, out);
                }
                VclContainerOp::BytesLen { bytes } => {
                    out.push(13);
                    encode_term_alpha_canon_env(bytes, env, bound, next_idx, out);
                }
                VclContainerOp::BytesIsEmpty { bytes } => {
                    out.push(14);
                    encode_term_alpha_canon_env(bytes, env, bound, next_idx, out);
                }
                VclContainerOp::BytesGet { bytes, index } => {
                    out.push(15);
                    encode_term_alpha_canon_env(bytes, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(index, env, bound, next_idx, out);
                }
                VclContainerOp::BytesSlice { bytes, start, end } => {
                    out.push(16);
                    encode_term_alpha_canon_env(bytes, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(start, env, bound, next_idx, out);
                    encode_term_alpha_canon_env(end, env, bound, next_idx, out);
                }
                VclContainerOp::BytesToList { bytes } => {
                    out.push(17);
                    encode_term_alpha_canon_env(bytes, env, bound, next_idx, out);
                }
                VclContainerOp::BytesFromList { list } => {
                    out.push(18);
                    encode_term_alpha_canon_env(list, env, bound, next_idx, out);
                }
            }
        }
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(22);
            encode_def_ref_env(*step_def, env, out);
            encode_term_alpha_canon_env(coll, env, bound, next_idx, out);
            encode_term_alpha_canon_env(init, env, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            ..
        } => {
            out.push(23);
            encode_def_ref_env(*step_def, env, out);
            encode_term_alpha_canon_env(coll, env, bound, next_idx, out);
            encode_term_alpha_canon_env(init, env, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            ..
        } => {
            out.push(24);
            encode_def_ref_env(*map_def, env, out);
            encode_term_alpha_canon_env(list, env, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            ..
        } => {
            out.push(25);
            encode_def_ref_env(*pred_def, env, out);
            encode_term_alpha_canon_env(list, env, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            out.push(26);
            encode_def_ref_env(*map_def, env, out);
            encode_term_alpha_canon_env(map, env, bound, next_idx, out);
            push_usize(out, env_args.len());
            for a in env_args {
                encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            }
        }
        VclTerm::CheckedCheck {
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(27);
            encode_type_alpha_canon_env(inner_ty, env, out);
            encode_def_ref_env(*pred, env, out);
            encode_term_alpha_canon_env(expr, env, bound, next_idx, out);
        }
        VclTerm::CheckedFromProved {
            inner_ty,
            pred,
            expr,
            ..
        } => {
            out.push(28);
            encode_type_alpha_canon_env(inner_ty, env, out);
            encode_def_ref_env(*pred, env, out);
            encode_term_alpha_canon_env(expr, env, bound, next_idx, out);
        }
        VclTerm::CheckedValue { expr, .. } => {
            out.push(29);
            encode_term_alpha_canon_env(expr, env, bound, next_idx, out);
        }
        VclTerm::IntCast {
            expr,
            from_ty,
            to_ty,
            checked,
            ..
        } => {
            out.push(30);
            encode_type_alpha_canon_env(from_ty, env, out);
            encode_type_alpha_canon_env(to_ty, env, out);
            out.push(u8::from(*checked));
            encode_term_alpha_canon_env(expr, env, bound, next_idx, out);
        }
    }
}

fn encode_prop_alpha_canon_env(
    prop: &VclProp,
    env: &AdmittedEnv,
    bound: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    out: &mut Vec<u8>,
) {
    match prop {
        VclProp::Eq(a, b) => {
            out.push(0);
            encode_term_alpha_canon_env(a, env, bound, next_idx, out);
            encode_term_alpha_canon_env(b, env, bound, next_idx, out);
        }
        VclProp::BoolTrue(t) => {
            out.push(1);
            encode_term_alpha_canon_env(t, env, bound, next_idx, out);
        }
        VclProp::Not(p) => {
            out.push(2);
            encode_prop_alpha_canon_env(p, env, bound, next_idx, out);
        }
        VclProp::And(a, b) => {
            out.push(3);
            encode_prop_alpha_canon_env(a, env, bound, next_idx, out);
            encode_prop_alpha_canon_env(b, env, bound, next_idx, out);
        }
        VclProp::Implies(a, b) => {
            out.push(4);
            encode_prop_alpha_canon_env(a, env, bound, next_idx, out);
            encode_prop_alpha_canon_env(b, env, bound, next_idx, out);
        }
        VclProp::Forall { var, ty, body } => {
            out.push(5);
            encode_type_alpha_canon_env(ty, env, out);
            let idx = *next_idx;
            *next_idx += 1;
            let mut inner = bound.clone();
            inner.insert(*var, idx);
            encode_prop_alpha_canon_env(body, env, &inner, next_idx, out);
        }
    }
}

/// Compute a deterministic alpha-invariant SHA-256 digest of a `ProofObligation`
/// covering `VCL_VERSION`, obligation identity (kind, contract/version, law, target/version),
/// target semantic digest, admitted environment digest, and the alpha-normalized closed goal.
pub fn compute_obligation_digest(env: &AdmittedEnv, obligation: &ProofObligation) -> String {
    let mut buf = Vec::new();
    push_bytes(&mut buf, VCL_VERSION.as_bytes());
    push_bytes(&mut buf, b":obligation:");
    buf.push(match obligation.id.property_kind {
        PropertyKind::ContractLaw => 0,
        PropertyKind::UserTheorem => 1,
        PropertyKind::ContractEnsures => 2,
        PropertyKind::AdapterOk => 3,
        PropertyKind::CheckerSoundness => 4,
        PropertyKind::CheckedConstruct => 5,
    });
    push_bytes(&mut buf, obligation.id.target_name.as_bytes());
    match &obligation.id.target_version {
        None => buf.push(0),
        Some(v) => {
            buf.push(1);
            push_bytes(&mut buf, v.as_bytes());
        }
    }
    push_bytes(&mut buf, obligation.id.contract_name.as_bytes());
    match &obligation.id.contract_version {
        None => buf.push(0),
        Some(v) => {
            buf.push(1);
            push_bytes(&mut buf, v.as_bytes());
        }
    }
    push_bytes(&mut buf, obligation.id.law_name.as_bytes());
    encode_def_ref_env(obligation.target_def, env, &mut buf);
    push_bytes(&mut buf, env.env_digest().as_bytes());

    let mut next_idx = 0u32;
    let empty = BTreeMap::new();
    encode_prop_alpha_canon_env(&obligation.goal, env, &empty, &mut next_idx, &mut buf);

    let mut hasher = Sha256::new();
    hasher.update(&buf);
    hex_encode(&hasher.finalize())
}

// -----------------------------------------------------------------------------
// Path-Exact `CheckedConstruct` Verification Conditions & Two-Stage Admission
// -----------------------------------------------------------------------------

fn find_site_pred_in_term(root: &VclTerm, target_site_id: u32) -> Option<DefId> {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::CheckedFromProved {
                site_id,
                pred,
                expr,
                ..
            } => {
                if *site_id == target_site_id {
                    return Some(*pred);
                }
                stack.push(expr);
            }
            VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {}
            VclTerm::Let { val, body, .. } => {
                stack.push(body);
                stack.push(val);
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::SomeLit { value: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
            | VclTerm::StepContinue { state: expr, .. }
            | VclTerm::StepReturn { value: expr, .. }
            | VclTerm::CheckedCheck { expr, .. }
            | VclTerm::CheckedValue { expr, .. }
            | VclTerm::IntCast { expr, .. } => stack.push(expr),
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
                stack.push(cond);
            }
            VclTerm::Call { args, .. }
            | VclTerm::TupleLit { items: args, .. }
            | VclTerm::ListLit { items: args, .. }
            | VclTerm::StructLit { fields: args, .. } => {
                for a in args.iter().rev() {
                    stack.push(a);
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries.iter().rev() {
                    stack.push(v);
                    stack.push(k);
                }
            }
            VclTerm::EnumLit {
                payload: Some(p), ..
            } => stack.push(p),
            VclTerm::EnumLit { payload: None, .. } => {}
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                for arm in arms.iter().rev() {
                    stack.push(&arm.body);
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                }
                stack.push(scrutinee);
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListConcat { lhs: a, rhs: b }
                | VclContainerOp::ListGet { list: a, index: b }
                | VclContainerOp::ListContains { list: a, elem: b }
                | VclContainerOp::ListPush { list: a, elem: b }
                | VclContainerOp::MapContains { map: a, key: b }
                | VclContainerOp::MapGet { map: a, key: b }
                | VclContainerOp::MapRemove { map: a, key: b } => {
                    stack.push(b);
                    stack.push(a);
                }
                VclContainerOp::ListLen { list: a }
                | VclContainerOp::ListSumInt { list: a }
                | VclContainerOp::MapLen { map: a }
                | VclContainerOp::MapKeys { map: a }
                | VclContainerOp::MapValues { map: a }
                | VclContainerOp::BytesLen { bytes: a }
                | VclContainerOp::BytesIsEmpty { bytes: a }
                | VclContainerOp::BytesToList { bytes: a }
                | VclContainerOp::BytesFromList { list: a } => stack.push(a),
                VclContainerOp::BytesGet { bytes: a, index: b } => {
                    stack.push(b);
                    stack.push(a);
                }
                VclContainerOp::MapSet { map, key, val }
                | VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                } => {
                    stack.push(val);
                    stack.push(key);
                    stack.push(map);
                }
            },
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
                for a in env_args.iter().rev() {
                    stack.push(a);
                }
                stack.push(init);
                stack.push(coll);
            }
            VclTerm::ListMap { list, env_args, .. }
            | VclTerm::ListFilter { list, env_args, .. }
            | VclTerm::MapMapValues {
                map: list,
                env_args,
                ..
            } => {
                for a in env_args.iter().rev() {
                    stack.push(a);
                }
                stack.push(list);
            }
        }
    }
    None
}

/// Build the path-exact verification condition term for `CheckedFromProved { site_id, .. }`
/// inside `root` in a single O(N) post-order heap-stack pass.
fn build_site_vc_term(root: &VclTerm, target_site_id: u32) -> Option<VclTerm> {
    enum Task<'a> {
        Visit(&'a VclTerm),
        Build(&'a VclTerm, usize),
    }

    fn combine_vcs(vcs: impl IntoIterator<Item = Option<VclTerm>>) -> Option<VclTerm> {
        let mut acc: Option<VclTerm> = None;
        for item in vcs.into_iter().flatten() {
            acc = Some(match acc {
                None => item,
                Some(prev) => VclTerm::and_short_circuit(prev, item, None),
            });
        }
        acc
    }

    let mut work: Vec<Task<'_>> = vec![Task::Visit(root)];
    let mut results: Vec<Option<VclTerm>> = Vec::new();

    while let Some(task) = work.pop() {
        match task {
            Task::Visit(term) => match term {
                VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {
                    results.push(None);
                }
                VclTerm::Let { val, body, .. } => {
                    work.push(Task::Build(term, 2));
                    work.push(Task::Visit(body));
                    work.push(Task::Visit(val));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    work.push(Task::Build(term, 3));
                    work.push(Task::Visit(else_branch));
                    work.push(Task::Visit(then_branch));
                    work.push(Task::Visit(cond));
                }
                VclTerm::Match {
                    scrutinee, arms, ..
                } => {
                    let count = 1 + arms
                        .iter()
                        .map(|a| 1 + usize::from(a.guard.is_some()))
                        .sum::<usize>();
                    work.push(Task::Build(term, count));
                    for arm in arms.iter().rev() {
                        work.push(Task::Visit(&arm.body));
                        if let Some(g) = &arm.guard {
                            work.push(Task::Visit(g));
                        }
                    }
                    work.push(Task::Visit(scrutinee));
                }
                VclTerm::CheckedFromProved { expr, .. }
                | VclTerm::CheckedCheck { expr, .. }
                | VclTerm::CheckedValue { expr, .. }
                | VclTerm::IntCast { expr, .. }
                | VclTerm::Unary { expr, .. }
                | VclTerm::TupleProj { tuple: expr, .. }
                | VclTerm::SomeLit { value: expr, .. }
                | VclTerm::FieldProj { base: expr, .. }
                | VclTerm::StepContinue { state: expr, .. }
                | VclTerm::StepReturn { value: expr, .. } => {
                    work.push(Task::Build(term, 1));
                    work.push(Task::Visit(expr));
                }
                VclTerm::EnumLit { payload, .. } => match payload {
                    Some(p) => {
                        work.push(Task::Build(term, 1));
                        work.push(Task::Visit(p));
                    }
                    None => results.push(None),
                },
                VclTerm::Binary { lhs, rhs, .. }
                | VclTerm::ListCons {
                    head: lhs,
                    tail: rhs,
                    ..
                } => {
                    work.push(Task::Build(term, 2));
                    work.push(Task::Visit(rhs));
                    work.push(Task::Visit(lhs));
                }
                VclTerm::Call { args, .. }
                | VclTerm::TupleLit { items: args, .. }
                | VclTerm::ListLit { items: args, .. }
                | VclTerm::StructLit { fields: args, .. } => {
                    work.push(Task::Build(term, args.len()));
                    for a in args.iter().rev() {
                        work.push(Task::Visit(a));
                    }
                }
                VclTerm::MapLit { entries, .. } => {
                    work.push(Task::Build(term, entries.len() * 2));
                    for (k, v) in entries.iter().rev() {
                        work.push(Task::Visit(v));
                        work.push(Task::Visit(k));
                    }
                }
                VclTerm::Container { op, .. } => match op {
                    VclContainerOp::ListLen { list: a }
                    | VclContainerOp::ListSumInt { list: a }
                    | VclContainerOp::MapLen { map: a }
                    | VclContainerOp::MapKeys { map: a }
                    | VclContainerOp::MapValues { map: a }
                    | VclContainerOp::BytesLen { bytes: a }
                    | VclContainerOp::BytesIsEmpty { bytes: a }
                    | VclContainerOp::BytesToList { bytes: a }
                    | VclContainerOp::BytesFromList { list: a } => {
                        work.push(Task::Build(term, 1));
                        work.push(Task::Visit(a));
                    }
                    VclContainerOp::ListConcat { lhs: a, rhs: b }
                    | VclContainerOp::ListGet { list: a, index: b }
                    | VclContainerOp::ListContains { list: a, elem: b }
                    | VclContainerOp::ListPush { list: a, elem: b }
                    | VclContainerOp::MapContains { map: a, key: b }
                    | VclContainerOp::MapGet { map: a, key: b }
                    | VclContainerOp::MapRemove { map: a, key: b }
                    | VclContainerOp::BytesGet { bytes: a, index: b } => {
                        work.push(Task::Build(term, 2));
                        work.push(Task::Visit(b));
                        work.push(Task::Visit(a));
                    }
                    VclContainerOp::MapSet { map, key, val }
                    | VclContainerOp::BytesSlice {
                        bytes: map,
                        start: key,
                        end: val,
                    } => {
                        work.push(Task::Build(term, 3));
                        work.push(Task::Visit(val));
                        work.push(Task::Visit(key));
                        work.push(Task::Visit(map));
                    }
                },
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
                    work.push(Task::Build(term, 2 + env_args.len()));
                    for a in env_args.iter().rev() {
                        work.push(Task::Visit(a));
                    }
                    work.push(Task::Visit(init));
                    work.push(Task::Visit(coll));
                }
                VclTerm::ListMap { list, env_args, .. }
                | VclTerm::ListFilter { list, env_args, .. }
                | VclTerm::MapMapValues {
                    map: list,
                    env_args,
                    ..
                } => {
                    work.push(Task::Build(term, 1 + env_args.len()));
                    for a in env_args.iter().rev() {
                        work.push(Task::Visit(a));
                    }
                    work.push(Task::Visit(list));
                }
            },
            Task::Build(term, count) => {
                let start = results.len() - count;
                let mut children: Vec<Option<VclTerm>> = results.drain(start..).collect();
                let built = match term {
                    VclTerm::CheckedFromProved {
                        site_id,
                        pred,
                        expr,
                        ..
                    } => {
                        let expr_vc = children.pop().unwrap();
                        if *site_id == target_site_id {
                            let call = VclTerm::Call {
                                callee: *pred,
                                args: vec![(**expr).clone()],
                                origin: None,
                            };
                            combine_vcs([expr_vc, Some(call)])
                        } else {
                            expr_vc
                        }
                    }
                    VclTerm::Let { var, ty, val, .. } => {
                        let body_vc = children.pop().unwrap();
                        let val_vc = children.pop().unwrap();
                        match (val_vc, body_vc) {
                            (None, None) => None,
                            (Some(v_vc), None) => Some(v_vc),
                            (None, Some(b_vc)) => Some(VclTerm::Let {
                                var: *var,
                                ty: ty.clone(),
                                val: val.clone(),
                                body: Box::new(b_vc),
                                origin: None,
                            }),
                            (Some(v_vc), Some(b_vc)) => Some(VclTerm::and_short_circuit(
                                v_vc,
                                VclTerm::Let {
                                    var: *var,
                                    ty: ty.clone(),
                                    val: val.clone(),
                                    body: Box::new(b_vc),
                                    origin: None,
                                },
                                None,
                            )),
                        }
                    }
                    VclTerm::If { cond, .. } => {
                        let else_vc = children.pop().unwrap();
                        let then_vc = children.pop().unwrap();
                        let cond_vc = children.pop().unwrap();
                        if then_vc.is_none() && else_vc.is_none() {
                            cond_vc
                        } else {
                            let branch_if = VclTerm::If {
                                cond: cond.clone(),
                                then_branch: Box::new(
                                    then_vc.unwrap_or_else(|| VclTerm::bool_lit(true)),
                                ),
                                else_branch: Box::new(
                                    else_vc.unwrap_or_else(|| VclTerm::bool_lit(true)),
                                ),
                                origin: None,
                            };
                            combine_vcs([cond_vc, Some(branch_if)])
                        }
                    }
                    VclTerm::Match {
                        scrutinee, arms, ..
                    } => {
                        let mut it = children.into_iter();
                        let scrut_vc = it.next().unwrap();
                        let mut arm_pairs: Vec<(Option<VclTerm>, Option<VclTerm>)> =
                            Vec::with_capacity(arms.len());
                        let mut any_arm_vc = false;
                        for arm in arms {
                            let g_vc = if arm.guard.is_some() {
                                it.next().unwrap()
                            } else {
                                None
                            };
                            let b_vc = it.next().unwrap();
                            if g_vc.is_some() || b_vc.is_some() {
                                any_arm_vc = true;
                            }
                            arm_pairs.push((g_vc, b_vc));
                        }
                        if !any_arm_vc {
                            scrut_vc
                        } else {
                            let mut new_arms = Vec::with_capacity(arms.len());
                            for (arm, (g_vc, b_vc)) in arms.iter().zip(arm_pairs) {
                                let (new_guard, new_body) = match (g_vc, b_vc) {
                                    (None, None) => (arm.guard.clone(), VclTerm::bool_lit(true)),
                                    (None, Some(b)) => (arm.guard.clone(), b),
                                    (Some(g), None) => (None, g),
                                    (Some(g), Some(b)) => {
                                        let orig_g = arm.guard.clone().unwrap();
                                        (
                                            None,
                                            VclTerm::and_short_circuit(
                                                g,
                                                VclTerm::If {
                                                    cond: Box::new(orig_g),
                                                    then_branch: Box::new(b),
                                                    else_branch: Box::new(VclTerm::bool_lit(true)),
                                                    origin: None,
                                                },
                                                None,
                                            ),
                                        )
                                    }
                                };
                                new_arms.push(VclMatchArm {
                                    pattern: arm.pattern.clone(),
                                    guard: new_guard,
                                    body: new_body,
                                });
                            }
                            let match_vc = VclTerm::Match {
                                scrutinee: scrutinee.clone(),
                                arms: new_arms,
                                origin: None,
                            };
                            combine_vcs([scrut_vc, Some(match_vc)])
                        }
                    }
                    _ => combine_vcs(children),
                };
                results.push(built);
            }
        }
    }

    debug_assert_eq!(results.len(), 1);
    results.pop().unwrap()
}

/// Construct the closed, path-exact verification condition proposition for
/// `CheckedFromProved { site_id, .. }` inside `def`:
/// `forall params. (def.requires =>) BoolTrue(vc_term(def.body, site_id))`.
pub fn checked_site_vc_prop(def: &VclDef, site_id: u32) -> Result<VclProp, KernelError> {
    let mut prop = if let Some(vc_body) = build_site_vc_term(&def.body, site_id) {
        let mut p = VclProp::BoolTrue(vc_body);
        if let Some(req) = &def.requires {
            p = VclProp::Implies(Box::new(VclProp::BoolTrue(req.clone())), Box::new(p));
        }
        p
    } else if let Some(req) = &def.requires
        && let Some(vc_req) = build_site_vc_term(req, site_id)
    {
        VclProp::BoolTrue(vc_req)
    } else {
        return Err(KernelError::GoalBindingMismatch {
            reason: format!(
                "CheckedFromProved site #{site_id} does not exist in '{}'",
                def.name
            ),
        });
    };

    for (vid, _, ty) in def.params.iter().rev() {
        prop = VclProp::Forall {
            var: *vid,
            ty: ty.clone(),
            body: Box::new(prop),
        };
    }
    Ok(prop)
}

#[allow(clippy::too_many_arguments)]
fn discover_unproved_sites_in_term(
    def: &VclDef,
    term: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
    admitted_prefix: Option<&AdmittedEnv>,
    probing_verified: &mut BTreeSet<(DefId, u32)>,
    out_sites: &mut BTreeMap<u32, (DefId, Option<SourceOrigin>)>,
) -> Result<(), KernelError> {
    loop {
        match check_domain_with_sites(
            &def.name,
            term,
            scope,
            facts,
            reg,
            Some(def.id),
            probing_verified,
            admitted_prefix,
            false,
        ) {
            Ok(()) => return Ok(()),
            Err(KernelError::UnresolvedCheckedConstruct {
                site_id, origin, ..
            }) => {
                let pred_id = find_site_pred_in_term(term, site_id).ok_or_else(|| {
                    KernelError::GoalBindingMismatch {
                        reason: format!(
                            "CheckedFromProved site #{site_id} reported in '{}' was not found",
                            def.name
                        ),
                    }
                })?;
                if !probing_verified.insert((def.id, site_id)) {
                    return Err(KernelError::UnresolvedCheckedConstruct {
                        def: def.name.clone(),
                        pred: reg
                            .defs
                            .get(&pred_id)
                            .map(|d| d.name.clone())
                            .unwrap_or_else(|| format!("Def#{}", pred_id.0)),
                        site_id,
                        origin,
                    });
                }
                out_sites.insert(site_id, (pred_id, origin));
            }
            Err(other_err) => return Err(other_err),
        }
    }
}

type UnprovedSitesScan = (AdmittedEnv, Vec<(DefId, String, u32, DefId, VclProp)>);

fn scan_env_prefix_and_unproved_sites(env: &VclEnv) -> Result<UnprovedSitesScan, KernelError> {
    let (reg, topo_order, dep_map) = build_registry_and_topo(env)?;

    let mut partial_admitted = AdmittedEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: reg.structs.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        enums: reg.enums.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        defs: BTreeMap::new(),
        env_digest: String::new(),
    };
    let mut prefix_digests: BTreeMap<DefId, String> = BTreeMap::new();
    let mut all_unproved: Vec<(DefId, String, u32, DefId, VclProp)> = Vec::new();

    for id in topo_order {
        let def = reg.defs[&id];
        let deps_admitted = dep_map[&id]
            .iter()
            .all(|d| partial_admitted.defs.contains_key(d));
        let val_preds_admitted = value_preds_all_admitted_in_def(def, &partial_admitted);
        let reg_for_def = if deps_admitted || val_preds_admitted {
            reg.with_admitted(&partial_admitted)
        } else {
            reg.clone()
        };
        let prefix_opt = if deps_admitted {
            Some(&partial_admitted)
        } else {
            None
        };

        let (scope, mut base_facts) = prepare_def_scope_and_base_facts(def, &reg_for_def)?;
        let mut probing_verified = BTreeSet::new();
        let mut def_unproved: BTreeMap<u32, (DefId, Option<SourceOrigin>)> = BTreeMap::new();

        if let Some(req) = &def.requires {
            let req_ty = typecheck_term(req, &scope, &reg_for_def, &def.name)?;
            if req_ty != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("requires of '{}'", def.name),
                    expected: "Bool".to_string(),
                    actual: req_ty.to_string(),
                    origin: req.origin().cloned(),
                });
            }
            discover_unproved_sites_in_term(
                def,
                req,
                &scope,
                &base_facts,
                &reg_for_def,
                prefix_opt,
                &mut probing_verified,
                &mut def_unproved,
            )?;
            base_facts = base_facts.with_true_cond(req);
        }

        let body_ty = typecheck_term(&def.body, &scope, &reg_for_def, &def.name)?;
        if body_ty != def.ret_ty {
            return Err(KernelError::TypeMismatch {
                context: format!("body of '{}'", def.name),
                expected: def.ret_ty.to_string(),
                actual: body_ty.to_string(),
                origin: def.body.origin().cloned(),
            });
        }
        discover_unproved_sites_in_term(
            def,
            &def.body,
            &scope,
            &base_facts,
            &reg_for_def,
            prefix_opt,
            &mut probing_verified,
            &mut def_unproved,
        )?;

        if def_unproved.is_empty() && deps_admitted {
            let digest = compute_def_digest(def, &prefix_digests, &reg);
            prefix_digests.insert(id, digest.clone());
            partial_admitted.defs.insert(
                id,
                AdmittedDef {
                    def: (*def).clone(),
                    digest,
                },
            );
        } else {
            for (site_id, (pred_id, _)) in def_unproved {
                let vc_prop = checked_site_vc_prop(def, site_id)?;
                all_unproved.push((def.id, def.name.clone(), site_id, pred_id, vc_prop));
            }
        }
    }

    partial_admitted.env_digest = compute_env_digest(env, &reg, &prefix_digests);
    Ok((partial_admitted, all_unproved))
}

/// Discover all `CheckedFromProved` sites in `env` that are NOT automatically discharged by
/// `PathFacts` or closed evaluation, returning `(def_id, def_name, site_id, pred_id, vc_prop)`
/// in topological definition order and ascending `site_id` order while immediately failing on
/// any non-`UnresolvedCheckedConstruct` kernel error.
#[allow(clippy::type_complexity)]
pub fn unproved_checked_sites_in_env(
    env: &VclEnv,
) -> Result<Vec<(DefId, String, u32, DefId, VclProp)>, KernelError> {
    let (_, unproved) = scan_env_prefix_and_unproved_sites(env)?;
    Ok(unproved)
}

/// Admit the maximal self-contained topological prefix of `env` that requires no external
/// `CheckedConstruct` proofs, while still validating types, acyclicity, and non-`CheckedConstruct`
/// domain checks across the entire `env`.
pub fn admit_prefix_for_obligations(env: &VclEnv) -> Result<AdmittedEnv, KernelError> {
    let (prefix, _) = scan_env_prefix_and_unproved_sites(env)?;
    Ok(prefix)
}

fn collect_step_lemma_refs(root: &ProofStep, out: &mut BTreeSet<String>) {
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        match step {
            ProofStep::Refl(_)
            | ProofStep::EvalEq { .. }
            | ProofStep::StepReduce { .. }
            | ProofStep::Assume(_)
            | ProofStep::LinearArith { .. }
            | ProofStep::CheckedPred(_) => {}
            ProofStep::UseLemma { name, .. } => {
                out.insert(name.clone());
            }
            ProofStep::Sym(p)
            | ProofStep::BoolTrueIntro(p)
            | ProofStep::BoolTrueElim(p)
            | ProofStep::BoolEqElim(p)
            | ProofStep::BoolEqIntro(p)
            | ProofStep::AndElimLeft(p)
            | ProofStep::AndElimRight(p)
            | ProofStep::ImplIntro { body: p, .. }
            | ProofStep::ForallIntro { body: p, .. }
            | ProofStep::ForallElim {
                forall_proof: p, ..
            }
            | ProofStep::NotIntro {
                proof_of_false: p, ..
            }
            | ProofStep::ByContradiction {
                proof_of_false: p, ..
            } => stack.push(p),
            ProofStep::Trans(a, b)
            | ProofStep::AndIntro(a, b)
            | ProofStep::ModusPonens { imp: a, ant: b }
            | ProofStep::Cut {
                proof: a, cont: b, ..
            }
            | ProofStep::Contradiction {
                hyp_a: a, hyp_b: b, ..
            }
            | ProofStep::IntAntisym {
                le_proof: a,
                ge_proof: b,
            }
            | ProofStep::CaseSplit {
                then_proof: a,
                else_proof: b,
                ..
            }
            | ProofStep::Rewrite {
                eq_proof: a,
                base_proof: b,
                ..
            }
            | ProofStep::ListInduct {
                base: a, step: b, ..
            }
            | ProofStep::MapInduct {
                base: a, step: b, ..
            } => {
                stack.push(b);
                stack.push(a);
            }
            ProofStep::Cong { holes, .. } => {
                for (_, p) in holes {
                    stack.push(p);
                }
            }
            ProofStep::MatchSplit { arms, .. } => {
                for arm in arms {
                    stack.push(&arm.proof);
                }
            }
            ProofStep::DefUnfold { precond_proofs, .. } => {
                for p in precond_proofs {
                    stack.push(p);
                }
            }
        }
    }
}

fn collect_prop_def_refs(prop: &VclProp, reg: &TypeRegistry<'_>, out: &mut Vec<DefId>) {
    match prop {
        VclProp::Eq(a, b) => {
            crate::admit::collect_callees(a, out);
            crate::admit::collect_callees(b, out);
        }
        VclProp::BoolTrue(t) => crate::admit::collect_callees(t, out),
        VclProp::Not(p) => collect_prop_def_refs(p, reg, out),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_prop_def_refs(a, reg, out);
            collect_prop_def_refs(b, reg, out);
        }
        VclProp::Forall { ty, body, .. } => {
            let dummy = VclDef {
                id: DefId(0),
                name: String::new(),
                version: None,
                params: Vec::new(),
                ret_ty: ty.clone(),
                requires: None,
                body: VclTerm::unit_lit(),
                origin: None,
            };
            collect_def_deps(&dummy, reg, out);
            collect_prop_def_refs(body, reg, out);
        }
    }
}

fn collect_step_def_refs(root: &ProofStep, reg: &TypeRegistry<'_>, out: &mut Vec<DefId>) {
    let mut stack = vec![root];
    while let Some(step) = stack.pop() {
        match step {
            ProofStep::Refl(t) | ProofStep::CheckedPred(t) => {
                crate::admit::collect_callees(t, out);
            }
            ProofStep::EvalEq { lhs, rhs }
            | ProofStep::StepReduce {
                from: lhs, to: rhs, ..
            } => {
                crate::admit::collect_callees(lhs, out);
                crate::admit::collect_callees(rhs, out);
            }
            ProofStep::Assume(_) => {}
            ProofStep::UseLemma { args, .. } => {
                for a in args {
                    crate::admit::collect_callees(a, out);
                }
            }
            ProofStep::DefUnfold {
                callee,
                args,
                precond_proofs,
            } => {
                out.push(*callee);
                for a in args {
                    crate::admit::collect_callees(a, out);
                }
                for p in precond_proofs {
                    stack.push(p);
                }
            }
            ProofStep::Sym(p)
            | ProofStep::BoolTrueIntro(p)
            | ProofStep::BoolTrueElim(p)
            | ProofStep::BoolEqElim(p)
            | ProofStep::BoolEqIntro(p)
            | ProofStep::AndElimLeft(p)
            | ProofStep::AndElimRight(p) => stack.push(p),
            ProofStep::ImplIntro {
                antecedent, body, ..
            } => {
                collect_prop_def_refs(antecedent, reg, out);
                stack.push(body);
            }
            ProofStep::ForallIntro { ty, body, .. } => {
                let dummy = VclDef {
                    id: DefId(0),
                    name: String::new(),
                    version: None,
                    params: Vec::new(),
                    ret_ty: ty.clone(),
                    requires: None,
                    body: VclTerm::unit_lit(),
                    origin: None,
                };
                collect_def_deps(&dummy, reg, out);
                stack.push(body);
            }
            ProofStep::ForallElim {
                forall_proof,
                witness,
            } => {
                crate::admit::collect_callees(witness, out);
                stack.push(forall_proof);
            }
            ProofStep::NotIntro {
                prop,
                proof_of_false,
                ..
            }
            | ProofStep::ByContradiction {
                target: prop,
                proof_of_false,
                ..
            } => {
                collect_prop_def_refs(prop, reg, out);
                stack.push(proof_of_false);
            }
            ProofStep::Trans(a, b)
            | ProofStep::AndIntro(a, b)
            | ProofStep::ModusPonens { imp: a, ant: b }
            | ProofStep::IntAntisym {
                le_proof: a,
                ge_proof: b,
            } => {
                stack.push(b);
                stack.push(a);
            }
            ProofStep::Cut {
                prop, proof, cont, ..
            } => {
                collect_prop_def_refs(prop, reg, out);
                stack.push(cont);
                stack.push(proof);
            }
            ProofStep::Contradiction {
                hyp_a,
                hyp_b,
                target,
            } => {
                collect_prop_def_refs(target, reg, out);
                stack.push(hyp_b);
                stack.push(hyp_a);
            }
            ProofStep::CaseSplit {
                cond,
                then_proof,
                else_proof,
                ..
            } => {
                crate::admit::collect_callees(cond, out);
                stack.push(else_proof);
                stack.push(then_proof);
            }
            ProofStep::Rewrite {
                eq_proof,
                base_proof,
                result_prop,
                ..
            } => {
                collect_prop_def_refs(result_prop, reg, out);
                stack.push(base_proof);
                stack.push(eq_proof);
            }
            ProofStep::LinearArith { goal, .. } => collect_prop_def_refs(goal, reg, out),
            ProofStep::ListInduct {
                elem_ty,
                predicate,
                base,
                step,
                ..
            } => {
                let dummy = VclDef {
                    id: DefId(0),
                    name: String::new(),
                    version: None,
                    params: Vec::new(),
                    ret_ty: elem_ty.clone(),
                    requires: None,
                    body: VclTerm::unit_lit(),
                    origin: None,
                };
                collect_def_deps(&dummy, reg, out);
                collect_prop_def_refs(predicate, reg, out);
                stack.push(step);
                stack.push(base);
            }
            ProofStep::MapInduct {
                key_ty,
                val_ty,
                predicate,
                base,
                step,
                ..
            } => {
                let dummy = VclDef {
                    id: DefId(0),
                    name: String::new(),
                    version: None,
                    params: vec![(VarId(0), String::new(), key_ty.clone())],
                    ret_ty: val_ty.clone(),
                    requires: None,
                    body: VclTerm::unit_lit(),
                    origin: None,
                };
                collect_def_deps(&dummy, reg, out);
                collect_prop_def_refs(predicate, reg, out);
                stack.push(step);
                stack.push(base);
            }
            ProofStep::Cong { template, holes } => {
                crate::admit::collect_callees(template, out);
                for (_, p) in holes {
                    stack.push(p);
                }
            }
            ProofStep::MatchSplit { scrutinee, arms } => {
                crate::admit::collect_callees(scrutinee, out);
                for arm in arms {
                    stack.push(&arm.proof);
                }
            }
        }
    }
}

/// Two-stage topological environment admission + universal proof verification:
/// 1. Processes `env` definitions in topological order, rejecting any non-`UnresolvedCheckedConstruct`
///    error immediately.
/// 2. For any definition `d` with un-auto-discharged `CheckedFromProved` sites `k_1 < ... < k_m`,
///    verifies each matching `CheckedConstruct` theorem strictly inside `partial_admitted` (which
///    contains ONLY definitions strictly earlier than `d`, blocking circular self-unfolding!) before
///    admitting `d` into `partial_admitted`.
/// 3. Once all definitions in `env` are admitted into `full_admitted`, verifies the entire
///    `proof_module` against `obligations` inside `full_admitted` to mint final certificates.
pub fn admit_env_with_proof_module(
    env: &VclEnv,
    obligations: &[ProofObligation],
    proof_module: &ProofModule,
    max_eval_steps: u64,
    proof_source: &str,
) -> Result<(AdmittedEnv, Vec<UniversalCertificate>), KernelError> {
    let (reg, topo_order, _) = build_registry_and_topo(env)?;

    // Reject helper_def DefId collisions upfront.
    let mut helper_by_id: BTreeMap<DefId, &VclDef> = BTreeMap::new();
    for helper in &proof_module.helper_defs {
        if reg.defs.contains_key(&helper.id) || helper_by_id.insert(helper.id, helper).is_some() {
            return Err(KernelError::ProofRejected {
                theorem: proof_module.module_name.clone(),
                reason: format!(
                    "helper definition '{}' collides with existing DefId({})",
                    helper.name, helper.id.0
                ),
            });
        }
    }

    // Index lemmas in declaration order, rejecting duplicate lemma names upfront.
    let mut lemma_index: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, lemma) in proof_module.lemmas.iter().enumerate() {
        if lemma_index.insert(lemma.name.as_str(), idx).is_some() {
            return Err(KernelError::ProofRejected {
                theorem: lemma.name.clone(),
                reason: format!("duplicate lemma name '{}'", lemma.name),
            });
        }
    }

    // Reject duplicate theorem_ids upfront.
    let mut seen_thm_ids = BTreeSet::new();
    for thm in &proof_module.theorems {
        if !seen_thm_ids.insert(thm.theorem_id.as_str()) {
            return Err(KernelError::ProofRejected {
                theorem: thm.theorem_id.clone(),
                reason: format!("duplicate theorem_id '{}'", thm.theorem_id),
            });
        }
    }

    let mut partial_admitted = AdmittedEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: reg.structs.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        enums: reg.enums.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        defs: BTreeMap::new(),
        env_digest: String::new(),
    };
    let mut def_digests: BTreeMap<DefId, String> = BTreeMap::new();
    let mut verified_sites: BTreeSet<(DefId, u32)> = BTreeSet::new();
    let mut synthesized_checked_obs: Vec<ProofObligation> = Vec::new();

    for id in topo_order {
        let def = reg.defs[&id];
        let reg_with_adm = reg.with_admitted(&partial_admitted);
        let (scope, mut base_facts) = prepare_def_scope_and_base_facts(def, &reg_with_adm)?;

        let mut probing_verified = BTreeSet::new();
        let mut def_unproved: BTreeMap<u32, (DefId, Option<SourceOrigin>)> = BTreeMap::new();

        if let Some(req) = &def.requires {
            let req_ty = typecheck_term(req, &scope, &reg_with_adm, &def.name)?;
            if req_ty != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("requires of '{}'", def.name),
                    expected: "Bool".to_string(),
                    actual: req_ty.to_string(),
                    origin: req.origin().cloned(),
                });
            }
            discover_unproved_sites_in_term(
                def,
                req,
                &scope,
                &base_facts,
                &reg_with_adm,
                Some(&partial_admitted),
                &mut probing_verified,
                &mut def_unproved,
            )?;
            base_facts = base_facts.with_true_cond(req);
        }

        let body_ty = typecheck_term(&def.body, &scope, &reg_with_adm, &def.name)?;
        if body_ty != def.ret_ty {
            return Err(KernelError::TypeMismatch {
                context: format!("body of '{}'", def.name),
                expected: def.ret_ty.to_string(),
                actual: body_ty.to_string(),
                origin: def.body.origin().cloned(),
            });
        }
        discover_unproved_sites_in_term(
            def,
            &def.body,
            &scope,
            &base_facts,
            &reg_with_adm,
            Some(&partial_admitted),
            &mut probing_verified,
            &mut def_unproved,
        )?;

        let precomputed_digest = compute_def_digest(def, &def_digests, &reg);

        if !def_unproved.is_empty() {
            // Verify every un-auto-discharged site `k_1 < ... < k_m` strictly inside `partial_admitted`
            // (which does NOT contain `def` itself, blocking circular self-unfolding!).
            let mut proved_local_sites: BTreeSet<u32> = BTreeSet::new();
            for (&site_id, (pred_id, site_origin)) in &def_unproved {
                let vc_prop = checked_site_vc_prop(def, site_id)?;
                let law_name = format!("checked_{site_id}");
                let canonical_ob_id = ObligationId {
                    property_kind: PropertyKind::CheckedConstruct,
                    target_name: def.name.clone(),
                    target_version: def.version.clone(),
                    contract_name: def.name.clone(),
                    contract_version: None,
                    law_name: law_name.clone(),
                };

                let explicit_obs: Vec<&ProofObligation> = obligations
                    .iter()
                    .filter(|ob| {
                        ob.target_def == def.id
                            && ob.id.property_kind == PropertyKind::CheckedConstruct
                            && ob.id.law_name == law_name
                    })
                    .collect();

                if explicit_obs.len() > 1 {
                    return Err(KernelError::ProofRejected {
                        theorem: canonical_ob_id.display_id(),
                        reason: format!(
                            "duplicate CheckedConstruct obligations for '{}' site #{site_id}",
                            def.name
                        ),
                    });
                }

                if let Some(explicit_ob) = explicit_obs.first() {
                    if !props_alpha_eq(&explicit_ob.goal, &vc_prop) {
                        return Err(KernelError::ProofRejected {
                            theorem: explicit_ob.id.display_id(),
                            reason: format!(
                                "CheckedConstruct obligation '{}' goal does not match kernel VC for '{}' site #{site_id}",
                                explicit_ob.id.display_id(),
                                def.name
                            ),
                        });
                    }
                } else {
                    synthesized_checked_obs.push(ProofObligation {
                        id: canonical_ob_id.clone(),
                        target_def: def.id,
                        goal: vc_prop.clone(),
                    });
                }

                let matching_thms: Vec<&TheoremDecl> = proof_module
                    .theorems
                    .iter()
                    .filter(|thm| {
                        if thm.target_def != def.id {
                            return false;
                        }
                        if thm.theorem_id == canonical_ob_id.theorem_key()
                            || thm.theorem_id == canonical_ob_id.display_id()
                        {
                            return true;
                        }
                        explicit_obs.iter().any(|ob| {
                            thm.theorem_id == ob.id.theorem_key()
                                || thm.theorem_id == ob.id.display_id()
                        })
                    })
                    .collect();

                if matching_thms.is_empty() {
                    let pred_name = reg
                        .defs
                        .get(pred_id)
                        .map(|d| d.name.clone())
                        .unwrap_or_else(|| format!("Def#{}", pred_id.0));
                    return Err(KernelError::UnresolvedCheckedConstruct {
                        def: def.name.clone(),
                        pred: pred_name,
                        site_id,
                        origin: site_origin.clone(),
                    });
                }
                if matching_thms.len() > 1 {
                    return Err(KernelError::ProofRejected {
                        theorem: matching_thms[0].theorem_id.clone(),
                        reason: format!(
                            "multiple theorems match CheckedConstruct site #{site_id} of '{}'",
                            def.name
                        ),
                    });
                }
                let thm = matching_thms[0];

                if let Some(expected_digest) = &thm.expected_target_digest
                    && expected_digest != &precomputed_digest
                {
                    return Err(KernelError::GoalBindingMismatch {
                        reason: format!(
                            "theorem '{}' target '{}' digest '{}' does not match expected '{}'",
                            thm.theorem_id, def.name, precomputed_digest, expected_digest
                        ),
                    });
                }

                // Collect transitive lemmas used by `thm.proof`, rejecting forward/cyclic/unknown refs.
                let mut needed_lemma_indices = BTreeSet::new();
                let mut lemma_queue: Vec<(String, Option<usize>)> = Vec::new();
                let mut direct_refs = BTreeSet::new();
                collect_step_lemma_refs(&thm.proof, &mut direct_refs);
                for r in direct_refs {
                    lemma_queue.push((r, None));
                }
                while let Some((lname, caller_idx)) = lemma_queue.pop() {
                    let Some(&lidx) = lemma_index.get(lname.as_str()) else {
                        return Err(KernelError::ProofRejected {
                            theorem: thm.theorem_id.clone(),
                            reason: format!("unknown or unverified lemma '{lname}'"),
                        });
                    };
                    if let Some(cidx) = caller_idx
                        && lidx >= cidx
                    {
                        return Err(KernelError::ProofRejected {
                            theorem: proof_module.lemmas[cidx].name.clone(),
                            reason: format!("unknown or unverified lemma '{lname}'"),
                        });
                    }
                    if needed_lemma_indices.insert(lidx) {
                        let mut sub_refs = BTreeSet::new();
                        collect_step_lemma_refs(&proof_module.lemmas[lidx].proof, &mut sub_refs);
                        for sr in sub_refs {
                            lemma_queue.push((sr, Some(lidx)));
                        }
                    }
                }

                // Collect any `helper_defs` transitively needed by `thm` or its needed lemmas,
                // admitting them ONLY on top of `partial_admitted` (NEVER including `def`!).
                let owned_stage_env: Option<AdmittedEnv> = if helper_by_id.is_empty() {
                    None
                } else {
                    let mut ref_defs = Vec::new();
                    for (_, _, pty) in &thm.params {
                        let dummy = VclDef {
                            id: DefId(0),
                            name: String::new(),
                            version: None,
                            params: Vec::new(),
                            ret_ty: pty.clone(),
                            requires: None,
                            body: VclTerm::unit_lit(),
                            origin: None,
                        };
                        collect_def_deps(&dummy, &reg, &mut ref_defs);
                    }
                    collect_prop_def_refs(&thm.statement, &reg, &mut ref_defs);
                    collect_step_def_refs(&thm.proof, &reg, &mut ref_defs);
                    for &lidx in &needed_lemma_indices {
                        let l = &proof_module.lemmas[lidx];
                        for (_, _, pty) in &l.params {
                            let dummy = VclDef {
                                id: DefId(0),
                                name: String::new(),
                                version: None,
                                params: Vec::new(),
                                ret_ty: pty.clone(),
                                requires: None,
                                body: VclTerm::unit_lit(),
                                origin: None,
                            };
                            collect_def_deps(&dummy, &reg, &mut ref_defs);
                        }
                        collect_prop_def_refs(&l.statement, &reg, &mut ref_defs);
                        collect_step_def_refs(&l.proof, &reg, &mut ref_defs);
                    }

                    let mut needed_helpers = BTreeSet::new();
                    while let Some(did) = ref_defs.pop() {
                        if let Some(&hdef) = helper_by_id.get(&did)
                            && needed_helpers.insert(did)
                        {
                            collect_def_deps(hdef, &reg, &mut ref_defs);
                        }
                    }

                    if needed_helpers.is_empty() {
                        None
                    } else {
                        let mut stage_defs: Vec<VclDef> = partial_admitted
                            .defs
                            .values()
                            .map(|a| a.def.clone())
                            .collect();
                        for hid in needed_helpers {
                            stage_defs.push(helper_by_id[&hid].clone());
                        }
                        let stage_raw = VclEnv {
                            source_policy_digest: env.source_policy_digest.clone(),
                            structs: partial_admitted.structs.values().cloned().collect(),
                            enums: partial_admitted.enums.values().cloned().collect(),
                            defs: stage_defs,
                        };
                        Some(
                            admit_env(&stage_raw).map_err(|e| KernelError::ProofRejected {
                                theorem: thm.theorem_id.clone(),
                                reason: format!("helper definition admission failed: {e}"),
                            })?,
                        )
                    }
                };

                let stage_env = owned_stage_env.as_ref().unwrap_or(&partial_admitted);
                let mut stage_reg = TypeRegistry::from_admitted(stage_env);
                if !proved_local_sites.is_empty() {
                    extract_verified_schemas_for_sites(
                        def,
                        &proved_local_sites,
                        &mut stage_reg.extra_checked_schemas,
                    );
                }
                let mut stage_verified_lemmas: BTreeMap<String, VerifiedLemma> = BTreeMap::new();
                for &lidx in &needed_lemma_indices {
                    let lemma = &proof_module.lemmas[lidx];
                    let mut lchecker = ProofChecker {
                        extended_env: stage_env,
                        reg: stage_reg.clone(),
                        verified_lemmas: &stage_verified_lemmas,
                        theorem_name: &lemma.name,
                        max_eval_steps,
                        rules_used: BTreeSet::new(),
                    };
                    let mut lscope = BTreeMap::new();
                    for (vid, pname, ty) in &lemma.params {
                        lchecker
                            .reg
                            .validate_type(ty)
                            .map_err(|e| lchecker.map_err(e))?;
                        if lscope.insert(*vid, ty.clone()).is_some() {
                            return Err(lchecker.reject(format!(
                                "duplicate parameter '{pname}' VarId({})",
                                vid.0
                            )));
                        }
                    }
                    lchecker.tc_prop(&lemma.statement, &lscope)?;
                    lchecker.check_prop_defined(
                        &lemma.statement,
                        &lscope,
                        &PathFacts::default(),
                    )?;
                    let lderived = lchecker.check_step(&lemma.proof, &lscope, &BTreeMap::new())?;
                    if !props_alpha_eq(&lderived, &lemma.statement) {
                        return Err(lchecker.reject(format!(
                            "lemma '{}' proof conclusion does not match declared statement",
                            lemma.name
                        )));
                    }
                    stage_verified_lemmas.insert(
                        lemma.name.clone(),
                        VerifiedLemma {
                            params: lemma.params.clone(),
                            statement: lemma.statement.clone(),
                            rules_used: lchecker.rules_used,
                        },
                    );
                }

                let mut tscope = BTreeMap::new();
                for (vid, pname, ty) in &thm.params {
                    stage_reg
                        .validate_type(ty)
                        .map_err(|e| KernelError::ProofRejected {
                            theorem: thm.theorem_id.clone(),
                            reason: e.to_string(),
                        })?;
                    if tscope.insert(*vid, ty.clone()).is_some() {
                        return Err(KernelError::ProofRejected {
                            theorem: thm.theorem_id.clone(),
                            reason: format!("duplicate parameter '{pname}' VarId({})", vid.0),
                        });
                    }
                }

                let mut checker = ProofChecker {
                    extended_env: stage_env,
                    reg: stage_reg,
                    verified_lemmas: &stage_verified_lemmas,
                    theorem_name: &thm.theorem_id,
                    max_eval_steps,
                    rules_used: BTreeSet::new(),
                };
                checker.tc_prop(&thm.statement, &tscope)?;
                checker.check_prop_defined(&thm.statement, &tscope, &PathFacts::default())?;
                let derived = checker.check_step(&thm.proof, &tscope, &BTreeMap::new())?;
                if !props_alpha_eq(&derived, &thm.statement) {
                    return Err(checker.reject(format!(
                        "theorem '{}' proof conclusion does not match declared statement",
                        thm.theorem_id
                    )));
                }

                let closed_proved = close_theorem_prop(&thm.params, &thm.statement);
                if !props_alpha_eq(&closed_proved, &vc_prop) {
                    let pretty_env = admitted_to_vcl_env(stage_env);
                    return Err(checker.reject(format!(
                        "theorem '{}' proved proposition does not match CheckedConstruct obligation '{}': expected {}, proved {}",
                        thm.theorem_id,
                        canonical_ob_id.display_id(),
                        format_prop(&vc_prop, env, &BTreeMap::new()),
                        format_prop(&closed_proved, &pretty_env, &BTreeMap::new()),
                    )));
                }

                proved_local_sites.insert(site_id);
                verified_sites.insert((def.id, site_id));
            }
        }

        // Re-verify `def`'s `requires` and `body` from scratch using ONLY actually verified sites.
        let (_, mut verify_facts) = prepare_def_scope_and_base_facts(def, &reg_with_adm)?;
        if let Some(req) = &def.requires {
            check_domain_with_sites(
                &def.name,
                req,
                &scope,
                &verify_facts,
                &reg_with_adm,
                Some(def.id),
                &verified_sites,
                Some(&partial_admitted),
                false,
            )?;
            verify_facts = verify_facts.with_true_cond(req);
        }
        check_domain_with_sites(
            &def.name,
            &def.body,
            &scope,
            &verify_facts,
            &reg_with_adm,
            Some(def.id),
            &verified_sites,
            Some(&partial_admitted),
            false,
        )?;

        def_digests.insert(id, precomputed_digest.clone());
        partial_admitted.defs.insert(
            id,
            AdmittedDef {
                def: (*def).clone(),
                digest: precomputed_digest,
            },
        );
    }

    partial_admitted.env_digest = compute_env_digest(env, &reg, &def_digests);
    let full_admitted = partial_admitted;

    let mut effective_obligations: Vec<ProofObligation> = obligations.to_vec();
    effective_obligations.extend(synthesized_checked_obs);

    let certs = check_proof_against_obligations_with_source(
        &full_admitted,
        &effective_obligations,
        proof_module,
        max_eval_steps,
        proof_source,
    )?;
    Ok((full_admitted, certs))
}

/// Compute a deterministic SHA-256 digest covering the full `ProofModule`.
pub fn compute_proof_digest(proof_mod: &ProofModule) -> String {
    let mut buf = Vec::new();
    push_bytes(&mut buf, VCL_VERSION.as_bytes());
    push_bytes(&mut buf, b":proof_mod:");
    push_bytes(&mut buf, proof_mod.module_name.as_bytes());

    push_usize(&mut buf, proof_mod.helper_defs.len());
    for h in &proof_mod.helper_defs {
        encode_def(h, &mut buf);
    }

    push_usize(&mut buf, proof_mod.lemmas.len());
    for l in &proof_mod.lemmas {
        push_bytes(&mut buf, l.name.as_bytes());
        push_usize(&mut buf, l.params.len());
        for (vid, pname, ty) in &l.params {
            push_u32(&mut buf, vid.0);
            push_bytes(&mut buf, pname.as_bytes());
            encode_type_canon(ty, &mut buf);
        }
        encode_prop_canon(&l.statement, &mut buf);
        encode_step(&l.proof, &mut buf);
    }

    push_usize(&mut buf, proof_mod.theorems.len());
    for t in &proof_mod.theorems {
        push_bytes(&mut buf, t.theorem_id.as_bytes());
        push_u32(&mut buf, t.target_def.0);
        match &t.expected_target_digest {
            None => buf.push(0),
            Some(d) => {
                buf.push(1);
                push_bytes(&mut buf, d.as_bytes());
            }
        }
        push_usize(&mut buf, t.params.len());
        for (vid, pname, ty) in &t.params {
            push_u32(&mut buf, vid.0);
            push_bytes(&mut buf, pname.as_bytes());
            encode_type_canon(ty, &mut buf);
        }
        encode_prop_canon(&t.statement, &mut buf);
        encode_step(&t.proof, &mut buf);
    }

    let mut hasher = Sha256::new();
    hasher.update(&buf);
    hex_encode(&hasher.finalize())
}

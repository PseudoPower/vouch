use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::admit::{TypeRegistry, admit_env, hex_encode, is_ordered_map_key_type, typecheck_term};
use crate::eval::eval_closed;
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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UniversalCertificate {
    pub vcl_version: String,
    pub theorem_id: String,
    pub target_def: DefId,
    pub target_name: String,
    pub target_version: Option<String>,
    pub target_digest: String,
    pub env_digest: String,
    pub proof_digest: String,
    pub scope: String,
    pub assumptions: Vec<String>,
    pub rules_used: Vec<String>,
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
            KernelError::ProofRejected { .. } => err,
            other => self.reject(other.to_string()),
        }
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
        step: &ProofStep,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
    ) -> Result<VclProp, KernelError> {
        match step {
            ProofStep::Refl(term) => {
                self.rules_used.insert("Refl".to_string());
                let _ = self.tc_term(term, scope, "Refl")?;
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
                let lhs_term = subst_term_many(template, &lhs_map);
                let rhs_term = subst_term_many(template, &rhs_map);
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
                Ok(subst_prop(&body, var, witness))
            }

            ProofStep::Cut {
                name,
                prop,
                proof,
                cont,
            } => {
                self.rules_used.insert("Cut".to_string());
                self.tc_prop(prop, scope)?;
                let derived = self.check_step(proof, scope, hyps)?;
                if !props_alpha_eq(&derived, prop) {
                    return Err(self.reject(format!(
                        "Cut '{name}' proof does not match declared proposition"
                    )));
                }
                let mut inner_hyps = hyps.clone();
                inner_hyps.insert(name.clone(), prop.clone());
                self.check_step(cont, scope, &inner_hyps)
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
                for r in &lemma.rules_used {
                    self.rules_used.insert(r.clone());
                }
                Ok(subst_prop_many(&lemma.statement, &subst))
            }

            ProofStep::Contradiction {
                hyp_a,
                hyp_b,
                target,
            } => {
                self.rules_used.insert("Contradiction".to_string());
                self.tc_prop(target, scope)?;
                let pa = self.check_step(hyp_a, scope, hyps)?;
                let pb = self.check_step(hyp_b, scope, hyps)?;
                if is_contradictory_pair(&pa, &pb) {
                    Ok(target.clone())
                } else {
                    Err(self.reject("Contradiction hypotheses do not form a valid contradiction"))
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
                    let mut fresh_counter =
                        max_var_id_in_match_split_arm(scope, hyps, scrutinee, arm)
                            .saturating_add(1);
                    let mut arm_bindings = BTreeMap::new();
                    let mut arm_local_vars = BTreeSet::new();

                    let (ctor_key, ctor_term) = self.check_match_split_pattern(
                        &arm.pattern,
                        &scrut_ty,
                        scope,
                        hyps,
                        &mut arm_bindings,
                        &mut arm_local_vars,
                        &mut fresh_counter,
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
                    let expected_req = subst_term_many(req_term, &subst);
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

                let unfolded = subst_term_many(&def.body, &subst);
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

                // Base case: P([])
                let nil_term = VclTerm::ListLit {
                    elem_ty: elem_ty.clone(),
                    items: vec![],
                    origin: None,
                };
                let expected_base = subst_prop(predicate, *var, &nil_term);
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

                let ih_prop = subst_prop(predicate, *var, &VclTerm::var(*tail_var));
                let cons_term =
                    VclTerm::list_cons(VclTerm::var(*head_var), VclTerm::var(*tail_var));
                let expected_step = subst_prop(predicate, *var, &cons_term);

                let mut step_scope = scope.clone();
                step_scope.insert(*head_var, elem_ty.clone());
                step_scope.insert(*tail_var, list_ty.clone());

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

                // Base case: P(Map{})
                let empty_map = VclTerm::MapLit {
                    key_ty: key_ty.clone(),
                    val_ty: val_ty.clone(),
                    entries: vec![],
                    origin: None,
                };
                let expected_base = subst_prop(predicate, *var, &empty_map);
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
                let ih_prop = subst_prop(predicate, *var, &VclTerm::var(*rest_var));
                let insert_term = VclTerm::Container {
                    op: VclContainerOp::MapSet {
                        map: Box::new(VclTerm::var(*rest_var)),
                        key: Box::new(VclTerm::var(*key_var)),
                        val: Box::new(VclTerm::var(*val_var)),
                    },
                    origin: None,
                };
                let expected_step = subst_prop(predicate, *var, &insert_term);

                let mut step_scope = scope.clone();
                step_scope.insert(*rest_var, map_ty.clone());
                step_scope.insert(*key_var, key_ty.clone());
                step_scope.insert(*val_var, val_ty.clone());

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
        }
    }

    fn verify_reduce_rule(
        &self,
        from: &VclTerm,
        to: &VclTerm,
        from_ty: &VclType,
        rule: &ReduceRule,
        _scope: &BTreeMap<VarId, VclType>,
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
                    let reduced = subst_term(body, *var, val);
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
                                let reduced = subst_term_many(&arm.body, &bindings);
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
                    let fresh_base = max_var_id_term(from).max(max_var_id_term(to)).saturating_add(1);
                    let r_var = VarId(fresh_base);
                    let s2_var = VarId(fresh_base.saturating_add(1));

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
        fresh_counter: &mut u32,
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
                    fresh_counter,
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
                    fresh_counter,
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
                    fresh_counter,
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
                            fresh_counter,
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
        fresh_counter: &mut u32,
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
                    let fresh = VarId(*fresh_counter);
                    *fresh_counter = fresh_counter.saturating_add(1);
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
                        fresh_counter,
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
        let mut comb = AffineForm::default();
        let mut all_eq = true;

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

            match constraint {
                LinearConstraint::EqZero(form) => {
                    comb.add_scaled(&form, weight);
                }
                LinearConstraint::GeZero(form) => {
                    if weight.is_negative() {
                        return Err(self.reject(format!(
                            "LinearArith negative weight ({weight}) on inequality hypothesis '{hyp_name}'"
                        )));
                    }
                    all_eq = false;
                    comb.add_scaled(&form, weight);
                }
            }
        }

        // Farkas contradiction: derived constant c < 0 >= 0, or c == 0 with c != 0.
        if comb.coeffs.is_empty()
            && (comb.constant.is_negative() || (all_eq && !comb.constant.is_zero()))
        {
            return Ok(());
        }

        let goal_constraint = self.extract_linear_constraint(goal, scope).ok_or_else(|| {
            self.reject("LinearArith goal is not a linear Int equality or inequality")
        })?;

        match goal_constraint {
            LinearConstraint::EqZero(g) => {
                if !all_eq {
                    return Err(
                        self.reject("LinearArith equality goal cannot use inequality hypotheses")
                    );
                }
                let mut diff = g;
                diff.add_scaled(&comb, &BigInt::from(-1));
                if diff.coeffs.is_empty() && diff.constant.is_zero() {
                    Ok(())
                } else {
                    Err(self.reject(format!(
                        "LinearArith equality residual is non-zero (atoms: {}, const: {})",
                        diff.coeffs.len(),
                        diff.constant
                    )))
                }
            }
            LinearConstraint::GeZero(g) => {
                let mut diff = g;
                diff.add_scaled(&comb, &BigInt::from(-1));
                if diff.coeffs.is_empty() && !diff.constant.is_negative() {
                    Ok(())
                } else {
                    Err(self.reject(format!(
                        "LinearArith inequality residual failed (atoms: {}, const: {})",
                        diff.coeffs.len(),
                        diff.constant
                    )))
                }
            }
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

/// Independently verify all helper definitions, lemmas, and theorems in `proof_mod`,
/// emitting one `UniversalCertificate` per verified theorem bound to the original `env`.
pub fn check_proof(
    env: &AdmittedEnv,
    proof_mod: &ProofModule,
    max_eval_steps: u64,
) -> Result<Vec<UniversalCertificate>, KernelError> {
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
        }

        checker.tc_prop(&thm.statement, &scope)?;
        let derived = checker.check_step(&thm.proof, &scope, &BTreeMap::new())?;
        if !props_alpha_eq(&derived, &thm.statement) {
            return Err(checker.reject(format!(
                "theorem '{}' proof conclusion does not match declared statement",
                thm.theorem_id
            )));
        }

        certs.push(UniversalCertificate {
            vcl_version: VCL_VERSION.to_string(),
            theorem_id: thm.theorem_id.clone(),
            target_def: thm.target_def,
            target_name: target_adef.def.name.clone(),
            target_version: target_adef.def.version.clone(),
            target_digest: target_adef.digest.clone(),
            env_digest: env.env_digest().to_string(),
            proof_digest: proof_digest.clone(),
            scope: "UniversalProved".to_string(),
            assumptions: vec![
                "SIR-to-VCL lowering faithfully preserves source program semantics".to_string(),
            ],
            rules_used: checker.rules_used.into_iter().collect(),
        });
    }

    Ok(certs)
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
                    | VclValue::U64(_)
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
        | (VclContainerOp::MapValues { map: a1 }, VclContainerOp::MapValues { map: b1 }) => {
            terms_alpha_eq_inner(a1, b1, a_bound, b_bound, depth)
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
        | (VclContainerOp::MapValues { map: a1 }, VclContainerOp::MapValues { map: b1 }) => {
            can_rewrite_term(a1, b1, src, dst, a_bound, b_bound, depth)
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

fn free_vars_term(term: &VclTerm) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    collect_free_vars_term(term, &BTreeSet::new(), &mut out);
    out
}

fn collect_pattern_vars(pat: &VclPattern, out: &mut BTreeSet<VarId>) {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => {}
        VclPattern::Bind(v) => {
            out.insert(*v);
        }
        VclPattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_vars(p, out);
            }
        }
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            collect_pattern_vars(p, out)
        }
        VclPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_vars(p, out);
            }
        }
    }
}

fn collect_free_vars_term(term: &VclTerm, bound: &BTreeSet<VarId>, out: &mut BTreeSet<VarId>) {
    match term {
        VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
        VclTerm::Var { id, .. } => {
            if !bound.contains(id) {
                out.insert(*id);
            }
        }
        VclTerm::Let { var, val, body, .. } => {
            collect_free_vars_term(val, bound, out);
            let mut inner = bound.clone();
            inner.insert(*var);
            collect_free_vars_term(body, &inner, out);
        }
        VclTerm::Unary { expr, .. }
        | VclTerm::TupleProj { tuple: expr, .. }
        | VclTerm::SomeLit { value: expr, .. }
        | VclTerm::FieldProj { base: expr, .. }
        | VclTerm::StepContinue { state: expr, .. }
        | VclTerm::StepReturn { value: expr, .. } => collect_free_vars_term(expr, bound, out),
        VclTerm::Binary { lhs, rhs, .. }
        | VclTerm::ListCons {
            head: lhs,
            tail: rhs,
            ..
        } => {
            collect_free_vars_term(lhs, bound, out);
            collect_free_vars_term(rhs, bound, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_free_vars_term(cond, bound, out);
            collect_free_vars_term(then_branch, bound, out);
            collect_free_vars_term(else_branch, bound, out);
        }
        VclTerm::Call { args, .. }
        | VclTerm::TupleLit { items: args, .. }
        | VclTerm::ListLit { items: args, .. }
        | VclTerm::StructLit { fields: args, .. } => {
            for a in args {
                collect_free_vars_term(a, bound, out);
            }
        }
        VclTerm::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_free_vars_term(k, bound, out);
                collect_free_vars_term(v, bound, out);
            }
        }
        VclTerm::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_free_vars_term(p, bound, out);
            }
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            collect_free_vars_term(scrutinee, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                collect_pattern_vars(&arm.pattern, &mut inner);
                if let Some(g) = &arm.guard {
                    collect_free_vars_term(g, &inner, out);
                }
                collect_free_vars_term(&arm.body, &inner, out);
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
                collect_free_vars_term(a, bound, out);
                collect_free_vars_term(b, bound, out);
            }
            VclContainerOp::ListLen { list: a }
            | VclContainerOp::ListSumInt { list: a }
            | VclContainerOp::MapLen { map: a }
            | VclContainerOp::MapKeys { map: a }
            | VclContainerOp::MapValues { map: a } => collect_free_vars_term(a, bound, out),
            VclContainerOp::MapSet { map, key, val } => {
                collect_free_vars_term(map, bound, out);
                collect_free_vars_term(key, bound, out);
                collect_free_vars_term(val, bound, out);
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
            collect_free_vars_term(coll, bound, out);
            collect_free_vars_term(init, bound, out);
            for a in env_args {
                collect_free_vars_term(a, bound, out);
            }
        }
        VclTerm::ListMap { list, env_args, .. } | VclTerm::ListFilter { list, env_args, .. } => {
            collect_free_vars_term(list, bound, out);
            for a in env_args {
                collect_free_vars_term(a, bound, out);
            }
        }
        VclTerm::MapMapValues { map, env_args, .. } => {
            collect_free_vars_term(map, bound, out);
            for a in env_args {
                collect_free_vars_term(a, bound, out);
            }
        }
    }
}

pub fn subst_term(term: &VclTerm, var: VarId, replacement: &VclTerm) -> VclTerm {
    let mut map = BTreeMap::new();
    map.insert(var, replacement.clone());
    subst_term_many(term, &map)
}

pub fn subst_prop(prop: &VclProp, var: VarId, replacement: &VclTerm) -> VclProp {
    let mut map = BTreeMap::new();
    map.insert(var, replacement.clone());
    subst_prop_many(prop, &map)
}

pub fn subst_term_many(term: &VclTerm, subst: &BTreeMap<VarId, VclTerm>) -> VclTerm {
    if subst.is_empty() {
        return term.clone();
    }
    let mut fresh_counter = max_var_id_term(term);
    for (k, v) in subst {
        fresh_counter = fresh_counter.max(k.0).max(max_var_id_term(v));
    }
    fresh_counter = fresh_counter.saturating_add(1);
    subst_term_inner(term, subst, &mut fresh_counter)
}

pub fn subst_prop_many(prop: &VclProp, subst: &BTreeMap<VarId, VclTerm>) -> VclProp {
    if subst.is_empty() {
        return prop.clone();
    }
    let mut fresh_counter = max_var_id_prop(prop);
    for (k, v) in subst {
        fresh_counter = fresh_counter.max(k.0).max(max_var_id_term(v));
    }
    fresh_counter = fresh_counter.saturating_add(1);
    subst_prop_inner(prop, subst, &mut fresh_counter)
}

fn free_vars_of_subst(subst: &BTreeMap<VarId, VclTerm>) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    for t in subst.values() {
        collect_free_vars_term(t, &BTreeSet::new(), &mut out);
    }
    out
}

fn subst_prop_inner(
    prop: &VclProp,
    subst: &BTreeMap<VarId, VclTerm>,
    fresh_counter: &mut u32,
) -> VclProp {
    match prop {
        VclProp::Eq(a, b) => VclProp::Eq(
            subst_term_inner(a, subst, fresh_counter),
            subst_term_inner(b, subst, fresh_counter),
        ),
        VclProp::BoolTrue(t) => VclProp::BoolTrue(subst_term_inner(t, subst, fresh_counter)),
        VclProp::Not(p) => VclProp::Not(Box::new(subst_prop_inner(p, subst, fresh_counter))),
        VclProp::And(a, b) => VclProp::And(
            Box::new(subst_prop_inner(a, subst, fresh_counter)),
            Box::new(subst_prop_inner(b, subst, fresh_counter)),
        ),
        VclProp::Implies(a, b) => VclProp::Implies(
            Box::new(subst_prop_inner(a, subst, fresh_counter)),
            Box::new(subst_prop_inner(b, subst, fresh_counter)),
        ),
        VclProp::Forall { var, ty, body } => {
            let mut inner_subst = subst.clone();
            inner_subst.remove(var);
            let inner_fv = free_vars_of_subst(&inner_subst);
            if inner_fv.contains(var) {
                let fresh = VarId(*fresh_counter);
                *fresh_counter = fresh_counter.saturating_add(1);
                inner_subst.insert(*var, VclTerm::var(fresh));
                VclProp::Forall {
                    var: fresh,
                    ty: ty.clone(),
                    body: Box::new(subst_prop_inner(body, &inner_subst, fresh_counter)),
                }
            } else {
                VclProp::Forall {
                    var: *var,
                    ty: ty.clone(),
                    body: Box::new(subst_prop_inner(body, &inner_subst, fresh_counter)),
                }
            }
        }
    }
}

fn rename_pattern_for_capture(
    pat: &VclPattern,
    avoid: &BTreeSet<VarId>,
    inner_subst: &mut BTreeMap<VarId, VclTerm>,
    fresh_counter: &mut u32,
) -> VclPattern {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => pat.clone(),
        VclPattern::Bind(vid) => {
            if avoid.contains(vid) {
                let fresh = VarId(*fresh_counter);
                *fresh_counter = fresh_counter.saturating_add(1);
                inner_subst.insert(*vid, VclTerm::var(fresh));
                VclPattern::Bind(fresh)
            } else {
                VclPattern::Bind(*vid)
            }
        }
        VclPattern::Tuple(ps) => VclPattern::Tuple(
            ps.iter()
                .map(|p| rename_pattern_for_capture(p, avoid, inner_subst, fresh_counter))
                .collect(),
        ),
        VclPattern::OptionSome(p) => VclPattern::OptionSome(Box::new(rename_pattern_for_capture(
            p,
            avoid,
            inner_subst,
            fresh_counter,
        ))),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => VclPattern::EnumVariant {
            enum_id: *enum_id,
            variant_idx: *variant_idx,
            payload: payload.as_ref().map(|p| {
                Box::new(rename_pattern_for_capture(
                    p,
                    avoid,
                    inner_subst,
                    fresh_counter,
                ))
            }),
        },
        VclPattern::StepContinue(p) => VclPattern::StepContinue(Box::new(
            rename_pattern_for_capture(p, avoid, inner_subst, fresh_counter),
        )),
        VclPattern::StepReturn(p) => VclPattern::StepReturn(Box::new(rename_pattern_for_capture(
            p,
            avoid,
            inner_subst,
            fresh_counter,
        ))),
    }
}

fn subst_term_inner(
    term: &VclTerm,
    subst: &BTreeMap<VarId, VclTerm>,
    fresh_counter: &mut u32,
) -> VclTerm {
    match term {
        VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => term.clone(),
        VclTerm::Var { id, .. } => subst.get(id).cloned().unwrap_or_else(|| term.clone()),
        VclTerm::Let {
            var,
            ty,
            val,
            body,
            origin,
        } => {
            let new_val = subst_term_inner(val, subst, fresh_counter);
            let mut inner_subst = subst.clone();
            inner_subst.remove(var);
            let inner_fv = free_vars_of_subst(&inner_subst);
            let new_var = if inner_fv.contains(var) {
                let fresh = VarId(*fresh_counter);
                *fresh_counter = fresh_counter.saturating_add(1);
                inner_subst.insert(*var, VclTerm::var(fresh));
                fresh
            } else {
                *var
            };
            let new_body = subst_term_inner(body, &inner_subst, fresh_counter);
            VclTerm::Let {
                var: new_var,
                ty: ty.clone(),
                val: Box::new(new_val),
                body: Box::new(new_body),
                origin: origin.clone(),
            }
        }
        VclTerm::Unary { op, expr, origin } => VclTerm::Unary {
            op: *op,
            expr: Box::new(subst_term_inner(expr, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => VclTerm::Binary {
            op: *op,
            lhs: Box::new(subst_term_inner(lhs, subst, fresh_counter)),
            rhs: Box::new(subst_term_inner(rhs, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => VclTerm::If {
            cond: Box::new(subst_term_inner(cond, subst, fresh_counter)),
            then_branch: Box::new(subst_term_inner(then_branch, subst, fresh_counter)),
            else_branch: Box::new(subst_term_inner(else_branch, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::Call {
            callee,
            args,
            origin,
        } => VclTerm::Call {
            callee: *callee,
            args: args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::TupleLit { items, origin } => VclTerm::TupleLit {
            items: items
                .iter()
                .map(|i| subst_term_inner(i, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::TupleProj {
            tuple,
            index,
            origin,
        } => VclTerm::TupleProj {
            tuple: Box::new(subst_term_inner(tuple, subst, fresh_counter)),
            index: *index,
            origin: origin.clone(),
        },
        VclTerm::SomeLit {
            elem_ty,
            value,
            origin,
        } => VclTerm::SomeLit {
            elem_ty: elem_ty.clone(),
            value: Box::new(subst_term_inner(value, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::ListLit {
            elem_ty,
            items,
            origin,
        } => VclTerm::ListLit {
            elem_ty: elem_ty.clone(),
            items: items
                .iter()
                .map(|i| subst_term_inner(i, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListCons { head, tail, origin } => VclTerm::ListCons {
            head: Box::new(subst_term_inner(head, subst, fresh_counter)),
            tail: Box::new(subst_term_inner(tail, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            origin,
        } => VclTerm::MapLit {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            entries: entries
                .iter()
                .map(|(k, v)| {
                    (
                        subst_term_inner(k, subst, fresh_counter),
                        subst_term_inner(v, subst, fresh_counter),
                    )
                })
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::StructLit { id, fields, origin } => VclTerm::StructLit {
            id: *id,
            fields: fields
                .iter()
                .map(|f| subst_term_inner(f, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::FieldProj {
            base,
            field_idx,
            origin,
        } => VclTerm::FieldProj {
            base: Box::new(subst_term_inner(base, subst, fresh_counter)),
            field_idx: *field_idx,
            origin: origin.clone(),
        },
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            origin,
        } => VclTerm::EnumLit {
            id: *id,
            variant_idx: *variant_idx,
            payload: payload
                .as_ref()
                .map(|p| Box::new(subst_term_inner(p, subst, fresh_counter))),
            origin: origin.clone(),
        },
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            origin,
        } => VclTerm::StepContinue {
            ret_ty: ret_ty.clone(),
            state_ty: state_ty.clone(),
            state: Box::new(subst_term_inner(state, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            origin,
        } => VclTerm::StepReturn {
            ret_ty: ret_ty.clone(),
            state_ty: state_ty.clone(),
            value: Box::new(subst_term_inner(value, subst, fresh_counter)),
            origin: origin.clone(),
        },
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => {
            let new_scrut = subst_term_inner(scrutinee, subst, fresh_counter);
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut pat_vars = BTreeSet::new();
                collect_pattern_vars(&arm.pattern, &mut pat_vars);
                let mut inner_subst = subst.clone();
                for pv in &pat_vars {
                    inner_subst.remove(pv);
                }
                let avoid = free_vars_of_subst(&inner_subst);
                let new_pat = rename_pattern_for_capture(
                    &arm.pattern,
                    &avoid,
                    &mut inner_subst,
                    fresh_counter,
                );
                let new_guard = arm
                    .guard
                    .as_ref()
                    .map(|g| subst_term_inner(g, &inner_subst, fresh_counter));
                let new_body = subst_term_inner(&arm.body, &inner_subst, fresh_counter);
                new_arms.push(VclMatchArm {
                    pattern: new_pat,
                    guard: new_guard,
                    body: new_body,
                });
            }
            VclTerm::Match {
                scrutinee: Box::new(new_scrut),
                arms: new_arms,
                origin: origin.clone(),
            }
        }
        VclTerm::Container { op, origin } => VclTerm::Container {
            op: subst_container_op(op, subst, fresh_counter),
            origin: origin.clone(),
        },
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => VclTerm::FoldUntil {
            coll: Box::new(subst_term_inner(coll, subst, fresh_counter)),
            init: Box::new(subst_term_inner(init, subst, fresh_counter)),
            step_def: *step_def,
            env_args: env_args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => VclTerm::ListFold {
            coll: Box::new(subst_term_inner(coll, subst, fresh_counter)),
            init: Box::new(subst_term_inner(init, subst, fresh_counter)),
            step_def: *step_def,
            env_args: env_args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            origin,
        } => VclTerm::ListMap {
            list: Box::new(subst_term_inner(list, subst, fresh_counter)),
            map_def: *map_def,
            env_args: env_args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            origin,
        } => VclTerm::ListFilter {
            list: Box::new(subst_term_inner(list, subst, fresh_counter)),
            pred_def: *pred_def,
            env_args: env_args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => VclTerm::MapMapValues {
            map: Box::new(subst_term_inner(map, subst, fresh_counter)),
            map_def: *map_def,
            env_args: env_args
                .iter()
                .map(|a| subst_term_inner(a, subst, fresh_counter))
                .collect(),
            origin: origin.clone(),
        },
    }
}

fn subst_container_op(
    op: &VclContainerOp,
    subst: &BTreeMap<VarId, VclTerm>,
    fresh_counter: &mut u32,
) -> VclContainerOp {
    let sub = |t: &VclTerm, fc: &mut u32| Box::new(subst_term_inner(t, subst, fc));
    match op {
        VclContainerOp::ListConcat { lhs, rhs } => VclContainerOp::ListConcat {
            lhs: sub(lhs, fresh_counter),
            rhs: sub(rhs, fresh_counter),
        },
        VclContainerOp::ListLen { list } => VclContainerOp::ListLen {
            list: sub(list, fresh_counter),
        },
        VclContainerOp::ListGet { list, index } => VclContainerOp::ListGet {
            list: sub(list, fresh_counter),
            index: sub(index, fresh_counter),
        },
        VclContainerOp::ListContains { list, elem } => VclContainerOp::ListContains {
            list: sub(list, fresh_counter),
            elem: sub(elem, fresh_counter),
        },
        VclContainerOp::ListPush { list, elem } => VclContainerOp::ListPush {
            list: sub(list, fresh_counter),
            elem: sub(elem, fresh_counter),
        },
        VclContainerOp::ListSumInt { list } => VclContainerOp::ListSumInt {
            list: sub(list, fresh_counter),
        },
        VclContainerOp::MapLen { map } => VclContainerOp::MapLen {
            map: sub(map, fresh_counter),
        },
        VclContainerOp::MapContains { map, key } => VclContainerOp::MapContains {
            map: sub(map, fresh_counter),
            key: sub(key, fresh_counter),
        },
        VclContainerOp::MapGet { map, key } => VclContainerOp::MapGet {
            map: sub(map, fresh_counter),
            key: sub(key, fresh_counter),
        },
        VclContainerOp::MapSet { map, key, val } => VclContainerOp::MapSet {
            map: sub(map, fresh_counter),
            key: sub(key, fresh_counter),
            val: sub(val, fresh_counter),
        },
        VclContainerOp::MapRemove { map, key } => VclContainerOp::MapRemove {
            map: sub(map, fresh_counter),
            key: sub(key, fresh_counter),
        },
        VclContainerOp::MapKeys { map } => VclContainerOp::MapKeys {
            map: sub(map, fresh_counter),
        },
        VclContainerOp::MapValues { map } => VclContainerOp::MapValues {
            map: sub(map, fresh_counter),
        },
    }
}

// -----------------------------------------------------------------------------
// Max VarId Scanning (for guaranteed-fresh variable generation)
// -----------------------------------------------------------------------------

fn max_var_id_in_match_split_arm(
    scope: &BTreeMap<VarId, VclType>,
    hyps: &BTreeMap<String, VclProp>,
    scrutinee: &VclTerm,
    arm: &MatchSplitArm,
) -> u32 {
    let mut m = scope.keys().map(|v| v.0).max().unwrap_or(0);
    for p in hyps.values() {
        m = m.max(max_var_id_prop(p));
    }
    m = m.max(max_var_id_term(scrutinee));
    m = m.max(max_var_id_pattern(&arm.pattern));
    m = m.max(max_var_id_step(&arm.proof));
    m
}

fn max_var_id_pattern(pat: &VclPattern) -> u32 {
    match pat {
        VclPattern::Wildcard | VclPattern::Lit(_) | VclPattern::OptionNone => 0,
        VclPattern::Bind(v) => v.0,
        VclPattern::Tuple(ps) => ps.iter().map(max_var_id_pattern).max().unwrap_or(0),
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            max_var_id_pattern(p)
        }
        VclPattern::EnumVariant { payload, .. } => {
            payload.as_deref().map(max_var_id_pattern).unwrap_or(0)
        }
    }
}

fn max_var_id_term(term: &VclTerm) -> u32 {
    match term {
        VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => 0,
        VclTerm::Var { id, .. } => id.0,
        VclTerm::Let { var, val, body, .. } => {
            var.0.max(max_var_id_term(val)).max(max_var_id_term(body))
        }
        VclTerm::Unary { expr, .. }
        | VclTerm::TupleProj { tuple: expr, .. }
        | VclTerm::SomeLit { value: expr, .. }
        | VclTerm::FieldProj { base: expr, .. }
        | VclTerm::StepContinue { state: expr, .. }
        | VclTerm::StepReturn { value: expr, .. } => max_var_id_term(expr),
        VclTerm::Binary { lhs, rhs, .. }
        | VclTerm::ListCons {
            head: lhs,
            tail: rhs,
            ..
        } => max_var_id_term(lhs).max(max_var_id_term(rhs)),
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => max_var_id_term(cond)
            .max(max_var_id_term(then_branch))
            .max(max_var_id_term(else_branch)),
        VclTerm::Call { args, .. }
        | VclTerm::TupleLit { items: args, .. }
        | VclTerm::ListLit { items: args, .. }
        | VclTerm::StructLit { fields: args, .. } => {
            args.iter().map(max_var_id_term).max().unwrap_or(0)
        }
        VclTerm::MapLit { entries, .. } => entries
            .iter()
            .map(|(k, v)| max_var_id_term(k).max(max_var_id_term(v)))
            .max()
            .unwrap_or(0),
        VclTerm::EnumLit { payload, .. } => payload.as_deref().map(max_var_id_term).unwrap_or(0),
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            let mut m = max_var_id_term(scrutinee);
            for arm in arms {
                m = m.max(max_var_id_pattern(&arm.pattern));
                if let Some(g) = &arm.guard {
                    m = m.max(max_var_id_term(g));
                }
                m = m.max(max_var_id_term(&arm.body));
            }
            m
        }
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs: a, rhs: b }
            | VclContainerOp::ListGet { list: a, index: b }
            | VclContainerOp::ListContains { list: a, elem: b }
            | VclContainerOp::ListPush { list: a, elem: b }
            | VclContainerOp::MapContains { map: a, key: b }
            | VclContainerOp::MapGet { map: a, key: b }
            | VclContainerOp::MapRemove { map: a, key: b } => {
                max_var_id_term(a).max(max_var_id_term(b))
            }
            VclContainerOp::ListLen { list: a }
            | VclContainerOp::ListSumInt { list: a }
            | VclContainerOp::MapLen { map: a }
            | VclContainerOp::MapKeys { map: a }
            | VclContainerOp::MapValues { map: a } => max_var_id_term(a),
            VclContainerOp::MapSet { map, key, val } => max_var_id_term(map)
                .max(max_var_id_term(key))
                .max(max_var_id_term(val)),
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
        } => max_var_id_term(coll)
            .max(max_var_id_term(init))
            .max(env_args.iter().map(max_var_id_term).max().unwrap_or(0)),
        VclTerm::ListMap { list, env_args, .. } | VclTerm::ListFilter { list, env_args, .. } => {
            max_var_id_term(list).max(env_args.iter().map(max_var_id_term).max().unwrap_or(0))
        }
        VclTerm::MapMapValues { map, env_args, .. } => {
            max_var_id_term(map).max(env_args.iter().map(max_var_id_term).max().unwrap_or(0))
        }
    }
}

fn max_var_id_prop(prop: &VclProp) -> u32 {
    match prop {
        VclProp::Eq(a, b) => max_var_id_term(a).max(max_var_id_term(b)),
        VclProp::BoolTrue(t) => max_var_id_term(t),
        VclProp::Not(p) => max_var_id_prop(p),
        VclProp::And(a, b) | VclProp::Implies(a, b) => max_var_id_prop(a).max(max_var_id_prop(b)),
        VclProp::Forall { var, body, .. } => var.0.max(max_var_id_prop(body)),
    }
}

fn max_var_id_step(step: &ProofStep) -> u32 {
    match step {
        ProofStep::Refl(t) => max_var_id_term(t),
        ProofStep::Sym(p)
        | ProofStep::BoolTrueIntro(p)
        | ProofStep::BoolTrueElim(p)
        | ProofStep::BoolEqElim(p)
        | ProofStep::BoolEqIntro(p)
        | ProofStep::AndElimLeft(p)
        | ProofStep::AndElimRight(p) => max_var_id_step(p),
        ProofStep::Trans(a, b) | ProofStep::AndIntro(a, b) => {
            max_var_id_step(a).max(max_var_id_step(b))
        }
        ProofStep::Cong { template, holes } => {
            let mut m = max_var_id_term(template);
            for (v, p) in holes {
                m = m.max(v.0).max(max_var_id_step(p));
            }
            m
        }
        ProofStep::EvalEq { lhs, rhs } => max_var_id_term(lhs).max(max_var_id_term(rhs)),
        ProofStep::StepReduce { from, to, .. } => max_var_id_term(from).max(max_var_id_term(to)),
        ProofStep::Assume(_) => 0,
        ProofStep::ImplIntro {
            antecedent, body, ..
        } => max_var_id_prop(antecedent).max(max_var_id_step(body)),
        ProofStep::ModusPonens { imp, ant } => max_var_id_step(imp).max(max_var_id_step(ant)),
        ProofStep::ForallIntro { var, body, .. } => var.0.max(max_var_id_step(body)),
        ProofStep::ForallElim {
            forall_proof,
            witness,
        } => max_var_id_step(forall_proof).max(max_var_id_term(witness)),
        ProofStep::Cut {
            prop, proof, cont, ..
        } => max_var_id_prop(prop)
            .max(max_var_id_step(proof))
            .max(max_var_id_step(cont)),
        ProofStep::UseLemma { args, .. } => args.iter().map(max_var_id_term).max().unwrap_or(0),
        ProofStep::Contradiction {
            hyp_a,
            hyp_b,
            target,
        } => max_var_id_step(hyp_a)
            .max(max_var_id_step(hyp_b))
            .max(max_var_id_prop(target)),
        ProofStep::CaseSplit {
            cond,
            then_proof,
            else_proof,
            ..
        } => max_var_id_term(cond)
            .max(max_var_id_step(then_proof))
            .max(max_var_id_step(else_proof)),
        ProofStep::MatchSplit { scrutinee, arms } => {
            let mut m = max_var_id_term(scrutinee);
            for a in arms {
                m = m
                    .max(max_var_id_pattern(&a.pattern))
                    .max(max_var_id_step(&a.proof));
            }
            m
        }
        ProofStep::DefUnfold {
            args,
            precond_proofs,
            ..
        } => args.iter().map(max_var_id_term).max().unwrap_or(0).max(
            precond_proofs
                .iter()
                .map(max_var_id_step)
                .max()
                .unwrap_or(0),
        ),
        ProofStep::Rewrite {
            eq_proof,
            base_proof,
            result_prop,
            ..
        } => max_var_id_step(eq_proof)
            .max(max_var_id_step(base_proof))
            .max(max_var_id_prop(result_prop)),
        ProofStep::LinearArith { goal, .. } => max_var_id_prop(goal),
        ProofStep::ListInduct {
            var,
            predicate,
            base,
            head_var,
            tail_var,
            step,
            ..
        } => var
            .0
            .max(head_var.0)
            .max(tail_var.0)
            .max(max_var_id_prop(predicate))
            .max(max_var_id_step(base))
            .max(max_var_id_step(step)),
        ProofStep::MapInduct {
            var,
            predicate,
            base,
            rest_var,
            key_var,
            val_var,
            step,
            ..
        } => var
            .0
            .max(rest_var.0)
            .max(key_var.0)
            .max(val_var.0)
            .max(max_var_id_prop(predicate))
            .max(max_var_id_step(base))
            .max(max_var_id_step(step)),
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

fn encode_step(step: &ProofStep, out: &mut Vec<u8>) {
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
        ProofStep::Cut {
            name,
            prop,
            proof,
            cont,
        } => {
            out.push(18);
            push_bytes(out, name.as_bytes());
            encode_prop_canon(prop, out);
            encode_step(proof, out);
            encode_step(cont, out);
        }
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

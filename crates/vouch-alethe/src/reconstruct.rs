use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use vouch_kernel::{
    AdmittedEnv, DefId, ObligationId, ProofModule, ProofObligation, ProofStep, ReduceRule,
    RewriteDir, TheoremDecl, UniversalCertificate, VarId, VclBinOp, VclContainerOp, VclProp,
    VclTerm, VclType, VclUnaryOp, VclValue, admit_env_with_proof_module,
    admit_prefix_for_obligations, check_proof_against_obligations_with_source,
    compute_vcl_env_digests, props_alpha_eq, subst_term, subst_term_many, terms_alpha_eq,
};
use vouch_lower::LoweredEnv;
use vouch_sir::SirModule;

use crate::ast::{AletheCommand, SExpr};
use crate::error::AletheError;
use crate::parser::parse_alethe;
use crate::terms::{
    PeeledObligation, TermEnv, TranslatedExpr, bigint_lcm, flatten_and_props, flatten_or_props,
    fold_and_props, fold_or_props, parse_rational_arg, peel_obligation,
};

/// Output of untrusted Alethe-to-`ProofModule` reconstruction (prior to kernel checking).
#[derive(Debug, Clone)]
pub struct ReconstructedAlethe {
    pub proof_module: ProofModule,
    pub obligation_id: ObligationId,
    pub steps_reconstructed: usize,
    pub alethe_rules_used: Vec<String>,
}

/// End-to-end output of reconstructing an Alethe proof and verifying it with `vouch-kernel`.
#[derive(Debug, Clone)]
pub struct AletheProveOutput {
    pub reconstructed: ReconstructedAlethe,
    pub certs: Vec<UniversalCertificate>,
    pub smt2: Option<String>,
}

/// Resolve a target `ProofObligation` by optional selector.
///
/// - When `selector` is `None`: returns the single obligation if `obligations.len() == 1`,
///   otherwise returns `ObligationNotFound` (empty) or `AmbiguousObligation` (> 1).
/// - When `selector` is `Some(sel)`: matches by exact `display_id()`, then exact `theorem_key()`,
///   then unique `law_name`.
pub fn resolve_obligation<'a>(
    obligations: &'a [ProofObligation],
    selector: Option<&str>,
) -> Result<&'a ProofObligation, AletheError> {
    let Some(sel) = selector else {
        return match obligations {
            [] => Err(AletheError::ObligationNotFound {
                selector: "<default>".to_string(),
            }),
            [only] => Ok(only),
            many => Err(AletheError::AmbiguousObligation {
                selector: "<default>".to_string(),
                matches: many.iter().map(|o| o.id.display_id()).collect(),
            }),
        };
    };

    let exact_display: Vec<&ProofObligation> = obligations
        .iter()
        .filter(|o| o.id.display_id() == sel)
        .collect();
    if exact_display.len() == 1 {
        return Ok(exact_display[0]);
    }
    if exact_display.len() > 1 {
        return Err(AletheError::AmbiguousObligation {
            selector: sel.to_string(),
            matches: exact_display.iter().map(|o| o.id.display_id()).collect(),
        });
    }

    let exact_key: Vec<&ProofObligation> = obligations
        .iter()
        .filter(|o| o.id.theorem_key() == sel)
        .collect();
    if exact_key.len() == 1 {
        return Ok(exact_key[0]);
    }
    if exact_key.len() > 1 {
        return Err(AletheError::AmbiguousObligation {
            selector: sel.to_string(),
            matches: exact_key.iter().map(|o| o.id.display_id()).collect(),
        });
    }

    let by_law: Vec<&ProofObligation> = obligations
        .iter()
        .filter(|o| !o.id.law_name.is_empty() && o.id.law_name == sel)
        .collect();
    if by_law.len() == 1 {
        return Ok(by_law[0]);
    }
    if by_law.len() > 1 {
        return Err(AletheError::AmbiguousObligation {
            selector: sel.to_string(),
            matches: by_law.iter().map(|o| o.id.display_id()).collect(),
        });
    }

    Err(AletheError::ObligationNotFound {
        selector: sel.to_string(),
    })
}

/// Untrusted Alethe 2.0 proof reconstructor.
///
/// Parses `alethe_src`, translates all SMT-LIB2 terms/formulas against `admitted` and `obligation`,
/// reconstructs every supported Alethe rule into primitive `vouch_kernel::ProofStep` trees, and
/// fails closed on any unsupported rule (`trust`, `hole`, `all_simplify`, unknown rules),
/// untrusted assumption, tampered Farkas certificate, or resolution mismatch.
pub fn reconstruct_for_obligation(
    alethe_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
    obligation: &ProofObligation,
) -> Result<ReconstructedAlethe, AletheError> {
    let parsed = parse_alethe(alethe_src)?;

    // Fail-closed pre-scan: reject any unsupported rule anywhere in the proof
    // (including dead/unused steps) BEFORE reconstructing anything.
    for cmd in &parsed.commands {
        if let AletheCommand::Step { id, rule, .. } = cmd
            && !is_supported_rule(rule)
        {
            return Err(AletheError::UnsupportedRule {
                step_id: id.clone(),
                rule: rule.clone(),
            });
        }
    }

    let peeled = peel_obligation(module, obligation);
    let mut term_env = TermEnv::new(admitted, &peeled, obligation);
    let mut pgen = ProofGen::new();

    // Create stable kernel hypothesis names for the peeled obligation antecedents and negated goal.
    let ob_ant_hyps: Vec<(String, VclProp)> = peeled
        .antecedents
        .iter()
        .enumerate()
        .map(|(i, p)| (format!("__ob_ant_{i}"), p.clone()))
        .collect();
    let ob_neg_goal_hyp = "__ob_neg_goal".to_string();
    let ob_neg_goal_prop = VclProp::Not(Box::new(peeled.conclusion.clone()));

    let mut ctx = ReconstructCtx {
        term_env: &mut term_env,
        pgen: &mut pgen,
        peeled: &peeled,
        ob_ant_hyps: &ob_ant_hyps,
        ob_neg_goal_hyp: &ob_neg_goal_hyp,
        ob_neg_goal_prop: &ob_neg_goal_prop,
        rules_used: BTreeSet::new(),
        steps_reconstructed: 0,
    };

    let mut root_steps: BTreeMap<String, DerivedStep> = BTreeMap::new();
    let (cuts, final_step_opt) = ctx.reconstruct_block(&parsed.commands, &mut root_steps, None)?;

    let final_step = final_step_opt.ok_or_else(|| AletheError::InvalidStep {
        step_id: "<eof>".to_string(),
        message: "Alethe proof contains no refutation steps".to_string(),
    })?;

    if !final_step.clause.is_empty() {
        return Err(AletheError::InvalidStep {
            step_id: final_step.alethe_id,
            message: format!(
                "Alethe proof must end with an empty clause `(cl)` refutation, got {} literal(s)",
                final_step.clause.len()
            ),
        });
    }

    // Wrap the linear Cut chain ending in `Assume(final_step.hyp_name)` (which proves `bot()`).
    let mut proof_of_false = ProofStep::Assume(final_step.hyp_name);
    for (hyp_name, prop, proof) in cuts.into_iter().rev() {
        proof_of_false = ProofStep::Cut {
            name: hyp_name,
            prop,
            proof: Box::new(proof),
            cont: Box::new(proof_of_false),
        };
    }

    // Close the proof by contradiction to derive `peeled.conclusion`.
    let mut body_proof = ProofStep::ByContradiction {
        hyp_name: ob_neg_goal_hyp.clone(),
        target: Box::new(peeled.conclusion.clone()),
        proof_of_false: Box::new(proof_of_false),
    };

    // Discharge peeled antecedents via `ImplIntro`.
    for (ant_hyp, ant_prop) in ob_ant_hyps.iter().rev() {
        body_proof = ProofStep::ImplIntro {
            hyp_name: ant_hyp.clone(),
            antecedent: ant_prop.clone(),
            body: Box::new(body_proof),
        };
    }

    let mut unquantified_statement = peeled.conclusion.clone();
    for ant in peeled.antecedents.iter().rev() {
        unquantified_statement =
            VclProp::Implies(Box::new(ant.clone()), Box::new(unquantified_statement));
    }

    // Bind distinct outer universal parameters via `TheoremDecl::params` so `vouch-kernel`
    // enters them directly into scope (preserving human names in `proved_proposition` and
    // saving N stack frames of nested `ForallIntro`). Fall back to `ForallIntro` only if
    // shadowed duplicate `VarId`s occur.
    let mut seen_param_ids = BTreeSet::new();
    let all_params_distinct = peeled
        .forall_params
        .iter()
        .all(|(vid, _, _)| seen_param_ids.insert(*vid));

    let (thm_params, thm_statement, thm_proof) = if all_params_distinct {
        (
            peeled.forall_params.clone(),
            unquantified_statement,
            body_proof,
        )
    } else {
        let mut p = body_proof;
        for (vid, _, ty) in peeled.forall_params.iter().rev() {
            p = ProofStep::ForallIntro {
                var: *vid,
                ty: ty.clone(),
                body: Box::new(p),
            };
        }
        (Vec::new(), obligation.goal.clone(), p)
    };

    let expected_target_digest = admitted
        .get(obligation.target_def)
        .map(|a| a.digest.clone())
        .or_else(|| {
            compute_vcl_env_digests(&lowered.env)
                .ok()
                .and_then(|(m, _)| m.get(&obligation.target_def).cloned())
        });
    let theorem = TheoremDecl {
        theorem_id: obligation.id.display_id(),
        target_def: obligation.target_def,
        expected_target_digest,
        params: thm_params,
        statement: thm_statement,
        proof: thm_proof,
    };

    let proof_module = ProofModule {
        module_name: format!("alethe::{}", obligation.id.display_id()),
        helper_defs: Vec::new(),
        lemmas: Vec::new(),
        theorems: vec![theorem],
    };

    Ok(ReconstructedAlethe {
        proof_module,
        obligation_id: obligation.id.clone(),
        steps_reconstructed: ctx.steps_reconstructed,
        alethe_rules_used: ctx.rules_used.into_iter().collect(),
    })
}

/// Reconstruct an Alethe 2.0 proof and submit it to `vouch-kernel` for independent verification
/// and certificate issuance (`proof_source = "alethe-reconstructed"`).
///
/// Certificates are NEVER minted directly by `vouch-alethe`; every certificate comes
/// exclusively from `vouch_kernel::check_proof_against_obligations_with_source`.
pub fn prove_alethe_obligation(
    alethe_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
    obligation: &ProofObligation,
    max_eval_steps: u64,
) -> Result<AletheProveOutput, AletheError> {
    let reconstructed =
        reconstruct_for_obligation(alethe_src, module, lowered, admitted, obligation)?;
    let certs = check_proof_against_obligations_with_source(
        admitted,
        obligations,
        &reconstructed.proof_module,
        max_eval_steps,
        "alethe-reconstructed",
    )?;
    Ok(AletheProveOutput {
        reconstructed,
        certs,
        smt2: None,
    })
}

/// Reconstruct and verify an Alethe 2.0 proof when `lowered.env` may contain pending
/// `CheckedConstruct` obligations: admits the topological prefix strictly free of unproved
/// `CheckedFromProved` sites (`admit_prefix_for_obligations`), reconstructs `target_ob`, and
/// delegates two-stage topological admission + certificate issuance to
/// `vouch_kernel::admit_env_with_proof_module(..., "alethe-reconstructed")`.
pub fn prove_alethe_for_unadmitted_env(
    alethe_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    obligations: &[ProofObligation],
    target_ob: &ProofObligation,
    max_eval_steps: u64,
) -> Result<(AdmittedEnv, AletheProveOutput), AletheError> {
    let prefix_admitted = admit_prefix_for_obligations(&lowered.env)?;
    let reconstructed =
        reconstruct_for_obligation(alethe_src, module, lowered, &prefix_admitted, target_ob)?;
    let (full_admitted, certs) = admit_env_with_proof_module(
        &lowered.env,
        obligations,
        &reconstructed.proof_module,
        max_eval_steps,
        "alethe-reconstructed",
    )?;
    Ok((
        full_admitted,
        AletheProveOutput {
            reconstructed,
            certs,
            smt2: None,
        },
    ))
}

fn is_supported_rule(rule: &str) -> bool {
    matches!(
        rule,
        // Structural
        "subproof"
            | "reordering"
            | "contraction"
            | "weakening"
            // Core propositional & resolution
            | "true"
            | "false"
            | "not_not"
            | "and"
            | "and_pos"
            | "and_neg"
            | "not_and"
            | "or"
            | "or_pos"
            | "or_neg"
            | "not_or"
            | "implies"
            | "implies_pos"
            | "implies_neg"
            | "implies_neg1"
            | "implies_neg2"
            | "not_implies1"
            | "not_implies2"
            | "equiv_pos1"
            | "equiv_pos2"
            | "equiv_neg1"
            | "equiv_neg2"
            | "equiv1"
            | "equiv2"
            | "not_equiv1"
            | "not_equiv2"
            | "ite_intro"
            | "ite1"
            | "ite2"
            | "not_ite1"
            | "not_ite2"
            | "ite_pos1"
            | "ite_pos2"
            | "ite_neg1"
            | "ite_neg2"
            | "resolution"
            | "th_resolution"
            // QF_UF & definition unfolding
            | "refl"
            | "symm"
            | "trans"
            | "cong"
            | "eq_reflexive"
            | "eq_transitive"
            | "eq_congruent"
            | "eq_congruent_pred"
            | "eq_simplify"
            | "def_unfold"
            | "beta"
            // QF_LIA
            | "la_generic"
            | "la_disequality"
            | "la_totality"
            | "la_tautology"
            | "lia_generic"
            | "sum_simplify"
            | "prod_simplify"
            | "comp_simplify"
    )
}

#[derive(Debug, Clone)]
struct DerivedStep {
    alethe_id: String,
    hyp_name: String,
    clause: Vec<VclProp>,
    raw_exprs: Vec<SExpr>,
}

type CutBinding = (String, VclProp, ProofStep);

struct AnchorFrame {
    local_assumes: Vec<(String, String, VclProp)>, // (alethe_id, raw_hyp_name, prop)
}

struct ReconstructCtx<'a, 'env> {
    term_env: &'a mut TermEnv<'env>,
    pgen: &'a mut ProofGen,
    peeled: &'a PeeledObligation,
    ob_ant_hyps: &'a [(String, VclProp)],
    ob_neg_goal_hyp: &'a str,
    ob_neg_goal_prop: &'a VclProp,
    rules_used: BTreeSet<String>,
    steps_reconstructed: usize,
}

impl<'a, 'env> ReconstructCtx<'a, 'env> {
    fn reconstruct_block(
        &mut self,
        commands: &[AletheCommand],
        visible: &mut BTreeMap<String, DerivedStep>,
        mut anchor_frame: Option<&mut AnchorFrame>,
    ) -> Result<(Vec<CutBinding>, Option<DerivedStep>), AletheError> {
        let mut cuts: Vec<CutBinding> = Vec::new();
        let mut last_step: Option<DerivedStep> = None;
        let mut idx = 0usize;

        while idx < commands.len() {
            match &commands[idx] {
                AletheCommand::DefineFun {
                    name,
                    params,
                    ret_sort,
                    body,
                } => {
                    self.term_env
                        .register_define_fun(name, params, ret_sort, body)?;
                    idx += 1;
                }
                AletheCommand::Assume { id, term } => {
                    let prop = self.term_env.translate_prop(term, Some(id))?;
                    let hyp_name = self.pgen.fresh_hyp("step");

                    if let Some(frame) = anchor_frame.as_deref_mut() {
                        // Inside an anchor: local assumption, discharged by closing `subproof`.
                        let raw_hyp = self.pgen.fresh_hyp("loc_assume");
                        let lifted = self
                            .pgen
                            .lift_unit(ProofStep::Assume(raw_hyp.clone()), &prop);
                        frame
                            .local_assumes
                            .push((id.clone(), raw_hyp, prop.clone()));
                        cuts.push((
                            hyp_name.clone(),
                            enc_clause(std::slice::from_ref(&prop)),
                            lifted,
                        ));
                    } else {
                        // Top-level assume: strictly validated against obligation antecedents,
                        // negated goal, or admitted precondition-free VclDef unfolding.
                        let proof_of_prop = self.reconstruct_top_assume(id, &prop)?;
                        let lifted = self.pgen.lift_unit(proof_of_prop, &prop);
                        cuts.push((
                            hyp_name.clone(),
                            enc_clause(std::slice::from_ref(&prop)),
                            lifted,
                        ));
                    }

                    self.rules_used.insert("assume".to_string());
                    self.steps_reconstructed += 1;

                    let derived = DerivedStep {
                        alethe_id: id.clone(),
                        hyp_name,
                        clause: vec![prop],
                        raw_exprs: vec![term.clone()],
                    };
                    visible.insert(id.clone(), derived.clone());
                    last_step = Some(derived);
                    idx += 1;
                }
                AletheCommand::Anchor { step_id, args } => {
                    // Find the matching closing `(step step_id ...)`.
                    let close_idx = find_matching_anchor_close(commands, idx, step_id)?;
                    let inner_cmds = &commands[idx + 1..close_idx];
                    let AletheCommand::Step {
                        id: close_id,
                        clause: close_raw_clause,
                        rule: close_rule,
                        premises: close_premises,
                        args: close_args,
                    } = &commands[close_idx]
                    else {
                        return Err(invalid_step(
                            step_id,
                            "anchor close index does not point to a matching step",
                        ));
                    };

                    if close_rule != "subproof" {
                        return Err(AletheError::UnsupportedRule {
                            step_id: close_id.clone(),
                            rule: close_rule.clone(),
                        });
                    }
                    if !close_args.is_empty() {
                        return Err(AletheError::InvalidStep {
                            step_id: close_id.clone(),
                            message: "subproof closing step does not accept `:args`".to_string(),
                        });
                    }

                    self.term_env.push_scope();
                    let introduced_vars = self.term_env.apply_anchor_args(args, step_id)?;

                    let mut inner_visible = visible.clone();
                    let mut inner_frame = AnchorFrame {
                        local_assumes: Vec::new(),
                    };
                    let inner_res = self.reconstruct_block(
                        inner_cmds,
                        &mut inner_visible,
                        Some(&mut inner_frame),
                    );
                    self.term_env.pop_scope();
                    let (inner_cuts, inner_last) = inner_res?;

                    if !introduced_vars.is_empty() {
                        return Err(AletheError::UnsupportedRule {
                            step_id: close_id.clone(),
                            rule: format!("{close_rule}(var-decl)"),
                        });
                    }

                    let inner_final = if let Some(prem_id) = close_premises.last() {
                        inner_visible.get(prem_id).cloned().ok_or_else(|| {
                            AletheError::InvalidStep {
                                step_id: close_id.clone(),
                                message: format!("subproof premise '{prem_id}' not found"),
                            }
                        })?
                    } else {
                        inner_last.ok_or_else(|| AletheError::InvalidStep {
                            step_id: close_id.clone(),
                            message: "empty anchor subproof has no final step".to_string(),
                        })?
                    };

                    let mut close_clause = Vec::with_capacity(close_raw_clause.len());
                    for lit in close_raw_clause {
                        close_clause.push(self.term_env.translate_prop(lit, Some(close_id))?);
                    }

                    let subproof_step = self.reconstruct_subproof_close(
                        close_id,
                        &close_clause,
                        &inner_frame.local_assumes,
                        inner_cuts,
                        &inner_final,
                    )?;

                    self.rules_used.insert("anchor".to_string());
                    self.rules_used.insert("subproof".to_string());
                    self.steps_reconstructed += 1;

                    let hyp_name = self.pgen.fresh_hyp("step");
                    cuts.push((hyp_name.clone(), enc_clause(&close_clause), subproof_step));
                    let derived = DerivedStep {
                        alethe_id: close_id.clone(),
                        hyp_name,
                        clause: close_clause,
                        raw_exprs: close_raw_clause.clone(),
                    };
                    visible.insert(close_id.clone(), derived.clone());
                    last_step = Some(derived);
                    idx = close_idx + 1;
                }
                AletheCommand::Step {
                    id,
                    clause: raw_clause,
                    rule,
                    premises,
                    args,
                } => {
                    let mut clause = Vec::with_capacity(raw_clause.len());
                    for lit in raw_clause {
                        clause.push(self.term_env.translate_prop(lit, Some(id))?);
                    }

                    let mut prem_steps = Vec::with_capacity(premises.len());
                    for pid in premises {
                        let p =
                            visible
                                .get(pid)
                                .cloned()
                                .ok_or_else(|| AletheError::InvalidStep {
                                    step_id: id.clone(),
                                    message: format!("unknown or out-of-scope premise '{pid}'"),
                                })?;
                        prem_steps.push(p);
                    }

                    let proof_step =
                        self.reconstruct_step(id, rule, &clause, raw_clause, &prem_steps, args)?;

                    self.rules_used.insert(rule.clone());
                    self.steps_reconstructed += 1;

                    let hyp_name = self.pgen.fresh_hyp("step");
                    cuts.push((hyp_name.clone(), enc_clause(&clause), proof_step));
                    let derived = DerivedStep {
                        alethe_id: id.clone(),
                        hyp_name,
                        clause,
                        raw_exprs: raw_clause.clone(),
                    };
                    visible.insert(id.clone(), derived.clone());
                    last_step = Some(derived);
                    idx += 1;
                }
            }
        }

        Ok((cuts, last_step))
    }

    fn reconstruct_top_assume(
        &mut self,
        step_id: &str,
        prop: &VclProp,
    ) -> Result<ProofStep, AletheError> {
        // (a) Obligation antecedents (direct, bridged, or conjuncts of an antecedent).
        for (ant_hyp, ant_prop) in self.ob_ant_hyps {
            if let Some(step) =
                self.pgen
                    .try_derive_from_hyp(ProofStep::Assume(ant_hyp.clone()), ant_prop, prop)
            {
                return Ok(step);
            }
        }

        // (b) Negated conclusion `¬Q` (direct or bridged).
        if let Some(step) = self.pgen.try_derive_from_hyp(
            ProofStep::Assume(self.ob_neg_goal_hyp.to_string()),
            self.ob_neg_goal_prop,
            prop,
        ) {
            return Ok(step);
        }

        // (b') Negated full implication `¬(A_0 ==> ... ==> A_{m-1} ==> Q)` when antecedents exist.
        if !self.peeled.antecedents.is_empty() {
            let mut full_imp = self.peeled.conclusion.clone();
            for ant in self.peeled.antecedents.iter().rev() {
                full_imp = VclProp::Implies(Box::new(ant.clone()), Box::new(full_imp));
            }
            let neg_full = VclProp::Not(Box::new(full_imp.clone()));
            let h_imp = self.pgen.fresh_hyp("neg_full");
            let mut cur = ProofStep::Assume(h_imp.clone());
            for (ant_hyp, _) in self.ob_ant_hyps {
                cur = ProofStep::ModusPonens {
                    imp: Box::new(cur),
                    ant: Box::new(ProofStep::Assume(ant_hyp.clone())),
                };
            }
            let proof_neg_full = ProofStep::NotIntro {
                hyp_name: h_imp,
                prop: Box::new(full_imp),
                proof_of_false: Box::new(ProofStep::Contradiction {
                    hyp_a: Box::new(cur),
                    hyp_b: Box::new(ProofStep::Assume(self.ob_neg_goal_hyp.to_string())),
                    target: bot(),
                }),
            };
            if let Some(step) = self
                .pgen
                .try_derive_from_hyp(proof_neg_full, &neg_full, prop)
            {
                return Ok(step);
            }
        }

        // (c) `Checked<T, P>` witness invariant `(<P> (checked_value t))` or
        // `(= (<P> (checked_value t)) true)`: permitted ONLY when `t` translates to a valid term
        // of type `VclType::Checked { pred, .. }` with `pred == <P>`, reconstructed directly via
        // `ProofStep::CheckedPred(t)`.
        if let Some(step) = self.try_reconstruct_checked_pred_assume(prop) {
            return Ok(step);
        }

        // (d) Admitted precondition-free VclDef unfolding `(= (f args...) body[args/params])`,
        // reconstructed strictly via `ProofStep::DefUnfold` (never trusted as an axiom).
        if let VclProp::Eq(lhs, rhs) = prop
            && let Some((callee, args, reversed)) =
                self.term_env.match_admitted_def_unfold(lhs, rhs)
        {
            let unfold = ProofStep::DefUnfold {
                callee,
                args,
                precond_proofs: Vec::new(),
            };
            return Ok(if reversed {
                ProofStep::Sym(Box::new(unfold))
            } else {
                unfold
            });
        }

        Err(AletheError::UntrustedAssume {
            step_id: step_id.to_string(),
            message: "assumption does not match any obligation antecedent, negated goal, active anchor assumption, Checked<T, P> witness predicate, or admitted precondition-free definition unfolding".to_string(),
        })
    }

    fn try_reconstruct_checked_pred_assume(&self, prop: &VclProp) -> Option<ProofStep> {
        fn extract_checked_pred_call(term: &VclTerm) -> Option<(DefId, &VclTerm)> {
            let VclTerm::Call { callee, args, .. } = term else {
                return None;
            };
            if args.len() != 1 {
                return None;
            }
            let VclTerm::CheckedValue { expr, .. } = &args[0] else {
                return None;
            };
            Some((*callee, expr.as_ref()))
        }

        let verify = |callee: DefId, inner_t: &VclTerm| -> Option<ProofStep> {
            let VclType::Checked { pred, .. } = self.term_env.infer_type(inner_t)? else {
                return None;
            };
            if pred == callee {
                Some(ProofStep::CheckedPred(inner_t.clone()))
            } else {
                None
            }
        };

        match prop {
            VclProp::BoolTrue(call_t) => {
                let (callee, inner_t) = extract_checked_pred_call(call_t)?;
                verify(callee, inner_t)
            }
            VclProp::Eq(lhs, rhs) if is_bool_lit_term(rhs, true) => {
                let (callee, inner_t) = extract_checked_pred_call(lhs)?;
                let cp = verify(callee, inner_t)?;
                Some(ProofStep::BoolTrueElim(Box::new(cp)))
            }
            VclProp::Eq(lhs, rhs) if is_bool_lit_term(lhs, true) => {
                let (callee, inner_t) = extract_checked_pred_call(rhs)?;
                let cp = verify(callee, inner_t)?;
                Some(ProofStep::Sym(Box::new(ProofStep::BoolTrueElim(Box::new(
                    cp,
                )))))
            }
            _ => None,
        }
    }

    fn reconstruct_subproof_close(
        &mut self,
        step_id: &str,
        close_clause: &[VclProp],
        local_assumes: &[(String, String, VclProp)],
        inner_cuts: Vec<CutBinding>,
        inner_final: &DerivedStep,
    ) -> Result<ProofStep, AletheError> {
        // Expected closing clause: `[Not(A_0), ..., Not(A_{p-1}), L_0, ..., L_{q-1}]`
        // (matching each local assumption and final inner literal under alpha-equivalence).
        let expected_len = local_assumes.len() + inner_final.clause.len();
        if close_clause.len() != expected_len {
            return Err(AletheError::InvalidStep {
                step_id: step_id.to_string(),
                message: format!(
                    "subproof closing clause length mismatch: expected {expected_len} ({} discharged assumption(s) + {} final literal(s)), got {}",
                    local_assumes.len(),
                    inner_final.clause.len(),
                    close_clause.len()
                ),
            });
        }

        let mut assume_slot = Vec::with_capacity(local_assumes.len());
        let mut final_slot = Vec::with_capacity(inner_final.clause.len());
        let mut used = vec![false; close_clause.len()];

        for (aid, _, aprop) in local_assumes {
            let neg_a = VclProp::Not(Box::new(aprop.clone()));
            let pos = close_clause
                .iter()
                .enumerate()
                .find(|(idx, lit)| !used[*idx] && props_alpha_eq(lit, &neg_a))
                .map(|(idx, _)| idx)
                .ok_or_else(|| AletheError::InvalidStep {
                    step_id: step_id.to_string(),
                    message: format!(
                        "subproof closing clause failed to discharge local assumption '{aid}'"
                    ),
                })?;
            used[pos] = true;
            assume_slot.push(pos);
        }

        for flit in &inner_final.clause {
            let pos = close_clause
                .iter()
                .enumerate()
                .find(|(idx, lit)| !used[*idx] && props_alpha_eq(lit, flit))
                .map(|(idx, _)| idx)
                .ok_or_else(|| AletheError::InvalidStep {
                    step_id: step_id.to_string(),
                    message: "subproof closing clause missing literal from inner final step"
                        .to_string(),
                })?;
            used[pos] = true;
            final_slot.push(pos);
        }

        self.pgen.wrap_clause_intros(close_clause, |pgen, hyps| {
            // Feed outer `Not(L_j)` into `inner_final` to produce `bot()`.
            let neg_final_args: Vec<ProofStep> = final_slot
                .iter()
                .map(|&idx| ProofStep::Assume(hyps[idx].clone()))
                .collect();
            let mut body = apply_clause(
                ProofStep::Assume(inner_final.hyp_name.clone()),
                neg_final_args,
            );

            // Wrap inner Cut chain.
            for (hname, prop, proof) in inner_cuts.into_iter().rev() {
                body = ProofStep::Cut {
                    name: hname,
                    prop,
                    proof: Box::new(proof),
                    cont: Box::new(body),
                };
            }

            // Discharge each local assumption `raw_hyp: A_i` from `hyps[slot]: Not(Not(A_i))` via DNE.
            for ((_, raw_hyp, aprop), &slot) in local_assumes.iter().zip(&assume_slot).rev() {
                let derived_a = pgen.prove_dne(ProofStep::Assume(hyps[slot].clone()), aprop);
                body = ProofStep::Cut {
                    name: raw_hyp.clone(),
                    prop: aprop.clone(),
                    proof: Box::new(derived_a),
                    cont: Box::new(body),
                };
            }

            Ok(body)
        })
    }

    fn reconstruct_step(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        match rule {
            "reordering" => self.rule_reordering(step_id, clause, premises),
            "contraction" => self.rule_contraction(step_id, clause, premises),
            "weakening" => self.rule_weakening(step_id, clause, premises),
            "true" => self.rule_true(step_id, clause, premises),
            "false" => self.rule_false(step_id, clause, premises),
            "not_not" => self.rule_not_not(step_id, clause, premises),
            "and" => self.rule_and(step_id, clause, premises, args),
            "and_pos" => self.rule_and_pos(step_id, clause, premises, args),
            "and_neg" => self.rule_and_neg(step_id, clause, premises),
            "not_and" => self.rule_not_and(step_id, clause, premises),
            "or" => self.rule_or(step_id, clause, premises),
            "or_pos" => self.rule_or_pos(step_id, clause, premises),
            "or_neg" => self.rule_or_neg(step_id, clause, premises, args),
            "not_or" => self.rule_not_or(step_id, clause, premises, args),
            "implies" => self.rule_implies(step_id, clause, premises),
            "implies_pos" => self.rule_implies_pos(step_id, clause, premises),
            "implies_neg" | "implies_neg1" | "implies_neg2" => {
                self.rule_implies_neg(step_id, rule, clause, premises)
            }
            "not_implies1" => self.rule_not_implies(step_id, clause, premises, true),
            "not_implies2" => self.rule_not_implies(step_id, clause, premises, false),
            "equiv_pos1" | "equiv_pos2" | "equiv_neg1" | "equiv_neg2" => {
                self.rule_equiv_axiom(step_id, rule, clause, raw_clause, premises)
            }
            "equiv1" | "equiv2" | "not_equiv1" | "not_equiv2" => {
                self.rule_equiv_elim(step_id, rule, clause, raw_clause, premises)
            }
            "ite_intro" => self.rule_ite_intro(step_id, clause, raw_clause, premises),
            "ite1" | "ite2" | "ite_pos1" | "ite_pos2" => {
                self.rule_ite_pos(step_id, rule, clause, raw_clause, premises)
            }
            "not_ite1" | "not_ite2" | "ite_neg1" | "ite_neg2" => {
                self.rule_ite_neg(step_id, rule, clause, raw_clause, premises)
            }
            "resolution" | "th_resolution" => self.rule_resolution(step_id, clause, premises, args),
            "refl" | "eq_reflexive" => self.rule_refl(step_id, clause, premises),
            "symm" => self.rule_symm(step_id, clause, premises),
            "trans" => self.rule_trans(step_id, clause, premises),
            "eq_transitive" => self.rule_eq_transitive(step_id, clause, premises),
            "cong" => self.rule_cong(step_id, clause, premises),
            "eq_congruent" => self.rule_eq_congruent(step_id, clause, premises),
            "eq_congruent_pred" => {
                self.rule_eq_congruent_pred(step_id, clause, raw_clause, premises)
            }
            "eq_simplify" => self.rule_eq_simplify(step_id, clause, premises),
            "def_unfold" => self.rule_def_unfold(step_id, clause, premises),
            "beta" => self.rule_beta(step_id, clause, premises),
            "la_generic" => self.rule_la_generic(step_id, clause, premises, args),
            "la_disequality" => self.rule_la_disequality(step_id, clause, premises),
            "la_totality" => self.rule_la_totality(step_id, clause, premises),
            "la_tautology" => self.rule_la_tautology(step_id, clause, premises),
            "lia_generic" => self.rule_lia_generic(step_id, clause, premises, args),
            "sum_simplify" | "prod_simplify" => {
                self.rule_arith_eq_simplify(step_id, rule, clause, premises)
            }
            "comp_simplify" => self.rule_comp_simplify(step_id, clause, premises),
            other => Err(AletheError::UnsupportedRule {
                step_id: step_id.to_string(),
                rule: other.to_string(),
            }),
        }
    }

    // -------------------------------------------------------------------------
    // Group A: Structural clause manipulation
    // -------------------------------------------------------------------------

    fn rule_reordering(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "reordering", premises)?;
        if prem.clause.len() != clause.len() {
            return Err(invalid_step(
                step_id,
                "reordering conclusion must have the same number of literals as premise",
            ));
        }
        let mut used = vec![false; clause.len()];
        let mut mapping = Vec::with_capacity(prem.clause.len());
        for plit in &prem.clause {
            let pos = clause
                .iter()
                .enumerate()
                .find(|(i, clit)| !used[*i] && props_alpha_eq(plit, clit))
                .map(|(i, _)| i)
                .ok_or_else(|| {
                    invalid_step(
                        step_id,
                        "reordering conclusion is not a permutation of premise",
                    )
                })?;
            used[pos] = true;
            mapping.push(pos);
        }
        self.pgen.wrap_clause_intros(clause, |_, hyps| {
            let args = mapping
                .iter()
                .map(|&i| ProofStep::Assume(hyps[i].clone()))
                .collect();
            Ok(apply_clause(ProofStep::Assume(prem.hyp_name.clone()), args))
        })
    }

    fn rule_contraction(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "contraction", premises)?;
        let mut mapping = Vec::with_capacity(prem.clause.len());
        for plit in &prem.clause {
            let pos = clause
                .iter()
                .position(|clit| props_alpha_eq(plit, clit))
                .ok_or_else(|| {
                    invalid_step(
                        step_id,
                        "contraction conclusion drops a literal present in premise",
                    )
                })?;
            mapping.push(pos);
        }
        for clit in clause {
            if !prem.clause.iter().any(|p| props_alpha_eq(p, clit)) {
                return Err(invalid_step(
                    step_id,
                    "contraction conclusion introduces a literal absent from premise",
                ));
            }
        }
        self.pgen.wrap_clause_intros(clause, |_, hyps| {
            let args = mapping
                .iter()
                .map(|&i| ProofStep::Assume(hyps[i].clone()))
                .collect();
            Ok(apply_clause(ProofStep::Assume(prem.hyp_name.clone()), args))
        })
    }

    fn rule_weakening(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "weakening", premises)?;
        let mut mapping = Vec::with_capacity(prem.clause.len());
        for plit in &prem.clause {
            let pos = clause
                .iter()
                .position(|clit| props_alpha_eq(plit, clit))
                .ok_or_else(|| {
                    invalid_step(
                        step_id,
                        "weakening conclusion must contain all literals of its premise",
                    )
                })?;
            mapping.push(pos);
        }
        self.pgen.wrap_clause_intros(clause, |_, hyps| {
            let args = mapping
                .iter()
                .map(|&i| ProofStep::Assume(hyps[i].clone()))
                .collect();
            Ok(apply_clause(ProofStep::Assume(prem.hyp_name.clone()), args))
        })
    }

    // -------------------------------------------------------------------------
    // Group B: Core propositional rules
    // -------------------------------------------------------------------------

    fn rule_true(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "true", premises)?;
        if clause.len() != 1
            || !props_alpha_eq(&clause[0], &VclProp::BoolTrue(VclTerm::bool_lit(true)))
        {
            return Err(invalid_step(
                step_id,
                "`true` rule must conclude `(cl true)`",
            ));
        }
        let proof_true =
            ProofStep::BoolTrueIntro(Box::new(ProofStep::Refl(VclTerm::bool_lit(true))));
        Ok(self.pgen.lift_unit(proof_true, &clause[0]))
    }

    fn rule_false(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "false", premises)?;
        let expected = VclProp::Not(Box::new(bot()));
        if clause.len() != 1 || !props_alpha_eq(&clause[0], &expected) {
            return Err(invalid_step(
                step_id,
                "`false` rule must conclude `(cl (not false))`",
            ));
        }
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            Ok(pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &bot()))
        })
    }

    fn rule_not_not(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        if premises.is_empty() {
            // Axiom form: `(cl (not (not (not P))) P)`
            if clause.len() != 2 {
                return Err(invalid_step(
                    step_id,
                    "`not_not` without premises must have 2 literals `(not (not (not P))) P`",
                ));
            }
            let expected_first = VclProp::Not(Box::new(VclProp::Not(Box::new(VclProp::Not(
                Box::new(clause[1].clone()),
            )))));
            if !props_alpha_eq(&clause[0], &expected_first) {
                return Err(invalid_step(
                    step_id,
                    "`not_not` conclusion does not match `(cl (not (not (not P))) P)`",
                ));
            }
            let p = clause[1].clone();
            self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                // hyps[0]: Not(Not(Not(Not(P)))), hyps[1]: Not(P)
                let not_p = VclProp::Not(Box::new(p));
                let nnn_p = pgen.prove_dni(ProofStep::Assume(hyps[1].clone()), &not_p);
                Ok(ProofStep::Contradiction {
                    hyp_a: Box::new(nnn_p),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                })
            })
        } else {
            // 1-premise elimination form: `(cl (not (not P)))` -> `(cl P)`
            let prem = expect_one_premise(step_id, "not_not", premises)?;
            if prem.clause.len() != 1 || clause.len() != 1 {
                return Err(invalid_step(
                    step_id,
                    "`not_not` with premise expects unit premise `(not (not P))` and unit conclusion `P`",
                ));
            }
            let expected_prem = VclProp::Not(Box::new(VclProp::Not(Box::new(clause[0].clone()))));
            if !props_alpha_eq(&prem.clause[0], &expected_prem) {
                return Err(invalid_step(
                    step_id,
                    "`not_not` premise does not match `(not (not P))`",
                ));
            }
            let nn_p = self
                .pgen
                .extract_unit(ProofStep::Assume(prem.hyp_name.clone()), &prem.clause[0]);
            let p_step = self.pgen.prove_dne(nn_p, &clause[0]);
            Ok(self.pgen.lift_unit(p_step, &clause[0]))
        }
    }

    fn rule_and(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "and", premises)?;
        if prem.clause.len() != 1 || clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`and` expects unit premise `(and ...)` and unit conclusion",
            ));
        }
        let conj_prop = &prem.clause[0];
        let conjuncts = flatten_and_props(conj_prop);
        let idx = select_indexed_arg(step_id, "and", &conjuncts, &clause[0], args)?;
        let extracted = self
            .pgen
            .extract_unit(ProofStep::Assume(prem.hyp_name.clone()), conj_prop);
        let projected = project_and_conjunct(extracted, conjuncts.len(), idx);
        Ok(self.pgen.lift_unit(projected, &clause[0]))
    }

    fn rule_and_pos(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "and_pos", premises)?;
        if clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                "`and_pos` must conclude `(cl (not (and ...)) F_i)`",
            ));
        }
        let VclProp::Not(conj) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`and_pos` first literal must be `(not (and ...))`",
            ));
        };
        let conjuncts = flatten_and_props(conj);
        let idx = select_indexed_arg(step_id, "and_pos", &conjuncts, &clause[1], args)?;
        let n = conjuncts.len();
        let conj_owned = (**conj).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let conj_step = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &conj_owned);
            let fi = project_and_conjunct(conj_step, n, idx);
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(fi),
                hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_and_neg(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "and_neg", premises)?;
        if clause.len() < 2 {
            return Err(invalid_step(
                step_id,
                "`and_neg` must conclude `(cl (and F_1 ... F_n) (not F_1) ... (not F_n))`",
            ));
        }
        let expected_conjuncts: Vec<VclProp> = clause[1..]
            .iter()
            .map(|lit| match lit {
                VclProp::Not(inner) => Ok((**inner).clone()),
                _ => Err(invalid_step(
                    step_id,
                    "`and_neg` tail literals must all be negated `(not F_i)`",
                )),
            })
            .collect::<Result<_, _>>()?;
        let expected_conj = fold_and_props(&expected_conjuncts);
        if !props_alpha_eq(&clause[0], &expected_conj) {
            return Err(invalid_step(
                step_id,
                "`and_neg` first literal does not match conjunction of tail literals",
            ));
        }
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut proofs = Vec::with_capacity(expected_conjuncts.len());
            for (i, fi) in expected_conjuncts.iter().enumerate() {
                proofs.push(pgen.prove_dne(ProofStep::Assume(hyps[i + 1].clone()), fi));
            }
            let conj_proof = build_and_proof(&proofs);
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(conj_proof),
                hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                target: bot(),
            })
        })
    }

    fn rule_not_and(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "not_and", premises)?;
        if prem.clause.len() != 1 || clause.is_empty() {
            return Err(invalid_step(
                step_id,
                "`not_and` expects unit premise `(not (and F_1 ... F_n))`",
            ));
        }
        let VclProp::Not(conj) = &prem.clause[0] else {
            return Err(invalid_step(
                step_id,
                "`not_and` premise must be `(not (and ...))`",
            ));
        };
        let expected_conjuncts: Vec<VclProp> = clause
            .iter()
            .map(|lit| match lit {
                VclProp::Not(inner) => Ok((**inner).clone()),
                _ => Err(invalid_step(
                    step_id,
                    "`not_and` conclusion literals must all be negated `(not F_i)`",
                )),
            })
            .collect::<Result<_, _>>()?;
        let rebuilt = fold_and_props(&expected_conjuncts);
        if !props_alpha_eq(conj, &rebuilt) {
            return Err(invalid_step(
                step_id,
                "`not_and` conclusion does not match conjuncts of premise",
            ));
        }
        let conj_owned = (**conj).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut proofs = Vec::with_capacity(expected_conjuncts.len());
            for (i, fi) in expected_conjuncts.iter().enumerate() {
                proofs.push(pgen.prove_dne(ProofStep::Assume(hyps[i].clone()), fi));
            }
            let conj_proof = build_and_proof(&proofs);
            let dni_conj = pgen.prove_dni(conj_proof, &conj_owned);
            Ok(apply_clause(
                ProofStep::Assume(prem.hyp_name.clone()),
                vec![dni_conj],
            ))
        })
    }

    fn rule_or(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "or", premises)?;
        if prem.clause.len() != 1 || clause.is_empty() {
            return Err(invalid_step(
                step_id,
                "`or` expects unit premise `(or F_1 ... F_n)` and conclusion `(cl F_1 ... F_n)`",
            ));
        }
        let expected_or = fold_or_props(clause);
        if !props_alpha_eq(&prem.clause[0], &expected_or) {
            return Err(invalid_step(
                step_id,
                "`or` premise does not match disjunction of conclusion literals",
            ));
        }
        let or_prop = prem.clause[0].clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut cur = pgen.extract_unit(ProofStep::Assume(prem.hyp_name.clone()), &or_prop);
            for h in &hyps[..hyps.len() - 1] {
                cur = ProofStep::ModusPonens {
                    imp: Box::new(cur),
                    ant: Box::new(ProofStep::Assume(h.clone())),
                };
            }
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(cur),
                hyp_b: Box::new(ProofStep::Assume(hyps[hyps.len() - 1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_or_pos(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "or_pos", premises)?;
        if clause.len() < 2 {
            return Err(invalid_step(
                step_id,
                "`or_pos` must conclude `(cl (not (or F_1 ... F_n)) F_1 ... F_n)`",
            ));
        }
        let VclProp::Not(disj) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`or_pos` first literal must be `(not (or ...))`",
            ));
        };
        let expected_or = fold_or_props(&clause[1..]);
        if !props_alpha_eq(disj, &expected_or) {
            return Err(invalid_step(
                step_id,
                "`or_pos` first literal does not match disjunction of tail literals",
            ));
        }
        let disj_owned = (**disj).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut cur = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &disj_owned);
            for h in &hyps[1..hyps.len() - 1] {
                cur = ProofStep::ModusPonens {
                    imp: Box::new(cur),
                    ant: Box::new(ProofStep::Assume(h.clone())),
                };
            }
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(cur),
                hyp_b: Box::new(ProofStep::Assume(hyps[hyps.len() - 1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_or_neg(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "or_neg", premises)?;
        if clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                "`or_neg` must conclude `(cl (or F_1 ... F_n) (not F_i))`",
            ));
        }
        let VclProp::Not(fi) = &clause[1] else {
            return Err(invalid_step(
                step_id,
                "`or_neg` second literal must be `(not F_i)`",
            ));
        };
        let disjuncts = flatten_or_props(&clause[0]);
        let idx = select_indexed_arg(step_id, "or_neg", &disjuncts, fi, args)?;
        let fi_owned = (**fi).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let fi_proof = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &fi_owned);
            let or_proof = pgen.build_or_proof(&disjuncts, idx, fi_proof);
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(or_proof),
                hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                target: bot(),
            })
        })
    }

    fn rule_not_or(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "not_or", premises)?;
        if prem.clause.len() != 1 || clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`not_or` expects unit premise `(not (or ...))` and unit conclusion `(not F_i)`",
            ));
        }
        let VclProp::Not(disj) = &prem.clause[0] else {
            return Err(invalid_step(
                step_id,
                "`not_or` premise must be `(not (or ...))`",
            ));
        };
        let VclProp::Not(fi) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`not_or` conclusion must be `(not F_i)`",
            ));
        };
        let disjuncts = flatten_or_props(disj);
        let idx = select_indexed_arg(step_id, "not_or", &disjuncts, fi, args)?;
        let fi_owned = (**fi).clone();
        let disj_owned = (**disj).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let fi_proof = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &fi_owned);
            let or_proof = pgen.build_or_proof(&disjuncts, idx, fi_proof);
            let dni_or = pgen.prove_dni(or_proof, &disj_owned);
            Ok(apply_clause(
                ProofStep::Assume(prem.hyp_name.clone()),
                vec![dni_or],
            ))
        })
    }

    fn rule_implies(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, "implies", premises)?;
        if prem.clause.len() != 1 || clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                "`implies` expects unit premise `(=> A B)` and conclusion `(cl (not A) B)`",
            ));
        }
        let VclProp::Not(a) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`implies` first conclusion literal must be `(not A)`",
            ));
        };
        let expected_imp = VclProp::Implies(a.clone(), Box::new(clause[1].clone()));
        if !props_alpha_eq(&prem.clause[0], &expected_imp) {
            return Err(invalid_step(
                step_id,
                "`implies` premise does not match `(=> A B)`",
            ));
        }
        let a_owned = (**a).clone();
        let imp_prop = prem.clause[0].clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let a_proof = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &a_owned);
            let imp_proof = pgen.extract_unit(ProofStep::Assume(prem.hyp_name.clone()), &imp_prop);
            let b_proof = ProofStep::ModusPonens {
                imp: Box::new(imp_proof),
                ant: Box::new(a_proof),
            };
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(b_proof),
                hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_implies_pos(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "implies_pos", premises)?;
        if clause.len() != 3 {
            return Err(invalid_step(
                step_id,
                "`implies_pos` must conclude `(cl (not (=> A B)) (not A) B)`",
            ));
        }
        let VclProp::Not(imp) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`implies_pos` first literal must be `(not (=> A B))`",
            ));
        };
        let VclProp::Not(a) = &clause[1] else {
            return Err(invalid_step(
                step_id,
                "`implies_pos` second literal must be `(not A)`",
            ));
        };
        let expected_imp = VclProp::Implies(a.clone(), Box::new(clause[2].clone()));
        if !props_alpha_eq(imp, &expected_imp) {
            return Err(invalid_step(
                step_id,
                "`implies_pos` conclusion does not match `(cl (not (=> A B)) (not A) B)`",
            ));
        }
        let imp_owned = (**imp).clone();
        let a_owned = (**a).clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let imp_proof = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &imp_owned);
            let a_proof = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &a_owned);
            let b_proof = ProofStep::ModusPonens {
                imp: Box::new(imp_proof),
                ant: Box::new(a_proof),
            };
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(b_proof),
                hyp_b: Box::new(ProofStep::Assume(hyps[2].clone())),
                target: bot(),
            })
        })
    }

    fn rule_implies_neg(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, rule, premises)?;
        if clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` must have 2 literals `((=> A B) A)` or `((=> A B) (not B))`"),
            ));
        }
        let VclProp::Implies(a, b) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` first literal must be `(=> A B)`"),
            ));
        };
        let allow_neg1 = rule != "implies_neg2";
        let allow_neg2 = rule != "implies_neg1";

        if allow_neg1 && props_alpha_eq(&clause[1], a) {
            let a_owned = (**a).clone();
            let b_owned = (**b).clone();
            return self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                let ha = pgen.fresh_hyp("imp_a");
                let imp_proof = ProofStep::ImplIntro {
                    hyp_name: ha.clone(),
                    antecedent: a_owned,
                    body: Box::new(ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume(ha)),
                        hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                        target: b_owned,
                    }),
                };
                Ok(ProofStep::Contradiction {
                    hyp_a: Box::new(imp_proof),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                })
            });
        }

        let not_b = VclProp::Not(b.clone());
        if allow_neg2 && props_alpha_eq(&clause[1], &not_b) {
            let a_owned = (**a).clone();
            let b_owned = (**b).clone();
            return self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                let b_proof = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &b_owned);
                let ha = pgen.fresh_hyp("imp_a");
                let imp_proof = ProofStep::ImplIntro {
                    hyp_name: ha,
                    antecedent: a_owned,
                    body: Box::new(b_proof),
                };
                Ok(ProofStep::Contradiction {
                    hyp_a: Box::new(imp_proof),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                })
            });
        }

        Err(invalid_step(
            step_id,
            format!(
                "`{rule}` second literal does not match implication antecedent or negated consequent"
            ),
        ))
    }

    fn rule_not_implies(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        is_first: bool,
    ) -> Result<ProofStep, AletheError> {
        let rule = if is_first {
            "not_implies1"
        } else {
            "not_implies2"
        };
        let prem = expect_one_premise(step_id, rule, premises)?;
        if prem.clause.len() != 1 || clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` expects unit premise `(not (=> A B))` and unit conclusion"),
            ));
        }
        let VclProp::Not(inner) = &prem.clause[0] else {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` premise must be `(not (=> A B))`"),
            ));
        };
        let VclProp::Implies(a, b) = inner.as_ref() else {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` premise must negate an implication `(=> A B)`"),
            ));
        };
        let imp_owned = (**inner).clone();
        let a_owned = (**a).clone();
        let b_owned = (**b).clone();

        if is_first {
            if !props_alpha_eq(&clause[0], &a_owned) {
                return Err(invalid_step(
                    step_id,
                    "`not_implies1` conclusion must be antecedent `A`",
                ));
            }
            self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                let ha = pgen.fresh_hyp("imp_a");
                let imp_proof = ProofStep::ImplIntro {
                    hyp_name: ha.clone(),
                    antecedent: a_owned,
                    body: Box::new(ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume(ha)),
                        hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                        target: b_owned,
                    }),
                };
                let dni_imp = pgen.prove_dni(imp_proof, &imp_owned);
                Ok(apply_clause(
                    ProofStep::Assume(prem.hyp_name.clone()),
                    vec![dni_imp],
                ))
            })
        } else {
            let expected = VclProp::Not(Box::new(b_owned.clone()));
            if !props_alpha_eq(&clause[0], &expected) {
                return Err(invalid_step(
                    step_id,
                    "`not_implies2` conclusion must be `(not B)`",
                ));
            }
            self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                let b_proof = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &b_owned);
                let ha = pgen.fresh_hyp("imp_a");
                let imp_proof = ProofStep::ImplIntro {
                    hyp_name: ha,
                    antecedent: a_owned,
                    body: Box::new(b_proof),
                };
                let dni_imp = pgen.prove_dni(imp_proof, &imp_owned);
                Ok(apply_clause(
                    ProofStep::Assume(prem.hyp_name.clone()),
                    vec![dni_imp],
                ))
            })
        }
    }

    // -------------------------------------------------------------------------
    // Equivalence rules (`equiv_pos1/2`, `equiv_neg1/2`, `equiv1/2`, `not_equiv1/2`)
    // -------------------------------------------------------------------------

    fn rule_equiv_axiom(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, rule, premises)?;
        if clause.len() != 3 {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` must have 3 literals"),
            ));
        }

        let (eq_expr, positive_eq) = match rule {
            "equiv_pos1" | "equiv_pos2" => {
                let inner = unwrap_raw_not(&raw_clause[0]).ok_or_else(|| {
                    invalid_step(
                        step_id,
                        format!("`{rule}` first literal must be `(not (= P Q))`"),
                    )
                })?;
                (inner, false)
            }
            "equiv_neg1" | "equiv_neg2" => (&raw_clause[0], true),
            other => {
                return Err(AletheError::UnsupportedRule {
                    step_id: step_id.to_string(),
                    rule: other.to_string(),
                });
            }
        };

        let (raw_p, raw_q) = unwrap_raw_eq(eq_expr).ok_or_else(|| {
            invalid_step(
                step_id,
                format!("`{rule}` requires a Bool equality `(= P Q)`"),
            )
        })?;
        let (tp, pp) = self.translate_bool_pair(raw_p, step_id)?;
        let (tq, pq) = self.translate_bool_pair(raw_q, step_id)?;
        let eq_prop = VclProp::Eq(tp.clone(), tq.clone());

        let (exp0, exp1, exp2) = match rule {
            "equiv_pos1" => (
                VclProp::Not(Box::new(eq_prop.clone())),
                pp.clone(),
                VclProp::Not(Box::new(pq.clone())),
            ),
            "equiv_pos2" => (
                VclProp::Not(Box::new(eq_prop.clone())),
                VclProp::Not(Box::new(pp.clone())),
                pq.clone(),
            ),
            "equiv_neg1" => (
                eq_prop.clone(),
                VclProp::Not(Box::new(pp.clone())),
                VclProp::Not(Box::new(pq.clone())),
            ),
            "equiv_neg2" => (eq_prop.clone(), pp.clone(), pq.clone()),
            other => {
                return Err(AletheError::UnsupportedRule {
                    step_id: step_id.to_string(),
                    rule: other.to_string(),
                });
            }
        };

        if !props_alpha_eq(&clause[0], &exp0)
            || !props_alpha_eq(&clause[1], &exp1)
            || !props_alpha_eq(&clause[2], &exp2)
        {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` conclusion literals do not match Bool equivalence schema"),
            ));
        }

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            if !positive_eq {
                let h_eq = pgen.fresh_hyp("eqv_eq");
                let eq_step = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &eq_prop);
                if rule == "equiv_pos1" {
                    let h_q = pgen.fresh_hyp("eqv_q");
                    let h_btq = pgen.fresh_hyp("eqv_btq");
                    let h_btp = pgen.fresh_hyp("eqv_btp");
                    let h_p = pgen.fresh_hyp("eqv_p");
                    let q_step = pgen.prove_dne(ProofStep::Assume(hyps[2].clone()), &pq);
                    let bt_q =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_q.clone()), &pq, &tq, step_id)?;
                    let bt_p = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(h_eq.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Assume(h_btq.clone())),
                        result_prop: VclProp::BoolTrue(tp.clone()),
                    };
                    let p_step = pgen.bool_true_to_prop(
                        ProofStep::Assume(h_btp.clone()),
                        &tp,
                        &pp,
                        step_id,
                    )?;
                    let body = ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume(h_p.clone())),
                        hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                        target: bot(),
                    };
                    Ok(wrap_cuts(
                        vec![
                            (h_eq, eq_prop.clone(), eq_step),
                            (h_q, pq.clone(), q_step),
                            (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                            (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                            (h_p, pp.clone(), p_step),
                        ],
                        body,
                    ))
                } else {
                    let h_p = pgen.fresh_hyp("eqv_p");
                    let h_btp = pgen.fresh_hyp("eqv_btp");
                    let h_btq = pgen.fresh_hyp("eqv_btq");
                    let h_q = pgen.fresh_hyp("eqv_q");
                    let p_step = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &pp);
                    let bt_p =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_p.clone()), &pp, &tp, step_id)?;
                    let bt_q = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(h_eq.clone())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(ProofStep::Assume(h_btp.clone())),
                        result_prop: VclProp::BoolTrue(tq.clone()),
                    };
                    let q_step = pgen.bool_true_to_prop(
                        ProofStep::Assume(h_btq.clone()),
                        &tq,
                        &pq,
                        step_id,
                    )?;
                    let body = ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume(h_q.clone())),
                        hyp_b: Box::new(ProofStep::Assume(hyps[2].clone())),
                        target: bot(),
                    };
                    Ok(wrap_cuts(
                        vec![
                            (h_eq, eq_prop.clone(), eq_step),
                            (h_p, pp.clone(), p_step),
                            (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                            (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                            (h_q, pq.clone(), q_step),
                        ],
                        body,
                    ))
                }
            } else if rule == "equiv_neg1" {
                let h_p = pgen.fresh_hyp("eqv_p");
                let h_q = pgen.fresh_hyp("eqv_q");
                let h_btp = pgen.fresh_hyp("eqv_btp");
                let h_btq = pgen.fresh_hyp("eqv_btq");
                let p_step = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &pp);
                let q_step = pgen.prove_dne(ProofStep::Assume(hyps[2].clone()), &pq);
                let bt_p =
                    pgen.prop_to_bool_true(ProofStep::Assume(h_p.clone()), &pp, &tp, step_id)?;
                let bt_q =
                    pgen.prop_to_bool_true(ProofStep::Assume(h_q.clone()), &pq, &tq, step_id)?;
                let eq_tp_true =
                    ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(h_btp.clone())));
                let eq_tq_true =
                    ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(h_btq.clone())));
                let eq_pq = ProofStep::Trans(
                    Box::new(eq_tp_true),
                    Box::new(ProofStep::Sym(Box::new(eq_tq_true))),
                );
                let body = ProofStep::Contradiction {
                    hyp_a: Box::new(eq_pq),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                };
                Ok(wrap_cuts(
                    vec![
                        (h_p, pp.clone(), p_step),
                        (h_q, pq.clone(), q_step),
                        (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                        (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                    ],
                    body,
                ))
            } else {
                let h_pf = pgen.fresh_hyp("eqv_pf");
                let h_qf = pgen.fresh_hyp("eqv_qf");
                let eq_tp_false = pgen.not_prop_to_eq_false(
                    ProofStep::Assume(hyps[1].clone()),
                    &pp,
                    &tp,
                    step_id,
                )?;
                let eq_tq_false = pgen.not_prop_to_eq_false(
                    ProofStep::Assume(hyps[2].clone()),
                    &pq,
                    &tq,
                    step_id,
                )?;
                let eq_pq = ProofStep::Trans(
                    Box::new(ProofStep::Assume(h_pf.clone())),
                    Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(h_qf.clone())))),
                );
                let body = ProofStep::Contradiction {
                    hyp_a: Box::new(eq_pq),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                };
                Ok(wrap_cuts(
                    vec![
                        (
                            h_pf,
                            VclProp::Eq(tp.clone(), VclTerm::bool_lit(false)),
                            eq_tp_false,
                        ),
                        (
                            h_qf,
                            VclProp::Eq(tq.clone(), VclTerm::bool_lit(false)),
                            eq_tq_false,
                        ),
                    ],
                    body,
                ))
            }
        })
    }

    fn rule_equiv_elim(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        _raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let prem = expect_one_premise(step_id, rule, premises)?;
        if prem.clause.len() != 1 || prem.raw_exprs.len() != 1 || clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` expects unit premise and 2-literal conclusion"),
            ));
        }
        let is_neg_prem = matches!(rule, "not_equiv1" | "not_equiv2");
        let eq_raw = if is_neg_prem {
            unwrap_raw_not(&prem.raw_exprs[0]).ok_or_else(|| {
                invalid_step(step_id, format!("`{rule}` premise must be `(not (= P Q))`"))
            })?
        } else {
            &prem.raw_exprs[0]
        };
        let (raw_p, raw_q) = unwrap_raw_eq(eq_raw).ok_or_else(|| {
            invalid_step(step_id, format!("`{rule}` premise must contain `(= P Q)`"))
        })?;
        let (tp, pp) = self.translate_bool_pair(raw_p, step_id)?;
        let (tq, pq) = self.translate_bool_pair(raw_q, step_id)?;
        let eq_prop = VclProp::Eq(tp.clone(), tq.clone());

        let (exp0, exp1) = match rule {
            "equiv1" => (VclProp::Not(Box::new(pp.clone())), pq.clone()),
            "equiv2" => (pp.clone(), VclProp::Not(Box::new(pq.clone()))),
            "not_equiv1" => (pp.clone(), pq.clone()),
            "not_equiv2" => (
                VclProp::Not(Box::new(pp.clone())),
                VclProp::Not(Box::new(pq.clone())),
            ),
            other => {
                return Err(AletheError::UnsupportedRule {
                    step_id: step_id.to_string(),
                    rule: other.to_string(),
                });
            }
        };
        if !props_alpha_eq(&clause[0], &exp0) || !props_alpha_eq(&clause[1], &exp1) {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` conclusion does not match Bool equivalence elimination schema"),
            ));
        }

        let prem_hyp = prem.hyp_name.clone();
        self.pgen
            .wrap_clause_intros(clause, |pgen, hyps| match rule {
                "equiv1" => {
                    let h_eq = pgen.fresh_hyp("eqe_eq");
                    let h_p = pgen.fresh_hyp("eqe_p");
                    let h_btp = pgen.fresh_hyp("eqe_btp");
                    let h_btq = pgen.fresh_hyp("eqe_btq");
                    let h_q = pgen.fresh_hyp("eqe_q");
                    let eq_step = pgen.extract_unit(ProofStep::Assume(prem_hyp), &eq_prop);
                    let p_step = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &pp);
                    let bt_p =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_p.clone()), &pp, &tp, step_id)?;
                    let bt_q = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(h_eq.clone())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(ProofStep::Assume(h_btp.clone())),
                        result_prop: VclProp::BoolTrue(tq.clone()),
                    };
                    let q_step = pgen.bool_true_to_prop(
                        ProofStep::Assume(h_btq.clone()),
                        &tq,
                        &pq,
                        step_id,
                    )?;
                    Ok(wrap_cuts(
                        vec![
                            (h_eq, eq_prop.clone(), eq_step),
                            (h_p, pp.clone(), p_step),
                            (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                            (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                            (h_q.clone(), pq.clone(), q_step),
                        ],
                        ProofStep::Contradiction {
                            hyp_a: Box::new(ProofStep::Assume(h_q)),
                            hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                            target: bot(),
                        },
                    ))
                }
                "equiv2" => {
                    let h_eq = pgen.fresh_hyp("eqe_eq");
                    let h_q = pgen.fresh_hyp("eqe_q");
                    let h_btq = pgen.fresh_hyp("eqe_btq");
                    let h_btp = pgen.fresh_hyp("eqe_btp");
                    let h_p = pgen.fresh_hyp("eqe_p");
                    let eq_step = pgen.extract_unit(ProofStep::Assume(prem_hyp), &eq_prop);
                    let q_step = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &pq);
                    let bt_q =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_q.clone()), &pq, &tq, step_id)?;
                    let bt_p = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(h_eq.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Assume(h_btq.clone())),
                        result_prop: VclProp::BoolTrue(tp.clone()),
                    };
                    let p_step = pgen.bool_true_to_prop(
                        ProofStep::Assume(h_btp.clone()),
                        &tp,
                        &pp,
                        step_id,
                    )?;
                    Ok(wrap_cuts(
                        vec![
                            (h_eq, eq_prop.clone(), eq_step),
                            (h_q, pq.clone(), q_step),
                            (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                            (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                            (h_p.clone(), pp.clone(), p_step),
                        ],
                        ProofStep::Contradiction {
                            hyp_a: Box::new(ProofStep::Assume(h_p)),
                            hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                            target: bot(),
                        },
                    ))
                }
                "not_equiv1" => {
                    let h_pf = pgen.fresh_hyp("eqe_pf");
                    let h_qf = pgen.fresh_hyp("eqe_qf");
                    let eq_tp_false = pgen.not_prop_to_eq_false(
                        ProofStep::Assume(hyps[0].clone()),
                        &pp,
                        &tp,
                        step_id,
                    )?;
                    let eq_tq_false = pgen.not_prop_to_eq_false(
                        ProofStep::Assume(hyps[1].clone()),
                        &pq,
                        &tq,
                        step_id,
                    )?;
                    let eq_pq = ProofStep::Trans(
                        Box::new(ProofStep::Assume(h_pf.clone())),
                        Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(h_qf.clone())))),
                    );
                    let dni_eq = pgen.prove_dni(eq_pq, &eq_prop);
                    Ok(wrap_cuts(
                        vec![
                            (
                                h_pf,
                                VclProp::Eq(tp.clone(), VclTerm::bool_lit(false)),
                                eq_tp_false,
                            ),
                            (
                                h_qf,
                                VclProp::Eq(tq.clone(), VclTerm::bool_lit(false)),
                                eq_tq_false,
                            ),
                        ],
                        apply_clause(ProofStep::Assume(prem_hyp), vec![dni_eq]),
                    ))
                }
                "not_equiv2" => {
                    let h_p = pgen.fresh_hyp("eqe_p");
                    let h_q = pgen.fresh_hyp("eqe_q");
                    let h_btp = pgen.fresh_hyp("eqe_btp");
                    let h_btq = pgen.fresh_hyp("eqe_btq");
                    let p_step = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &pp);
                    let q_step = pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), &pq);
                    let bt_p =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_p.clone()), &pp, &tp, step_id)?;
                    let bt_q =
                        pgen.prop_to_bool_true(ProofStep::Assume(h_q.clone()), &pq, &tq, step_id)?;
                    let eq_tp_true =
                        ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(h_btp.clone())));
                    let eq_tq_true =
                        ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(h_btq.clone())));
                    let eq_pq = ProofStep::Trans(
                        Box::new(eq_tp_true),
                        Box::new(ProofStep::Sym(Box::new(eq_tq_true))),
                    );
                    let dni_eq = pgen.prove_dni(eq_pq, &eq_prop);
                    Ok(wrap_cuts(
                        vec![
                            (h_p, pp.clone(), p_step),
                            (h_q, pq.clone(), q_step),
                            (h_btp, VclProp::BoolTrue(tp.clone()), bt_p),
                            (h_btq, VclProp::BoolTrue(tq.clone()), bt_q),
                        ],
                        apply_clause(ProofStep::Assume(prem_hyp), vec![dni_eq]),
                    ))
                }
                other => Err(AletheError::UnsupportedRule {
                    step_id: step_id.to_string(),
                    rule: other.to_string(),
                }),
            })
    }

    // -------------------------------------------------------------------------
    // `ite` rules (`ite_intro`, `ite1`, `ite2`, `not_ite1`, `not_ite2`)
    // -------------------------------------------------------------------------

    fn rule_ite_intro(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "ite_intro", premises)?;

        // Form 1: `(cl (not c) (= (ite c a b) a))` or `(cl c (= (ite c a b) b))`
        if clause.len() == 2 {
            return self.reconstruct_term_ite_branch_clause(step_id, clause, raw_clause, None);
        }

        // Form 2: `(cl (and (=> c (= (ite c a b) a)) (=> (not c) (= (ite c a b) b))))`
        if clause.len() == 1
            && let VclProp::And(l, r) = &clause[0]
            && let (VclProp::Implies(c1, eq1), VclProp::Implies(nc2, eq2)) =
                (l.as_ref(), r.as_ref())
            && let VclProp::Not(c2) = nc2.as_ref()
            && props_alpha_eq(c1, c2)
            && let (VclProp::Eq(ite1, a), VclProp::Eq(ite2, b)) = (eq1.as_ref(), eq2.as_ref())
            && terms_alpha_eq(ite1, ite2)
            && let VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } = ite1
            && terms_alpha_eq(then_branch, a)
            && terms_alpha_eq(else_branch, b)
        {
            let cond_t = (**cond).clone();
            let c_prop = (**c1).clone();
            let ite_t = ite1.clone();
            let a_t = a.clone();
            let b_t = b.clone();

            let h_c = self.pgen.fresh_hyp("ite_c");
            let bt_c = self.pgen.prop_to_bool_true(
                ProofStep::Assume(h_c.clone()),
                &c_prop,
                &cond_t,
                step_id,
            )?;
            let eq_c_true = ProofStep::BoolTrueElim(Box::new(bt_c));
            let red_true = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(true)),
                    then_branch: Box::new(a_t.clone()),
                    else_branch: Box::new(b_t.clone()),
                    origin: None,
                },
                to: a_t.clone(),
                rule: ReduceRule::IfTrue,
            };
            let eq_then = ProofStep::Rewrite {
                eq_proof: Box::new(eq_c_true),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(red_true),
                result_prop: VclProp::Eq(ite_t.clone(), a_t.clone()),
            };
            let imp_then = ProofStep::ImplIntro {
                hyp_name: h_c,
                antecedent: c_prop.clone(),
                body: Box::new(eq_then),
            };

            let h_nc = self.pgen.fresh_hyp("ite_nc");
            let eq_c_false = self.pgen.not_prop_to_eq_false(
                ProofStep::Assume(h_nc.clone()),
                &c_prop,
                &cond_t,
                step_id,
            )?;
            let red_false = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(false)),
                    then_branch: Box::new(a_t),
                    else_branch: Box::new(b_t.clone()),
                    origin: None,
                },
                to: b_t.clone(),
                rule: ReduceRule::IfFalse,
            };
            let eq_else = ProofStep::Rewrite {
                eq_proof: Box::new(eq_c_false),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(red_false),
                result_prop: VclProp::Eq(ite_t, b_t),
            };
            let imp_else = ProofStep::ImplIntro {
                hyp_name: h_nc,
                antecedent: VclProp::Not(Box::new(c_prop)),
                body: Box::new(eq_else),
            };

            let both = ProofStep::AndIntro(Box::new(imp_then), Box::new(imp_else));
            return Ok(self.pgen.lift_unit(both, &clause[0]));
        }

        // Form 3: `(cl (ite c (= (ite c a b) a) (= (ite c a b) b)))`
        if clause.len() == 1
            && let VclProp::BoolTrue(VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            }) = &clause[0]
            && let (
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: ite1,
                    rhs: a,
                    ..
                },
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: ite2,
                    rhs: b,
                    ..
                },
            ) = (then_branch.as_ref(), else_branch.as_ref())
            && terms_alpha_eq(ite1, ite2)
            && let VclTerm::If {
                cond: inner_c,
                then_branch: inner_a,
                else_branch: inner_b,
                ..
            } = ite1.as_ref()
            && terms_alpha_eq(cond, inner_c)
            && terms_alpha_eq(inner_a, a)
            && terms_alpha_eq(inner_b, b)
        {
            let cond_t = (**cond).clone();
            let a_t = (**a).clone();
            let b_t = (**b).clone();
            let ite_t = (**ite1).clone();
            let goal_prop = clause[0].clone();
            let ht = self.pgen.fresh_hyp("ite_t");
            let hf = self.pgen.fresh_hyp("ite_f");

            let red_true = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(true)),
                    then_branch: Box::new(a_t.clone()),
                    else_branch: Box::new(b_t.clone()),
                    origin: None,
                },
                to: a_t.clone(),
                rule: ReduceRule::IfTrue,
            };
            let eq_then = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(red_true),
                result_prop: VclProp::Eq(ite_t.clone(), a_t.clone()),
            };
            let bt_then =
                ProofStep::BoolTrueIntro(Box::new(ProofStep::BoolEqIntro(Box::new(eq_then))));
            let outer_true = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(true)),
                    then_branch: then_branch.clone(),
                    else_branch: else_branch.clone(),
                    origin: None,
                },
                to: (**then_branch).clone(),
                rule: ReduceRule::IfTrue,
            };
            let goal_then = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(outer_true),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt_then),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: then_branch.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    }),
                }),
                result_prop: goal_prop.clone(),
            };

            let red_false = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(false)),
                    then_branch: Box::new(a_t),
                    else_branch: Box::new(b_t.clone()),
                    origin: None,
                },
                to: b_t.clone(),
                rule: ReduceRule::IfFalse,
            };
            let eq_else = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(red_false),
                result_prop: VclProp::Eq(ite_t, b_t),
            };
            let bt_else =
                ProofStep::BoolTrueIntro(Box::new(ProofStep::BoolEqIntro(Box::new(eq_else))));
            let outer_false = ProofStep::StepReduce {
                from: VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(false)),
                    then_branch: then_branch.clone(),
                    else_branch: else_branch.clone(),
                    origin: None,
                },
                to: (**else_branch).clone(),
                rule: ReduceRule::IfFalse,
            };
            let goal_else = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(outer_false),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt_else),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: then_branch.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    }),
                }),
                result_prop: goal_prop,
            };

            let split = ProofStep::CaseSplit {
                cond: cond_t,
                true_hyp: ht,
                then_proof: Box::new(goal_then),
                false_hyp: hf,
                else_proof: Box::new(goal_else),
            };
            return Ok(self.pgen.lift_unit(split, &clause[0]));
        }

        Err(invalid_step(
            step_id,
            "`ite_intro` conclusion does not match any valid `ite` characterization schema",
        ))
    }

    fn rule_ite_pos(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        // Case 1: Term-valued `ite` branch axiom (0 premises):
        //   `(cl (not c) (= (ite c a b) a))` or `(cl c (= (ite c a b) b))`
        //   or 1 premise `(cl (= y (ite c a b)))` -> `(cl (not c) (= y a))` / `(cl c (= y b))`
        if clause.len() == 2 && matches!(&clause[1], VclProp::Eq(_, _)) {
            let eq_prem = if premises.len() == 1 && premises[0].clause.len() == 1 {
                if let VclProp::Eq(l, r) = &premises[0].clause[0] {
                    Some((premises[0].hyp_name.clone(), l.clone(), r.clone()))
                } else {
                    None
                }
            } else {
                None
            };
            if (premises.is_empty() || eq_prem.is_some())
                && let Ok(step) =
                    self.reconstruct_term_ite_branch_clause(step_id, clause, raw_clause, eq_prem)
            {
                return Ok(step);
            }
        }

        // Case 2: Standard Bool `ite`:
        //   - 1 premise `(cl (ite c a b))`:
        //       `ite1`: `(cl c b)`
        //       `ite2`: `(cl (not c) a)`
        //   - 0 premises (`ite_pos1`/`ite_pos2` or `ite1`/`ite2` axiom form):
        //       `ite_pos1` / `ite1`: `(cl (not (ite c a b)) c b)`
        //       `ite_pos2` / `ite2`: `(cl (not (ite c a b)) (not c) a)`
        let is_branch_else = matches!(rule, "ite1" | "ite_pos1");
        let (raw_ite, prem_opt, c_idx, val_idx) = if premises.is_empty() {
            if clause.len() != 3 {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` without premises expects 3 literals"),
                ));
            }
            let inner = unwrap_raw_not(&raw_clause[0]).ok_or_else(|| {
                invalid_step(
                    step_id,
                    format!("`{rule}` first literal must be `(not (ite c a b))`"),
                )
            })?;
            (inner, None, 1usize, 2usize)
        } else {
            let prem = expect_one_premise(step_id, rule, premises)?;
            if prem.clause.len() != 1 || prem.raw_exprs.len() != 1 || clause.len() != 2 {
                return Err(invalid_step(
                    step_id,
                    format!(
                        "`{rule}` with premise expects unit premise `(ite c a b)` and 2-literal conclusion"
                    ),
                ));
            }
            (&prem.raw_exprs[0], Some(prem), 0usize, 1usize)
        };

        let (raw_c, raw_a, raw_b) = unwrap_raw_ite(raw_ite).ok_or_else(|| {
            invalid_step(
                step_id,
                format!("`{rule}` requires an `(ite c a b)` formula"),
            )
        })?;
        let (tc, pc) = self.translate_bool_pair(raw_c, step_id)?;
        let (ta, pa) = self.translate_bool_pair(raw_a, step_id)?;
        let (tb, pb) = self.translate_bool_pair(raw_b, step_id)?;
        let ite_term = VclTerm::If {
            cond: Box::new(tc.clone()),
            then_branch: Box::new(ta.clone()),
            else_branch: Box::new(tb.clone()),
            origin: None,
        };
        let ite_prop = VclProp::BoolTrue(ite_term.clone());

        if is_branch_else {
            if !props_alpha_eq(&clause[c_idx], &pc) || !props_alpha_eq(&clause[val_idx], &pb) {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` conclusion does not match `(c, b)`"),
                ));
            }
        } else {
            let not_c = VclProp::Not(Box::new(pc.clone()));
            if !props_alpha_eq(&clause[c_idx], &not_c) || !props_alpha_eq(&clause[val_idx], &pa) {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` conclusion does not match `((not c), a)`"),
                ));
            }
        }

        let prem_hyp = prem_opt.map(|p| p.hyp_name.clone());
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let ite_step = match &prem_hyp {
                Some(ph) => pgen.extract_unit(ProofStep::Assume(ph.clone()), &ite_prop),
                None => pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &ite_prop),
            };
            let ht = pgen.fresh_hyp("ite_t");
            let hf = pgen.fresh_hyp("ite_f");
            if is_branch_else {
                // hyps[c_idx]: Not(pc), hyps[val_idx]: Not(pb)
                let then_c = pgen.bool_true_to_prop(
                    ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                    &tc,
                    &pc,
                    step_id,
                )?;
                let then_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(then_c),
                    hyp_b: Box::new(ProofStep::Assume(hyps[c_idx].clone())),
                    target: bot(),
                };
                let ite_false = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ite_step),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    }),
                };
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    },
                    to: tb.clone(),
                    rule: ReduceRule::IfFalse,
                };
                let bt_b = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ite_false),
                    result_prop: VclProp::BoolTrue(tb.clone()),
                };
                let b_step = pgen.bool_true_to_prop(bt_b, &tb, &pb, step_id)?;
                let else_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(b_step),
                    hyp_b: Box::new(ProofStep::Assume(hyps[val_idx].clone())),
                    target: bot(),
                };
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_branch),
                    false_hyp: hf,
                    else_proof: Box::new(else_branch),
                })
            } else {
                // hyps[c_idx]: Not(Not(pc)), hyps[val_idx]: Not(pa)
                let ite_true = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ite_step),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    }),
                };
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    },
                    to: ta.clone(),
                    rule: ReduceRule::IfTrue,
                };
                let bt_a = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ite_true),
                    result_prop: VclProp::BoolTrue(ta.clone()),
                };
                let a_step = pgen.bool_true_to_prop(bt_a, &ta, &pa, step_id)?;
                let then_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(a_step),
                    hyp_b: Box::new(ProofStep::Assume(hyps[val_idx].clone())),
                    target: bot(),
                };
                let c_step = pgen.prove_dne(ProofStep::Assume(hyps[c_idx].clone()), &pc);
                let bt_c = pgen.prop_to_bool_true(c_step, &pc, &tc, step_id)?;
                let else_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(bt_c),
                    hyp_b: Box::new(ProofStep::Assume(hf.clone())),
                    target: bot(),
                };
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_branch),
                    false_hyp: hf,
                    else_proof: Box::new(else_branch),
                })
            }
        })
    }

    fn rule_ite_neg(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        let is_branch_else = matches!(rule, "not_ite1" | "ite_neg1");
        let (raw_ite, prem_opt, c_idx, val_idx) = if premises.is_empty() {
            if clause.len() != 3 {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` without premises expects 3 literals"),
                ));
            }
            (&raw_clause[0], None, 1usize, 2usize)
        } else {
            let prem = expect_one_premise(step_id, rule, premises)?;
            if prem.clause.len() != 1 || prem.raw_exprs.len() != 1 || clause.len() != 2 {
                return Err(invalid_step(
                    step_id,
                    format!(
                        "`{rule}` with premise expects unit premise `(not (ite c a b))` and 2-literal conclusion"
                    ),
                ));
            }
            let inner = unwrap_raw_not(&prem.raw_exprs[0]).ok_or_else(|| {
                invalid_step(
                    step_id,
                    format!("`{rule}` premise must be `(not (ite c a b))`"),
                )
            })?;
            (inner, Some(prem), 0usize, 1usize)
        };

        let (raw_c, raw_a, raw_b) = unwrap_raw_ite(raw_ite).ok_or_else(|| {
            invalid_step(
                step_id,
                format!("`{rule}` requires an `(ite c a b)` formula"),
            )
        })?;
        let (tc, pc) = self.translate_bool_pair(raw_c, step_id)?;
        let (ta, pa) = self.translate_bool_pair(raw_a, step_id)?;
        let (tb, pb) = self.translate_bool_pair(raw_b, step_id)?;
        let ite_term = VclTerm::If {
            cond: Box::new(tc.clone()),
            then_branch: Box::new(ta.clone()),
            else_branch: Box::new(tb.clone()),
            origin: None,
        };
        let ite_prop = VclProp::BoolTrue(ite_term.clone());

        if is_branch_else {
            let not_b = VclProp::Not(Box::new(pb.clone()));
            if !props_alpha_eq(&clause[c_idx], &pc) || !props_alpha_eq(&clause[val_idx], &not_b) {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` conclusion does not match `(c, (not b))`"),
                ));
            }
        } else {
            let not_c = VclProp::Not(Box::new(pc.clone()));
            let not_a = VclProp::Not(Box::new(pa.clone()));
            if !props_alpha_eq(&clause[c_idx], &not_c) || !props_alpha_eq(&clause[val_idx], &not_a)
            {
                return Err(invalid_step(
                    step_id,
                    format!("`{rule}` conclusion does not match `((not c), (not a))`"),
                ));
            }
        }

        let prem_hyp = prem_opt.map(|p| p.hyp_name.clone());
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let ht = pgen.fresh_hyp("ite_t");
            let hf = pgen.fresh_hyp("ite_f");
            let contradict_ite = |pgen: &mut ProofGen, ite_pos: ProofStep| -> ProofStep {
                match &prem_hyp {
                    Some(ph) => {
                        let dni = pgen.prove_dni(ite_pos, &ite_prop);
                        apply_clause(ProofStep::Assume(ph.clone()), vec![dni])
                    }
                    None => ProofStep::Contradiction {
                        hyp_a: Box::new(ite_pos),
                        hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                        target: bot(),
                    },
                }
            };

            if is_branch_else {
                let then_c = pgen.bool_true_to_prop(
                    ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                    &tc,
                    &pc,
                    step_id,
                )?;
                let then_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(then_c),
                    hyp_b: Box::new(ProofStep::Assume(hyps[c_idx].clone())),
                    target: bot(),
                };
                let b_step = pgen.prove_dne(ProofStep::Assume(hyps[val_idx].clone()), &pb);
                let bt_b = pgen.prop_to_bool_true(b_step, &pb, &tb, step_id)?;
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    },
                    to: tb.clone(),
                    rule: ReduceRule::IfFalse,
                };
                let ite_false = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt_b),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    }),
                };
                let ite_pos = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(ite_false),
                    result_prop: ite_prop.clone(),
                };
                let else_branch = contradict_ite(pgen, ite_pos);
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_branch),
                    false_hyp: hf,
                    else_proof: Box::new(else_branch),
                })
            } else {
                let a_step = pgen.prove_dne(ProofStep::Assume(hyps[val_idx].clone()), &pa);
                let bt_a = pgen.prop_to_bool_true(a_step, &pa, &ta, step_id)?;
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    },
                    to: ta.clone(),
                    rule: ReduceRule::IfTrue,
                };
                let ite_true = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt_a),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(ta.clone()),
                        else_branch: Box::new(tb.clone()),
                        origin: None,
                    }),
                };
                let ite_pos = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(ite_true),
                    result_prop: ite_prop.clone(),
                };
                let then_branch = contradict_ite(pgen, ite_pos);
                let c_step = pgen.prove_dne(ProofStep::Assume(hyps[c_idx].clone()), &pc);
                let bt_c = pgen.prop_to_bool_true(c_step, &pc, &tc, step_id)?;
                let else_branch = ProofStep::Contradiction {
                    hyp_a: Box::new(bt_c),
                    hyp_b: Box::new(ProofStep::Assume(hf.clone())),
                    target: bot(),
                };
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_branch),
                    false_hyp: hf,
                    else_proof: Box::new(else_branch),
                })
            }
        })
    }

    fn reconstruct_term_ite_branch_clause(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        eq_prem: Option<(String, VclTerm, VclTerm)>,
    ) -> Result<ProofStep, AletheError> {
        let VclProp::Eq(eq_lhs, eq_rhs) = &clause[1] else {
            return Err(invalid_step(
                step_id,
                "term `ite` clause second literal must be an equality",
            ));
        };

        // Determine whether clause[0] is `(not c)` (then-branch) or `c` (else-branch).
        let (is_then_branch, raw_c) = if let Some(inner) = unwrap_raw_not(&raw_clause[0]) {
            (true, inner)
        } else {
            (false, &raw_clause[0])
        };
        let (tc, pc) = self.translate_bool_pair(raw_c, step_id)?;

        type FinalEqBuilder = Box<dyn Fn(&mut ProofGen, ProofStep) -> ProofStep>;
        // Locate the `If` term either directly on eq_lhs/eq_rhs, or through `eq_prem`.
        let (ite_term, a_term, b_term, build_final_eq): (
            VclTerm,
            VclTerm,
            VclTerm,
            FinalEqBuilder,
        ) = if let Some((prem_hyp, pl, pr)) = eq_prem {
            // Premise is `pl == pr`; one side is `If(tc, a, b)` and the other is `y`.
            let (y_term, ite_t, prem_is_y_eq_ite) = if let VclTerm::If { cond, .. } = &pr
                && terms_alpha_eq(cond, &tc)
            {
                (pl.clone(), pr.clone(), true)
            } else if let VclTerm::If { cond, .. } = &pl
                && terms_alpha_eq(cond, &tc)
            {
                (pr.clone(), pl.clone(), false)
            } else {
                return Err(invalid_step(
                    step_id,
                    "premise equality does not contain matching `(ite c a b)` term",
                ));
            };
            let (then_branch, else_branch) = match &ite_t {
                VclTerm::If {
                    then_branch,
                    else_branch,
                    ..
                } => ((**then_branch).clone(), (**else_branch).clone()),
                _ => {
                    return Err(invalid_step(
                        step_id,
                        "matched `ite` term is not an `If` value",
                    ));
                }
            };
            let expected_val = if is_then_branch {
                then_branch.clone()
            } else {
                else_branch.clone()
            };
            let reversed =
                if terms_alpha_eq(eq_lhs, &y_term) && terms_alpha_eq(eq_rhs, &expected_val) {
                    false
                } else if terms_alpha_eq(eq_rhs, &y_term) && terms_alpha_eq(eq_lhs, &expected_val) {
                    true
                } else {
                    return Err(invalid_step(
                        step_id,
                        "conclusion equality does not match `ite` branch value",
                    ));
                };
            let prem_eq_prop = VclProp::Eq(pl, pr);
            (
                ite_t.clone(),
                then_branch.clone(),
                else_branch.clone(),
                Box::new(move |pgen, eq_ite_to_val| {
                    let prem_eq =
                        pgen.extract_unit(ProofStep::Assume(prem_hyp.clone()), &prem_eq_prop);
                    let y_eq_ite = if prem_is_y_eq_ite {
                        prem_eq
                    } else {
                        ProofStep::Sym(Box::new(prem_eq))
                    };
                    let y_eq_val = ProofStep::Trans(Box::new(y_eq_ite), Box::new(eq_ite_to_val));
                    if reversed {
                        ProofStep::Sym(Box::new(y_eq_val))
                    } else {
                        y_eq_val
                    }
                }),
            )
        } else {
            let (ite_t, target_val, reversed) = if let VclTerm::If { cond, .. } = eq_lhs
                && terms_alpha_eq(cond, &tc)
            {
                (eq_lhs.clone(), eq_rhs.clone(), false)
            } else if let VclTerm::If { cond, .. } = eq_rhs
                && terms_alpha_eq(cond, &tc)
            {
                (eq_rhs.clone(), eq_lhs.clone(), true)
            } else {
                return Err(invalid_step(
                    step_id,
                    "term `ite` clause equality does not contain `(ite c a b)` matching condition",
                ));
            };
            let (then_branch, else_branch) = match &ite_t {
                VclTerm::If {
                    then_branch,
                    else_branch,
                    ..
                } => ((**then_branch).clone(), (**else_branch).clone()),
                _ => {
                    return Err(invalid_step(
                        step_id,
                        "matched `ite` term is not an `If` value",
                    ));
                }
            };
            let expected_val = if is_then_branch {
                then_branch.clone()
            } else {
                else_branch.clone()
            };
            if !terms_alpha_eq(&target_val, &expected_val) {
                return Err(invalid_step(
                    step_id,
                    "term `ite` equality RHS does not match selected `ite` branch",
                ));
            }
            (
                ite_t.clone(),
                then_branch.clone(),
                else_branch.clone(),
                Box::new(move |_, eq_ite_to_val| {
                    if reversed {
                        ProofStep::Sym(Box::new(eq_ite_to_val))
                    } else {
                        eq_ite_to_val
                    }
                }),
            )
        };

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let ht = pgen.fresh_hyp("ite_t");
            let hf = pgen.fresh_hyp("ite_f");
            if is_then_branch {
                // hyps[0]: Not(Not(pc)), hyps[1]: Not(eq)
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(a_term.clone()),
                        else_branch: Box::new(b_term.clone()),
                        origin: None,
                    },
                    to: a_term.clone(),
                    rule: ReduceRule::IfTrue,
                };
                let eq_ite_a = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(red),
                    result_prop: VclProp::Eq(ite_term.clone(), a_term.clone()),
                };
                let final_eq = build_final_eq(pgen, eq_ite_a);
                let then_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(final_eq),
                    hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                    target: bot(),
                };
                let c_step = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &pc);
                let bt_c = pgen.prop_to_bool_true(c_step, &pc, &tc, step_id)?;
                let else_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(bt_c),
                    hyp_b: Box::new(ProofStep::Assume(hf.clone())),
                    target: bot(),
                };
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_proof),
                    false_hyp: hf,
                    else_proof: Box::new(else_proof),
                })
            } else {
                // hyps[0]: Not(pc), hyps[1]: Not(eq)
                let c_step = pgen.bool_true_to_prop(
                    ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                    &tc,
                    &pc,
                    step_id,
                )?;
                let then_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(c_step),
                    hyp_b: Box::new(ProofStep::Assume(hyps[0].clone())),
                    target: bot(),
                };
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(a_term.clone()),
                        else_branch: Box::new(b_term.clone()),
                        origin: None,
                    },
                    to: b_term.clone(),
                    rule: ReduceRule::IfFalse,
                };
                let eq_ite_b = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(red),
                    result_prop: VclProp::Eq(ite_term.clone(), b_term.clone()),
                };
                let final_eq = build_final_eq(pgen, eq_ite_b);
                let else_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(final_eq),
                    hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                    target: bot(),
                };
                Ok(ProofStep::CaseSplit {
                    cond: tc.clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_proof),
                    false_hyp: hf,
                    else_proof: Box::new(else_proof),
                })
            }
        })
    }

    // -------------------------------------------------------------------------
    // Chain resolution (`resolution` / `th_resolution`)
    // -------------------------------------------------------------------------

    fn rule_resolution(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        if premises.is_empty() {
            return Err(AletheError::ResolutionMismatch {
                step_id: step_id.to_string(),
                message: "resolution requires at least one premise".to_string(),
            });
        }
        if premises.len() == 1 {
            if !args.is_empty() {
                return Err(AletheError::ResolutionMismatch {
                    step_id: step_id.to_string(),
                    message: "single-premise resolution cannot take pivot arguments".to_string(),
                });
            }
            return self
                .rule_contraction(step_id, clause, premises)
                .map_err(|_| AletheError::ResolutionMismatch {
                    step_id: step_id.to_string(),
                    message: "single-premise resolution conclusion does not match premise"
                        .to_string(),
                });
        }

        let r = premises.len();
        let explicit_pivots = self.parse_resolution_pivots(step_id, r, args)?;

        // Plan the binary resolution chain: `(pivot_prop, acc_has_pos, next_acc_lits)` for each step.
        let mut chain: Vec<ResLink> = Vec::with_capacity(r - 1);
        let mut acc_lits: Vec<VclProp> = dedup_props(&premises[0].clause);

        for i in 1..r {
            let rhs_lits = &premises[i].clause;
            let (pivot, acc_is_pos) = match &explicit_pivots {
                Some(pivs) => {
                    let (ref piv, pol_opt) = pivs[i - 1];
                    match pol_opt {
                        Some(true) => {
                            let not_piv = VclProp::Not(Box::new(piv.clone()));
                            if !contains_prop(&acc_lits, piv) || !contains_prop(rhs_lits, &not_piv) {
                                return Err(AletheError::ResolutionMismatch {
                                    step_id: step_id.to_string(),
                                    message: format!(
                                        "explicit positive pivot at step {i} not found complementarily in premises"
                                    ),
                                });
                            }
                            (piv.clone(), true)
                        }
                        Some(false) => {
                            let not_piv = VclProp::Not(Box::new(piv.clone()));
                            if !contains_prop(&acc_lits, &not_piv) || !contains_prop(rhs_lits, piv) {
                                return Err(AletheError::ResolutionMismatch {
                                    step_id: step_id.to_string(),
                                    message: format!(
                                        "explicit negative pivot at step {i} not found complementarily in premises"
                                    ),
                                });
                            }
                            (piv.clone(), false)
                        }
                        None => {
                            let not_piv = VclProp::Not(Box::new(piv.clone()));
                            if contains_prop(&acc_lits, piv) && contains_prop(rhs_lits, &not_piv) {
                                (piv.clone(), true)
                            } else if contains_prop(&acc_lits, &not_piv)
                                && contains_prop(rhs_lits, piv)
                            {
                                (piv.clone(), false)
                            } else {
                                return Err(AletheError::ResolutionMismatch {
                                    step_id: step_id.to_string(),
                                    message: format!(
                                        "explicit pivot at step {i} does not occur complementarily in premises"
                                    ),
                                });
                            }
                        }
                    }
                }
                None => find_complementary_pivot(&acc_lits, rhs_lits, clause).ok_or_else(|| {
                    AletheError::ResolutionMismatch {
                        step_id: step_id.to_string(),
                        message: format!(
                            "no complementary pivot literal found when resolving premise #{i} ('{}')",
                            premises[i].alethe_id
                        ),
                    }
                })?,
            };

            let (lit_acc, lit_rhs) = if acc_is_pos {
                (pivot.clone(), VclProp::Not(Box::new(pivot.clone())))
            } else {
                (VclProp::Not(Box::new(pivot.clone())), pivot.clone())
            };

            let mut next_lits = Vec::new();
            for l in &acc_lits {
                if !props_alpha_eq(l, &lit_acc) && !contains_prop(&next_lits, l) {
                    next_lits.push(l.clone());
                }
            }
            for l in rhs_lits {
                if !props_alpha_eq(l, &lit_rhs) && !contains_prop(&next_lits, l) {
                    next_lits.push(l.clone());
                }
            }

            chain.push(ResLink {
                prev_lits: acc_lits,
                rhs_hyp: premises[i].hyp_name.clone(),
                rhs_lits: rhs_lits.clone(),
                pivot,
                acc_is_pos,
                out_lits: next_lits.clone(),
            });
            acc_lits = next_lits;
        }

        // Strict set equivalence between final resolvent `acc_lits` and declared `clause`:
        // no missing literals (dropped premise!) and no unproved extra literals (altered conclusion!).
        for lit in &acc_lits {
            if !contains_prop(clause, lit) {
                return Err(AletheError::ResolutionMismatch {
                    step_id: step_id.to_string(),
                    message: "computed resolvent contains a literal missing from step conclusion (dropped premise or wrong conclusion)".to_string(),
                });
            }
        }
        for lit in clause {
            if !contains_prop(&acc_lits, lit) {
                return Err(AletheError::ResolutionMismatch {
                    step_id: step_id.to_string(),
                    message:
                        "step conclusion contains an unproved literal not present in resolvent"
                            .to_string(),
                });
            }
        }

        // Emit O(sum |C_i|) polynomial-size kernel Cut chain proving `enc(clause)`.
        // First normalize premise 0 if it had duplicate literals; otherwise use `premises[0].hyp_name` directly.
        let mut res_cuts: Vec<CutBinding> = Vec::with_capacity(chain.len() + 1);
        let mut cur_hyp = premises[0].hyp_name.clone();
        if premises[0].clause.len() != chain[0].prev_lits.len() {
            let dedup_lits = &chain[0].prev_lits;
            let orig_lits = &premises[0].clause;
            let orig_hyp = premises[0].hyp_name.clone();
            let dedup_step = self.pgen.wrap_clause_intros(dedup_lits, |_, hyps| {
                let args = orig_lits
                    .iter()
                    .map(|l| assume_clause_lit(hyps, dedup_lits, l))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(apply_clause(ProofStep::Assume(orig_hyp.clone()), args))
            })?;
            let h = self.pgen.fresh_hyp("res_init");
            res_cuts.push((h.clone(), enc_clause(dedup_lits), dedup_step));
            cur_hyp = h;
        }

        for link in &chain {
            let step = build_binary_resolution_step(
                self.pgen,
                &cur_hyp,
                &link.prev_lits,
                &link.rhs_hyp,
                &link.rhs_lits,
                &link.pivot,
                link.acc_is_pos,
                &link.out_lits,
            )?;
            let next_hyp = self.pgen.fresh_hyp("res");
            res_cuts.push((next_hyp.clone(), enc_clause(&link.out_lits), step));
            cur_hyp = next_hyp;
        }

        // Finally permute/expand `cur_hyp: enc(acc_lits)` to exact declared `enc(clause)`.
        let final_proof = self.pgen.wrap_clause_intros(clause, |_, hyps| {
            let args = acc_lits
                .iter()
                .map(|l| assume_clause_lit(hyps, clause, l))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(apply_clause(ProofStep::Assume(cur_hyp.clone()), args))
        })?;

        let mut wrapped = final_proof;
        for (hname, prop, proof) in res_cuts.into_iter().rev() {
            wrapped = ProofStep::Cut {
                name: hname,
                prop,
                proof: Box::new(proof),
                cont: Box::new(wrapped),
            };
        }
        Ok(wrapped)
    }

    #[allow(clippy::type_complexity)]
    fn parse_resolution_pivots(
        &mut self,
        step_id: &str,
        num_premises: usize,
        args: &[SExpr],
    ) -> Result<Option<Vec<(VclProp, Option<bool>)>>, AletheError> {
        if args.is_empty() {
            return Ok(None);
        }
        let steps_needed = num_premises - 1;
        if args.len() == 2 * steps_needed {
            let mut out = Vec::with_capacity(steps_needed);
            for i in 0..steps_needed {
                let piv = self.term_env.translate_prop(&args[2 * i], Some(step_id))?;
                let pol = match args[2 * i + 1].as_symbol() {
                    Some("true") => true,
                    Some("false") => false,
                    _ => {
                        return Err(AletheError::ResolutionMismatch {
                            step_id: step_id.to_string(),
                            message: "resolution `:args` polarity must be `true` or `false`"
                                .to_string(),
                        });
                    }
                };
                out.push((piv, Some(pol)));
            }
            return Ok(Some(out));
        }
        if args.len() == steps_needed {
            let mut out = Vec::with_capacity(steps_needed);
            for a in args {
                out.push((self.term_env.translate_prop(a, Some(step_id))?, None));
            }
            return Ok(Some(out));
        }
        Err(AletheError::ResolutionMismatch {
            step_id: step_id.to_string(),
            message: format!(
                "resolution `:args` count {} does not match {} premises (expected 0, {}, or {})",
                args.len(),
                num_premises,
                steps_needed,
                2 * steps_needed
            ),
        })
    }

    // -------------------------------------------------------------------------
    // Group C: QF_UF & definition unfolding
    // -------------------------------------------------------------------------

    fn rule_refl(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "refl", premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`refl` expects unit clause `(= t t)`",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(step_id, "`refl` expects equality `(= t t)`"));
        };
        if !terms_alpha_eq(lhs, rhs) {
            return Err(invalid_step(
                step_id,
                "`refl` operands are not alpha-equivalent",
            ));
        }
        Ok(self
            .pgen
            .lift_unit(ProofStep::Refl(lhs.clone()), &clause[0]))
    }

    fn rule_symm(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        if premises.is_empty() {
            // Axiom form: `(cl (not (= a b)) (= b a))`
            if clause.len() != 2 {
                return Err(invalid_step(
                    step_id,
                    "`symm` without premises expects `(cl (not (= a b)) (= b a))`",
                ));
            }
            let (VclProp::Not(inner), VclProp::Eq(b2, a2)) = (&clause[0], &clause[1]) else {
                return Err(invalid_step(
                    step_id,
                    "`symm` axiom must have form `(cl (not (= a b)) (= b a))`",
                ));
            };
            let VclProp::Eq(a1, b1) = inner.as_ref() else {
                return Err(invalid_step(
                    step_id,
                    "`symm` first literal must negate an equality",
                ));
            };
            if !terms_alpha_eq(a1, a2) || !terms_alpha_eq(b1, b2) {
                return Err(invalid_step(step_id, "`symm` terms do not match"));
            }
            let eq_ab = (**inner).clone();
            return self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
                let ab = pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), &eq_ab);
                Ok(ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::Sym(Box::new(ab))),
                    hyp_b: Box::new(ProofStep::Assume(hyps[1].clone())),
                    target: bot(),
                })
            });
        }

        let prem = expect_one_premise(step_id, "symm", premises)?;
        if prem.clause.len() != 1 || clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`symm` expects unit equality premise and conclusion",
            ));
        }
        let (VclProp::Eq(a1, b1), VclProp::Eq(b2, a2)) = (&prem.clause[0], &clause[0]) else {
            return Err(invalid_step(step_id, "`symm` expects equalities"));
        };
        if !terms_alpha_eq(a1, a2) || !terms_alpha_eq(b1, b2) {
            return Err(invalid_step(step_id, "`symm` operand mismatch"));
        }
        let ab = self
            .pgen
            .extract_unit(ProofStep::Assume(prem.hyp_name.clone()), &prem.clause[0]);
        Ok(self
            .pgen
            .lift_unit(ProofStep::Sym(Box::new(ab)), &clause[0]))
    }

    fn rule_trans(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        if premises.len() < 2 || clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`trans` expects >= 2 unit equality premises and a unit equality conclusion",
            ));
        }
        let VclProp::Eq(goal_l, goal_r) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`trans` conclusion must be an equality",
            ));
        };
        let mut eqs = Vec::with_capacity(premises.len());
        for p in premises {
            if p.clause.len() != 1 {
                return Err(invalid_step(
                    step_id,
                    "`trans` premises must be unit clauses",
                ));
            }
            let VclProp::Eq(l, r) = &p.clause[0] else {
                return Err(invalid_step(step_id, "`trans` premises must be equalities"));
            };
            let step = self
                .pgen
                .extract_unit(ProofStep::Assume(p.hyp_name.clone()), &p.clause[0]);
            eqs.push((l.clone(), r.clone(), step));
        }

        let chained = chain_equalities(step_id, eqs, goal_l, goal_r)?;
        Ok(self.pgen.lift_unit(chained, &clause[0]))
    }

    fn rule_eq_transitive(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "eq_transitive", premises)?;
        if clause.len() < 3 {
            return Err(invalid_step(
                step_id,
                "`eq_transitive` requires at least 2 negated equalities and 1 positive equality",
            ));
        }
        let Some(last_lit) = clause.last() else {
            return Err(invalid_step(
                step_id,
                "`eq_transitive` requires at least 2 negated equalities and 1 positive equality",
            ));
        };
        let VclProp::Eq(goal_l, goal_r) = last_lit else {
            return Err(invalid_step(
                step_id,
                "`eq_transitive` final literal must be a positive equality",
            ));
        };
        let mut eq_props = Vec::with_capacity(clause.len() - 1);
        for lit in &clause[..clause.len() - 1] {
            let VclProp::Not(inner) = lit else {
                return Err(invalid_step(
                    step_id,
                    "`eq_transitive` prefix literals must be `(not (= t_i t_{i+1}))`",
                ));
            };
            let VclProp::Eq(l, r) = inner.as_ref() else {
                return Err(invalid_step(
                    step_id,
                    "`eq_transitive` prefix literals must negate equalities",
                ));
            };
            eq_props.push((l.clone(), r.clone(), (**inner).clone()));
        }

        let gl = goal_l.clone();
        let gr = goal_r.clone();
        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut eqs = Vec::with_capacity(eq_props.len());
            for (i, (l, r, eqp)) in eq_props.iter().enumerate() {
                let s = pgen.prove_dne(ProofStep::Assume(hyps[i].clone()), eqp);
                eqs.push((l.clone(), r.clone(), s));
            }
            let chained = chain_equalities(step_id, eqs, &gl, &gr)?;
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(chained),
                hyp_b: Box::new(ProofStep::Assume(hyps[hyps.len() - 1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_cong(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`cong` expects unit equality conclusion",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`cong` conclusion must be an equality",
            ));
        };
        let mut avail = Vec::with_capacity(premises.len());
        for p in premises {
            if p.clause.len() != 1 {
                return Err(invalid_step(
                    step_id,
                    "`cong` premises must be unit clauses",
                ));
            }
            let VclProp::Eq(a, b) = &p.clause[0] else {
                return Err(invalid_step(step_id, "`cong` premises must be equalities"));
            };
            let s = self
                .pgen
                .extract_unit(ProofStep::Assume(p.hyp_name.clone()), &p.clause[0]);
            avail.push((a.clone(), b.clone(), s));
        }

        let cong_proof = build_cong_proof(step_id, lhs, rhs, &avail, self.term_env)?;
        Ok(self.pgen.lift_unit(cong_proof, &clause[0]))
    }

    fn rule_eq_congruent(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "eq_congruent", premises)?;
        if clause.len() < 2 {
            return Err(invalid_step(
                step_id,
                "`eq_congruent` expects at least 1 negated equality and 1 positive equality",
            ));
        }
        let Some(last_lit) = clause.last() else {
            return Err(invalid_step(
                step_id,
                "`eq_congruent` expects at least 1 negated equality and 1 positive equality",
            ));
        };
        let VclProp::Eq(lhs, rhs) = last_lit else {
            return Err(invalid_step(
                step_id,
                "`eq_congruent` final literal must be a positive equality",
            ));
        };
        let mut eq_props = Vec::with_capacity(clause.len() - 1);
        for lit in &clause[..clause.len() - 1] {
            let VclProp::Not(inner) = lit else {
                return Err(invalid_step(
                    step_id,
                    "`eq_congruent` prefix literals must be negated equalities",
                ));
            };
            let VclProp::Eq(a, b) = inner.as_ref() else {
                return Err(invalid_step(
                    step_id,
                    "`eq_congruent` prefix literals must negate equalities",
                ));
            };
            eq_props.push((a.clone(), b.clone(), (**inner).clone()));
        }

        // Pre-allocate hole VarIds outside closure so `term_env` isn't borrowed simultaneously with `gen`.
        let lhs_owned = lhs.clone();
        let rhs_owned = rhs.clone();
        let mut hole_vars = Vec::new();
        let mut avail_placeholders: Vec<(VclTerm, VclTerm, usize)> = Vec::new();
        for (i, (a, b, _)) in eq_props.iter().enumerate() {
            avail_placeholders.push((a.clone(), b.clone(), i));
        }
        let (template, used_holes) = build_cong_template_indices(
            step_id,
            &lhs_owned,
            &rhs_owned,
            &avail_placeholders,
            self.term_env,
            &mut hole_vars,
        )?;

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let eq_steps: Vec<ProofStep> = eq_props
                .iter()
                .enumerate()
                .map(|(i, (_, _, eqp))| pgen.prove_dne(ProofStep::Assume(hyps[i].clone()), eqp))
                .collect();
            let eq_result = if used_holes.is_empty() {
                ProofStep::Refl(lhs_owned.clone())
            } else {
                let holes = used_holes
                    .iter()
                    .map(|&(vid, eq_idx, flip)| {
                        let base = eq_steps[eq_idx].clone();
                        let s = if flip {
                            ProofStep::Sym(Box::new(base))
                        } else {
                            base
                        };
                        (vid, s)
                    })
                    .collect();
                ProofStep::Cong {
                    template: template.clone(),
                    holes,
                }
            };
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(eq_result),
                hyp_b: Box::new(ProofStep::Assume(hyps[hyps.len() - 1].clone())),
                target: bot(),
            })
        })
    }

    fn rule_eq_congruent_pred(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        raw_clause: &[SExpr],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "eq_congruent_pred", premises)?;
        if clause.len() < 3 {
            return Err(invalid_step(
                step_id,
                "`eq_congruent_pred` expects negated equalities followed by `(not (P ...))` and `(P ...)`",
            ));
        }
        let n_eqs = clause.len() - 2;
        let mut eq_props = Vec::with_capacity(n_eqs);
        for lit in &clause[..n_eqs] {
            let VclProp::Not(inner) = lit else {
                return Err(invalid_step(
                    step_id,
                    "`eq_congruent_pred` prefix literals must be negated equalities",
                ));
            };
            let VclProp::Eq(a, b) = inner.as_ref() else {
                return Err(invalid_step(
                    step_id,
                    "`eq_congruent_pred` prefix literals must negate equalities",
                ));
            };
            eq_props.push((a.clone(), b.clone(), (**inner).clone()));
        }

        // Last two literals: either `((not P1), P2)` or `(P1, (not P2))`.
        let (neg_idx, pos_idx, raw_from, raw_to) =
            if let Some(inner1) = unwrap_raw_not(&raw_clause[n_eqs]) {
                (n_eqs, n_eqs + 1, inner1, &raw_clause[n_eqs + 1])
            } else if let Some(inner2) = unwrap_raw_not(&raw_clause[n_eqs + 1]) {
                (n_eqs + 1, n_eqs, inner2, &raw_clause[n_eqs])
            } else {
                return Err(invalid_step(
                    step_id,
                    "`eq_congruent_pred` final two literals must have opposite polarities",
                ));
            };

        let (t_from, p_from) = self.translate_bool_pair(raw_from, step_id)?;
        let (t_to, p_to) = self.translate_bool_pair(raw_to, step_id)?;

        let mut hole_vars = Vec::new();
        let avail_placeholders: Vec<(VclTerm, VclTerm, usize)> = eq_props
            .iter()
            .enumerate()
            .map(|(i, (a, b, _))| (a.clone(), b.clone(), i))
            .collect();
        let (template, used_holes) = build_cong_template_indices(
            step_id,
            &t_from,
            &t_to,
            &avail_placeholders,
            self.term_env,
            &mut hole_vars,
        )?;

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let eq_steps: Vec<ProofStep> = eq_props
                .iter()
                .enumerate()
                .map(|(i, (_, _, eqp))| pgen.prove_dne(ProofStep::Assume(hyps[i].clone()), eqp))
                .collect();
            let cong_eq = if used_holes.is_empty() {
                ProofStep::Refl(t_from.clone())
            } else {
                let holes = used_holes
                    .iter()
                    .map(|&(vid, eq_idx, flip)| {
                        let base = eq_steps[eq_idx].clone();
                        let s = if flip {
                            ProofStep::Sym(Box::new(base))
                        } else {
                            base
                        };
                        (vid, s)
                    })
                    .collect();
                ProofStep::Cong {
                    template: template.clone(),
                    holes,
                }
            };

            let h_cong = pgen.fresh_hyp("cp_eq");
            let h_from = pgen.fresh_hyp("cp_from");
            let h_btf = pgen.fresh_hyp("cp_btf");
            let h_btt = pgen.fresh_hyp("cp_btt");
            let h_to = pgen.fresh_hyp("cp_to");

            let from_step = pgen.prove_dne(ProofStep::Assume(hyps[neg_idx].clone()), &p_from);
            let bt_from = pgen.prop_to_bool_true(
                ProofStep::Assume(h_from.clone()),
                &p_from,
                &t_from,
                step_id,
            )?;
            let bt_to = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(h_cong.clone())),
                dir: RewriteDir::LeftToRight,
                base_proof: Box::new(ProofStep::Assume(h_btf.clone())),
                result_prop: VclProp::BoolTrue(t_to.clone()),
            };
            let to_step =
                pgen.bool_true_to_prop(ProofStep::Assume(h_btt.clone()), &t_to, &p_to, step_id)?;
            Ok(wrap_cuts(
                vec![
                    (h_cong, VclProp::Eq(t_from.clone(), t_to.clone()), cong_eq),
                    (h_from, p_from.clone(), from_step),
                    (h_btf, VclProp::BoolTrue(t_from.clone()), bt_from),
                    (h_btt, VclProp::BoolTrue(t_to.clone()), bt_to),
                    (h_to.clone(), p_to.clone(), to_step),
                ],
                ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::Assume(h_to)),
                    hyp_b: Box::new(ProofStep::Assume(hyps[pos_idx].clone())),
                    target: bot(),
                },
            ))
        })
    }

    fn rule_eq_simplify(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "eq_simplify", premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`eq_simplify` expects unit equality conclusion",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`eq_simplify` conclusion must be an equality",
            ));
        };

        let eq_proof = self.prove_eq_simplify_pair(step_id, lhs, rhs)?;
        Ok(self.pgen.lift_unit(eq_proof, &clause[0]))
    }

    fn prove_eq_simplify_pair(
        &mut self,
        step_id: &str,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> Result<ProofStep, AletheError> {
        // 1. Reflexive: `a == a`
        if terms_alpha_eq(lhs, rhs) {
            return Ok(ProofStep::Refl(lhs.clone()));
        }

        // 2. `(a == a) = true`
        if let VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs: a,
            rhs: b,
            ..
        } = lhs
            && terms_alpha_eq(a, b)
            && is_bool_lit_term(rhs, true)
        {
            return Ok(ProofStep::StepReduce {
                from: lhs.clone(),
                to: rhs.clone(),
                rule: ReduceRule::BoolEqRefl,
            });
        }

        // 3. `(c1 == c2) = false` for distinct closed literals
        if let VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs: a,
            rhs: b,
            ..
        } = lhs
            && is_bool_lit_term(rhs, false)
            && matches!((a.as_ref(), b.as_ref()), (VclTerm::Lit { value: va, .. }, VclTerm::Lit { value: vb, .. }) if va != vb)
        {
            let ht = self.pgen.fresh_hyp("eqs_t");
            let hf = self.pgen.fresh_hyp("eqs_f");
            let goal = VclProp::Eq(lhs.clone(), rhs.clone());
            let eq_ab = ProofStep::BoolEqElim(Box::new(ProofStep::Assume(ht.clone())));
            let then_proof = ProofStep::Contradiction {
                hyp_a: Box::new(eq_ab),
                hyp_b: Box::new(ProofStep::Refl((**a).clone())),
                target: goal,
            };
            return Ok(ProofStep::CaseSplit {
                cond: lhs.clone(),
                true_hyp: ht,
                then_proof: Box::new(then_proof),
                false_hyp: hf.clone(),
                else_proof: Box::new(ProofStep::Assume(hf)),
            });
        }

        // 4. `(!true) = false` and `(!false) = true`
        if let VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr,
            ..
        } = lhs
        {
            if is_bool_lit_term(expr, true) && is_bool_lit_term(rhs, false) {
                return Ok(ProofStep::StepReduce {
                    from: lhs.clone(),
                    to: rhs.clone(),
                    rule: ReduceRule::BoolNotTrue,
                });
            }
            if is_bool_lit_term(expr, false) && is_bool_lit_term(rhs, true) {
                return Ok(ProofStep::StepReduce {
                    from: lhs.clone(),
                    to: rhs.clone(),
                    rule: ReduceRule::BoolNotFalse,
                });
            }
        }

        // 5. `((true == p) = p)`, `((p == true) = p)`, `((false == p) = !p)`, `((p == false) = !p)`
        if let VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs: a,
            rhs: b,
            ..
        } = lhs
        {
            let bool_ident_target = if (is_bool_lit_term(a, true) && terms_alpha_eq(b, rhs))
                || (is_bool_lit_term(b, true) && terms_alpha_eq(a, rhs))
            {
                Some((rhs.clone(), true))
            } else if let VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr: inner,
                ..
            } = rhs
            {
                if (is_bool_lit_term(a, false) && terms_alpha_eq(b, inner))
                    || (is_bool_lit_term(b, false) && terms_alpha_eq(a, inner))
                {
                    Some(((**inner).clone(), false))
                } else {
                    None
                }
            } else {
                None
            };

            if let Some((p_term, is_true_side)) = bool_ident_target {
                let ht = self.pgen.fresh_hyp("eqs_pt");
                let hf = self.pgen.fresh_hyp("eqs_pf");
                let goal = VclProp::Eq(lhs.clone(), rhs.clone());

                let make_branch = |val: bool, hp: String| -> ProofStep {
                    // Rewrite `lhs` and `rhs` using `hp: p_term == val` to closed Bool literals,
                    // then prove equality via `EvalEq`.
                    let lhs_const = VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(if is_bool_lit_term(a, is_true_side) {
                            VclTerm::bool_lit(is_true_side)
                        } else {
                            VclTerm::bool_lit(val)
                        }),
                        rhs: Box::new(if is_bool_lit_term(a, is_true_side) {
                            VclTerm::bool_lit(val)
                        } else {
                            VclTerm::bool_lit(is_true_side)
                        }),
                        origin: None,
                    };
                    let rhs_const = if is_true_side {
                        VclTerm::bool_lit(val)
                    } else {
                        VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(val)),
                            origin: None,
                        }
                    };
                    let base = ProofStep::EvalEq {
                        lhs: lhs_const,
                        rhs: rhs_const,
                    };
                    ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(hp)),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(base),
                        result_prop: goal.clone(),
                    }
                };

                return Ok(ProofStep::CaseSplit {
                    cond: p_term,
                    true_hyp: ht.clone(),
                    then_proof: Box::new(make_branch(true, ht)),
                    false_hyp: hf.clone(),
                    else_proof: Box::new(make_branch(false, hf)),
                });
            }

            // 6. `((a == b) = (b == a))`
            if let VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs: ra,
                rhs: rb,
                ..
            } = rhs
                && terms_alpha_eq(a, rb)
                && terms_alpha_eq(b, ra)
            {
                let goal = VclProp::Eq(lhs.clone(), rhs.clone());
                let hlt = self.pgen.fresh_hyp("sym_lt");
                let hlf = self.pgen.fresh_hyp("sym_lf");
                let hrt = self.pgen.fresh_hyp("sym_rt");
                let hrf = self.pgen.fresh_hyp("sym_rf");
                let hrt2 = self.pgen.fresh_hyp("sym_rt2");
                let hrf2 = self.pgen.fresh_hyp("sym_rf2");

                let both_true = ProofStep::Trans(
                    Box::new(ProofStep::Assume(hlt.clone())),
                    Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(hrt.clone())))),
                );
                let lt_rf = ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::BoolEqIntro(Box::new(ProofStep::Sym(Box::new(
                        ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hlt.clone()))),
                    ))))),
                    hyp_b: Box::new(ProofStep::Assume(hrf.clone())),
                    target: goal.clone(),
                };
                let lf_rt = ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::BoolEqIntro(Box::new(ProofStep::Sym(Box::new(
                        ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hrt2.clone()))),
                    ))))),
                    hyp_b: Box::new(ProofStep::Assume(hlf.clone())),
                    target: goal,
                };
                let both_false = ProofStep::Trans(
                    Box::new(ProofStep::Assume(hlf.clone())),
                    Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(hrf2.clone())))),
                );

                return Ok(ProofStep::CaseSplit {
                    cond: lhs.clone(),
                    true_hyp: hlt,
                    then_proof: Box::new(ProofStep::CaseSplit {
                        cond: rhs.clone(),
                        true_hyp: hrt,
                        then_proof: Box::new(both_true),
                        false_hyp: hrf,
                        else_proof: Box::new(lt_rf),
                    }),
                    false_hyp: hlf,
                    else_proof: Box::new(ProofStep::CaseSplit {
                        cond: rhs.clone(),
                        true_hyp: hrt2,
                        then_proof: Box::new(lf_rt),
                        false_hyp: hrf2,
                        else_proof: Box::new(both_false),
                    }),
                });
            }
        }

        // 7. `(!!p) = p`
        if let VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr: outer,
            ..
        } = lhs
            && let VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr: inner,
                ..
            } = outer.as_ref()
            && terms_alpha_eq(inner, rhs)
        {
            let ht = self.pgen.fresh_hyp("dne_t");
            let hf = self.pgen.fresh_hyp("dne_f");
            let goal = VclProp::Eq(lhs.clone(), rhs.clone());
            let then_p = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(ProofStep::EvalEq {
                    lhs: VclTerm::Unary {
                        op: VclUnaryOp::Not,
                        expr: Box::new(VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(true)),
                            origin: None,
                        }),
                        origin: None,
                    },
                    rhs: VclTerm::bool_lit(true),
                }),
                result_prop: goal.clone(),
            };
            let else_p = ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                dir: RewriteDir::RightToLeft,
                base_proof: Box::new(ProofStep::EvalEq {
                    lhs: VclTerm::Unary {
                        op: VclUnaryOp::Not,
                        expr: Box::new(VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(false)),
                            origin: None,
                        }),
                        origin: None,
                    },
                    rhs: VclTerm::bool_lit(false),
                }),
                result_prop: goal,
            };
            return Ok(ProofStep::CaseSplit {
                cond: rhs.clone(),
                true_hyp: ht,
                then_proof: Box::new(then_p),
                false_hyp: hf,
                else_proof: Box::new(else_p),
            });
        }

        Err(invalid_step(
            step_id,
            "`eq_simplify` conclusion does not match any supported sound equality simplification",
        ))
    }

    fn rule_def_unfold(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`def_unfold` expects unit equality clause `(= (f args...) body)`",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`def_unfold` conclusion must be an equality",
            ));
        };

        let try_dir =
            |call: &VclTerm, body: &VclTerm| -> Option<(vouch_kernel::DefId, Vec<VclTerm>, bool)> {
                let VclTerm::Call { callee, args, .. } = call else {
                    return None;
                };
                let adef = self.term_env.admitted().get(*callee)?;
                if args.len() != adef.def.params.len() {
                    return None;
                }
                let mut subst = BTreeMap::new();
                for ((vid, _, _), arg) in adef.def.params.iter().zip(args) {
                    subst.insert(*vid, arg.clone());
                }
                let unfolded = subst_term_many(&adef.def.body, &subst);
                if terms_alpha_eq(body, &unfolded) {
                    Some((*callee, args.clone(), adef.def.requires.is_some()))
                } else {
                    None
                }
            };

        let (callee, args, has_req, reversed) = if let Some((c, a, r)) = try_dir(lhs, rhs) {
            (c, a, r, false)
        } else if let Some((c, a, r)) = try_dir(rhs, lhs) {
            (c, a, r, true)
        } else {
            return Err(invalid_step(
                step_id,
                "`def_unfold` equality does not match any admitted VclDef body unfolding",
            ));
        };

        let precond_proofs = if has_req {
            if premises.len() != 1 || premises[0].clause.len() != 1 {
                return Err(invalid_step(
                    step_id,
                    "`def_unfold` for a definition with `requires` needs 1 unit precondition premise",
                ));
            }
            vec![self.pgen.extract_unit(
                ProofStep::Assume(premises[0].hyp_name.clone()),
                &premises[0].clause[0],
            )]
        } else {
            expect_no_premises(step_id, "def_unfold", premises)?;
            Vec::new()
        };

        let unfold = ProofStep::DefUnfold {
            callee,
            args,
            precond_proofs,
        };
        let oriented = if reversed {
            ProofStep::Sym(Box::new(unfold))
        } else {
            unfold
        };
        Ok(self.pgen.lift_unit(oriented, &clause[0]))
    }

    fn rule_beta(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "beta", premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`beta` expects unit equality clause `(= (let ...) reduced)`",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`beta` conclusion must be an equality",
            ));
        };

        let mut cur = lhs.clone();
        let mut chain_proof: Option<ProofStep> = None;
        while let VclTerm::Let { var, val, body, .. } = &cur {
            let next = subst_term(body, *var, val);
            let step = ProofStep::StepReduce {
                from: cur.clone(),
                to: next.clone(),
                rule: ReduceRule::LetBeta,
            };
            chain_proof = Some(match chain_proof {
                None => step,
                Some(prev) => ProofStep::Trans(Box::new(prev), Box::new(step)),
            });
            cur = next;
            if terms_alpha_eq(&cur, rhs) {
                break;
            }
        }

        if let Some(proof) = chain_proof
            && terms_alpha_eq(&cur, rhs)
        {
            return Ok(self.pgen.lift_unit(proof, &clause[0]));
        }

        Err(invalid_step(
            step_id,
            "`beta` LHS does not beta-reduce via `LetBeta` to RHS",
        ))
    }

    // -------------------------------------------------------------------------
    // Group D: QF_LIA rules
    // -------------------------------------------------------------------------

    fn rule_la_generic(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "la_generic", premises)?;
        if clause.is_empty() {
            return Err(AletheError::InvalidFarkasCertificate {
                step_id: step_id.to_string(),
                message: "`la_generic` cannot prove empty clause without literals".to_string(),
            });
        }
        if args.len() != clause.len() {
            return Err(AletheError::InvalidFarkasCertificate {
                step_id: step_id.to_string(),
                message: format!(
                    "`la_generic` requires exactly {} Farkas coefficient(s) in `:args`, got {}",
                    clause.len(),
                    args.len()
                ),
            });
        }

        // Faithfully parse EVERY provided rational coefficient and clear denominators via `lcm`.
        // NEVER guess, solve, flip signs, or invent coefficients!
        let mut rationals = Vec::with_capacity(args.len());
        let mut common_den = BigInt::from(1);
        for a in args {
            let (p, q) = parse_rational_arg(a, step_id)?;
            common_den = bigint_lcm(&common_den, &q);
            rationals.push((p, q));
        }
        let weights: Vec<BigInt> = rationals
            .into_iter()
            .map(|(p, q)| p * (&common_den / q))
            .collect();

        if weights.iter().all(Zero::is_zero) {
            return Err(AletheError::InvalidFarkasCertificate {
                step_id: step_id.to_string(),
                message: "all Farkas coefficients are zero".to_string(),
            });
        }

        self.emit_la_farkas_clause(step_id, clause, &weights)
    }

    fn emit_la_farkas_clause(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        weights: &[BigInt],
    ) -> Result<ProofStep, AletheError> {
        // Validate inequality weights are non-negative up-front; kernel also re-checks independently.
        for (i, (lit, w)) in clause.iter().zip(weights).enumerate() {
            let effective_prop = match lit {
                VclProp::Not(inner) => inner.as_ref().clone(),
                other => VclProp::Not(Box::new(other.clone())),
            };
            if is_inequality_prop(&effective_prop) && w.is_negative() {
                return Err(AletheError::InvalidFarkasCertificate {
                    step_id: step_id.to_string(),
                    message: format!(
                        "negative Farkas weight ({w}) on linear inequality literal #{i}"
                    ),
                });
            }
        }

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let mut cuts: Vec<CutBinding> = Vec::new();
            let mut weighted_hyps: Vec<(String, BigInt)> = Vec::with_capacity(clause.len());

            for (i, (lit, w)) in clause.iter().zip(weights).enumerate() {
                if let VclProp::Not(inner) = lit {
                    let eff_hyp = pgen.fresh_hyp("la");
                    let dne = pgen.prove_dne(ProofStep::Assume(hyps[i].clone()), inner);
                    cuts.push((eff_hyp.clone(), (**inner).clone(), dne));
                    weighted_hyps.push((eff_hyp, w.clone()));
                } else {
                    weighted_hyps.push((hyps[i].clone(), w.clone()));
                }
            }

            let mut body = ProofStep::LinearArith {
                goal: bot(),
                hyps: weighted_hyps,
            };
            for (hname, prop, proof) in cuts.into_iter().rev() {
                body = ProofStep::Cut {
                    name: hname,
                    prop,
                    proof: Box::new(proof),
                    cont: Box::new(body),
                };
            }
            Ok(body)
        })
    }

    fn rule_la_disequality(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "la_disequality", premises)?;
        if clause.len() != 3 {
            return Err(invalid_step(
                step_id,
                "`la_disequality` expects 3 literals: `(= a b)`, `(not (<= a b))`, `(not (<= b a))`",
            ));
        }

        // Locate the equality literal `(= a b)` and the two order literals.
        let eq_idx = clause
            .iter()
            .position(|l| matches!(l, VclProp::Eq(_, _)))
            .ok_or_else(|| {
                invalid_step(
                    step_id,
                    "`la_disequality` must contain a positive equality literal `(= a b)`",
                )
            })?;
        let VclProp::Eq(a, b) = &clause[eq_idx] else {
            return Err(invalid_step(
                step_id,
                "`la_disequality` equality index did not point to `(= a b)`",
            ));
        };
        let other_indices: Vec<usize> = (0..3).filter(|&i| i != eq_idx).collect();
        let i1 = other_indices[0];
        let i2 = other_indices[1];

        let eff1 = effective_negated_lit(&clause[i1]);
        let eff2 = effective_negated_lit(&clause[i2]);
        let pair1 = extract_le_pair(&eff1);
        let pair2 = extract_le_pair(&eff2);

        let (le_idx, ge_idx) = match (pair1, pair2) {
            (Some((x1, y1)), Some((x2, y2)))
                if terms_alpha_eq(&x1, a)
                    && terms_alpha_eq(&y1, b)
                    && terms_alpha_eq(&x2, b)
                    && terms_alpha_eq(&y2, a) =>
            {
                (i1, i2)
            }
            (Some((x1, y1)), Some((x2, y2)))
                if terms_alpha_eq(&x1, b)
                    && terms_alpha_eq(&y1, a)
                    && terms_alpha_eq(&x2, a)
                    && terms_alpha_eq(&y2, b) =>
            {
                (i2, i1)
            }
            _ => {
                return Err(invalid_step(
                    step_id,
                    "`la_disequality` order literals do not form opposite `a <= b` and `b <= a` bounds",
                ));
            }
        };

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let le_proof = match &clause[le_idx] {
                VclProp::Not(inner) => {
                    pgen.prove_dne(ProofStep::Assume(hyps[le_idx].clone()), inner)
                }
                _ => ProofStep::Assume(hyps[le_idx].clone()),
            };
            let ge_proof = match &clause[ge_idx] {
                VclProp::Not(inner) => {
                    pgen.prove_dne(ProofStep::Assume(hyps[ge_idx].clone()), inner)
                }
                _ => ProofStep::Assume(hyps[ge_idx].clone()),
            };
            let eq_ab = ProofStep::IntAntisym {
                le_proof: Box::new(le_proof),
                ge_proof: Box::new(ge_proof),
            };
            Ok(ProofStep::Contradiction {
                hyp_a: Box::new(eq_ab),
                hyp_b: Box::new(ProofStep::Assume(hyps[eq_idx].clone())),
                target: bot(),
            })
        })
    }

    fn rule_la_totality(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "la_totality", premises)?;
        if clause.len() != 2 {
            return Err(invalid_step(
                step_id,
                "`la_totality` expects 2 order literals (e.g. `(cl (<= a b) (<= b a))`)",
            ));
        }

        // CaseSplit on the Bool comparison term of literal 0, then discharge both branches with LinearArith.
        let cond_term = match &clause[0] {
            VclProp::BoolTrue(t) => t.clone(),
            VclProp::Not(inner) => match inner.as_ref() {
                VclProp::BoolTrue(t) => t.clone(),
                _ => {
                    return Err(invalid_step(
                        step_id,
                        "`la_totality` first literal must be a linear comparison",
                    ));
                }
            },
            _ => {
                return Err(invalid_step(
                    step_id,
                    "`la_totality` first literal must be a linear comparison",
                ));
            }
        };

        self.pgen.wrap_clause_intros(clause, |pgen, hyps| {
            let ht = pgen.fresh_hyp("tot_t");
            let hf = pgen.fresh_hyp("tot_f");

            let (h0_cut, h0_eff) = match &clause[0] {
                VclProp::Not(inner) => {
                    let h = pgen.fresh_hyp("tot_e0");
                    (
                        Some((
                            h.clone(),
                            (**inner).clone(),
                            pgen.prove_dne(ProofStep::Assume(hyps[0].clone()), inner),
                        )),
                        h,
                    )
                }
                _ => (None, hyps[0].clone()),
            };
            let (h1_cut, h1_eff) = match &clause[1] {
                VclProp::Not(inner) => {
                    let h = pgen.fresh_hyp("tot_e1");
                    (
                        Some((
                            h.clone(),
                            (**inner).clone(),
                            pgen.prove_dne(ProofStep::Assume(hyps[1].clone()), inner),
                        )),
                        h,
                    )
                }
                _ => (None, hyps[1].clone()),
            };

            let (then_proof, else_proof) = if matches!(&clause[0], VclProp::Not(_)) {
                // clause[0] is `(not cond)`, so `h0_eff` is `cond == true`:
                // - in `ht: cond == true`, combine `ht` and `h1_eff`
                // - in `hf: cond == false`, `hf` contradicts `h0_eff`
                (
                    ProofStep::LinearArith {
                        goal: bot(),
                        hyps: vec![(ht.clone(), BigInt::from(1)), (h1_eff, BigInt::from(1))],
                    },
                    ProofStep::LinearArith {
                        goal: bot(),
                        hyps: vec![(hf.clone(), BigInt::from(1)), (h0_eff, BigInt::from(1))],
                    },
                )
            } else {
                // clause[0] is `cond`, so `h0_eff` is `Not(cond)`:
                // - in `ht: cond == true`, `ht` contradicts `h0_eff`
                // - in `hf: cond == false`, `hf` + `h1_eff` contradict by totality!
                (
                    ProofStep::LinearArith {
                        goal: bot(),
                        hyps: vec![(ht.clone(), BigInt::from(1)), (h0_eff, BigInt::from(1))],
                    },
                    ProofStep::LinearArith {
                        goal: bot(),
                        hyps: vec![(hf.clone(), BigInt::from(1)), (h1_eff, BigInt::from(1))],
                    },
                )
            };

            let mut body = ProofStep::CaseSplit {
                cond: cond_term.clone(),
                true_hyp: ht,
                then_proof: Box::new(then_proof),
                false_hyp: hf,
                else_proof: Box::new(else_proof),
            };
            if let Some((h, p, s)) = h1_cut {
                body = ProofStep::Cut {
                    name: h,
                    prop: p,
                    proof: Box::new(s),
                    cont: Box::new(body),
                };
            }
            if let Some((h, p, s)) = h0_cut {
                body = ProofStep::Cut {
                    name: h,
                    prop: p,
                    proof: Box::new(s),
                    cont: Box::new(body),
                };
            }
            Ok(body)
        })
    }

    fn rule_la_tautology(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "la_tautology", premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`la_tautology` expects a single linear arithmetic literal",
            ));
        }

        if let VclProp::Eq(_, _) = &clause[0] {
            let eq_proof = ProofStep::LinearArith {
                goal: clause[0].clone(),
                hyps: Vec::new(),
            };
            return Ok(self.pgen.lift_unit(eq_proof, &clause[0]));
        }

        self.emit_la_farkas_clause(step_id, clause, &[BigInt::from(1)])
    }

    fn rule_lia_generic(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
        args: &[SExpr],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "lia_generic", premises)?;
        if !args.is_empty() {
            // Whenever explicit coefficients are provided, enforce exact Farkas verification!
            return self.rule_la_generic(step_id, clause, premises, args);
        }
        if clause.len() == 1 {
            return self.rule_la_tautology(step_id, clause, premises);
        }
        let unit_weights = vec![BigInt::from(1); clause.len()];
        self.emit_la_farkas_clause(step_id, clause, &unit_weights)
    }

    fn rule_arith_eq_simplify(
        &mut self,
        step_id: &str,
        rule: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, rule, premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` expects unit equality clause `(= lhs rhs)`"),
            ));
        }
        let VclProp::Eq(_, _) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                format!("`{rule}` conclusion must be an Int equality"),
            ));
        };
        let eq_proof = ProofStep::LinearArith {
            goal: clause[0].clone(),
            hyps: Vec::new(),
        };
        Ok(self.pgen.lift_unit(eq_proof, &clause[0]))
    }

    fn rule_comp_simplify(
        &mut self,
        step_id: &str,
        clause: &[VclProp],
        premises: &[DerivedStep],
    ) -> Result<ProofStep, AletheError> {
        expect_no_premises(step_id, "comp_simplify", premises)?;
        if clause.len() != 1 {
            return Err(invalid_step(
                step_id,
                "`comp_simplify` expects unit equality clause `(= lhs rhs)`",
            ));
        }
        let VclProp::Eq(lhs, rhs) = &clause[0] else {
            return Err(invalid_step(
                step_id,
                "`comp_simplify` conclusion must be an equality between Bool comparisons",
            ));
        };

        if terms_alpha_eq(lhs, rhs) {
            return Ok(self
                .pgen
                .lift_unit(ProofStep::Refl(lhs.clone()), &clause[0]));
        }

        // Fast-path when `eq_simplify` handles it directly (e.g. `(= (= x x) true)`).
        if let Ok(eq_step) = self.prove_eq_simplify_pair(step_id, lhs, rhs) {
            return Ok(self.pgen.lift_unit(eq_step, &clause[0]));
        }

        let goal = clause[0].clone();
        let hlt = self.pgen.fresh_hyp("cmp_lt");
        let hlf = self.pgen.fresh_hyp("cmp_lf");
        let hrt = self.pgen.fresh_hyp("cmp_rt");
        let hrf = self.pgen.fresh_hyp("cmp_rf");
        let hrt2 = self.pgen.fresh_hyp("cmp_rt2");
        let hrf2 = self.pgen.fresh_hyp("cmp_rf2");

        let mk_mismatch = |h_left: &str,
                           lhs_t: &VclTerm,
                           lhs_val: bool,
                           h_right: &str,
                           rhs_t: &VclTerm,
                           rhs_val: bool|
         -> ProofStep {
            if is_bool_lit_term(lhs_t, !lhs_val) {
                return ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::Assume(h_left.to_string())),
                    hyp_b: Box::new(ProofStep::Refl(lhs_t.clone())),
                    target: goal.clone(),
                };
            }
            if is_bool_lit_term(rhs_t, !rhs_val) {
                return ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::Assume(h_right.to_string())),
                    hyp_b: Box::new(ProofStep::Refl(rhs_t.clone())),
                    target: goal.clone(),
                };
            }
            let mut hyps = Vec::new();
            if !is_bool_lit_term(lhs_t, lhs_val) {
                hyps.push((h_left.to_string(), BigInt::from(1)));
            }
            if !is_bool_lit_term(rhs_t, rhs_val) {
                hyps.push((h_right.to_string(), BigInt::from(1)));
            }
            ProofStep::LinearArith {
                goal: goal.clone(),
                hyps,
            }
        };

        let both_true = ProofStep::Trans(
            Box::new(ProofStep::Assume(hlt.clone())),
            Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(hrt.clone())))),
        );
        let lt_rf = mk_mismatch(&hlt, lhs, true, &hrf, rhs, false);
        let lf_rt = mk_mismatch(&hlf, lhs, false, &hrt2, rhs, true);
        let both_false = ProofStep::Trans(
            Box::new(ProofStep::Assume(hlf.clone())),
            Box::new(ProofStep::Sym(Box::new(ProofStep::Assume(hrf2.clone())))),
        );

        let split = ProofStep::CaseSplit {
            cond: lhs.clone(),
            true_hyp: hlt,
            then_proof: Box::new(ProofStep::CaseSplit {
                cond: rhs.clone(),
                true_hyp: hrt,
                then_proof: Box::new(both_true),
                false_hyp: hrf,
                else_proof: Box::new(lt_rf),
            }),
            false_hyp: hlf,
            else_proof: Box::new(ProofStep::CaseSplit {
                cond: rhs.clone(),
                true_hyp: hrt2,
                then_proof: Box::new(lf_rt),
                false_hyp: hrf2,
                else_proof: Box::new(both_false),
            }),
        };
        Ok(self.pgen.lift_unit(split, &clause[0]))
    }

    fn translate_bool_pair(
        &mut self,
        expr: &SExpr,
        step_id: &str,
    ) -> Result<(VclTerm, VclProp), AletheError> {
        match self.term_env.translate_unified(expr, Some(step_id))? {
            TranslatedExpr::Bool { term, prop } => Ok((term, prop)),
            TranslatedExpr::PropOnly(_) => Err(AletheError::TypeMismatch {
                step_id: Some(step_id.to_string()),
                message: "quantified formula cannot appear inside Bool term equality/ite"
                    .to_string(),
            }),
            TranslatedExpr::Value(_, ty) => Err(AletheError::TypeMismatch {
                step_id: Some(step_id.to_string()),
                message: format!("expected Bool expression, got {ty}"),
            }),
        }
    }
}

// =============================================================================
// ProofGen: Fresh hypothesis names & verified Prop <-> BoolTrue(VclTerm) bridge
// =============================================================================

struct ProofGen {
    counter: usize,
}

impl ProofGen {
    fn new() -> Self {
        Self { counter: 0 }
    }

    fn fresh_hyp(&mut self, prefix: &str) -> String {
        let id = self.counter;
        self.counter += 1;
        format!("__al_{prefix}_{id}")
    }

    fn wrap_clause_intros<F>(
        &mut self,
        lits: &[VclProp],
        build_body: F,
    ) -> Result<ProofStep, AletheError>
    where
        F: FnOnce(&mut Self, &[String]) -> Result<ProofStep, AletheError>,
    {
        let hyps: Vec<String> = (0..lits.len()).map(|_| self.fresh_hyp("cl")).collect();
        let mut step = build_body(self, &hyps)?;
        for (h, lit) in hyps.into_iter().zip(lits).rev() {
            step = ProofStep::ImplIntro {
                hyp_name: h,
                antecedent: VclProp::Not(Box::new(lit.clone())),
                body: Box::new(step),
            };
        }
        Ok(step)
    }

    fn prove_dne(&mut self, not_not_p: ProofStep, p: &VclProp) -> ProofStep {
        let h = self.fresh_hyp("dne");
        ProofStep::ByContradiction {
            hyp_name: h.clone(),
            target: Box::new(p.clone()),
            proof_of_false: Box::new(ProofStep::Contradiction {
                hyp_a: Box::new(ProofStep::Assume(h)),
                hyp_b: Box::new(not_not_p),
                target: bot(),
            }),
        }
    }

    fn prove_dni(&mut self, p_proof: ProofStep, p: &VclProp) -> ProofStep {
        let h = self.fresh_hyp("dni");
        ProofStep::NotIntro {
            hyp_name: h.clone(),
            prop: Box::new(VclProp::Not(Box::new(p.clone()))),
            proof_of_false: Box::new(ProofStep::Contradiction {
                hyp_a: Box::new(p_proof),
                hyp_b: Box::new(ProofStep::Assume(h)),
                target: bot(),
            }),
        }
    }

    fn lift_unit(&mut self, p_proof: ProofStep, p: &VclProp) -> ProofStep {
        let h = self.fresh_hyp("unit");
        ProofStep::ImplIntro {
            hyp_name: h.clone(),
            antecedent: VclProp::Not(Box::new(p.clone())),
            body: Box::new(ProofStep::Contradiction {
                hyp_a: Box::new(p_proof),
                hyp_b: Box::new(ProofStep::Assume(h)),
                target: bot(),
            }),
        }
    }

    fn extract_unit(&mut self, unit_clause_proof: ProofStep, p: &VclProp) -> ProofStep {
        let h = self.fresh_hyp("ext");
        ProofStep::ByContradiction {
            hyp_name: h.clone(),
            target: Box::new(p.clone()),
            proof_of_false: Box::new(ProofStep::ModusPonens {
                imp: Box::new(unit_clause_proof),
                ant: Box::new(ProofStep::Assume(h)),
            }),
        }
    }

    fn build_or_proof(
        &mut self,
        disjuncts: &[VclProp],
        idx: usize,
        fi_proof: ProofStep,
    ) -> ProofStep {
        if disjuncts.len() == 1 {
            return fi_proof;
        }
        let hyps: Vec<String> = (0..disjuncts.len() - 1)
            .map(|_| self.fresh_hyp("or_in"))
            .collect();
        let mut step = if idx == disjuncts.len() - 1 {
            fi_proof
        } else {
            ProofStep::Contradiction {
                hyp_a: Box::new(fi_proof),
                hyp_b: Box::new(ProofStep::Assume(hyps[idx].clone())),
                target: disjuncts[disjuncts.len() - 1].clone(),
            }
        };
        for (h, d) in hyps
            .into_iter()
            .zip(&disjuncts[..disjuncts.len() - 1])
            .rev()
        {
            step = ProofStep::ImplIntro {
                hyp_name: h,
                antecedent: VclProp::Not(Box::new(d.clone())),
                body: Box::new(step),
            };
        }
        step
    }

    /// Derive `Eq(term, false)` from `not_prop_proof: Not(prop)` where `prop <-> BoolTrue(term)`.
    fn not_prop_to_eq_false(
        &mut self,
        not_prop_proof: ProofStep,
        prop: &VclProp,
        term: &VclTerm,
        step_id: &str,
    ) -> Result<ProofStep, AletheError> {
        let ht = self.fresh_hyp("nf_t");
        let hf = self.fresh_hyp("nf_f");
        let p_from_ht = self.bool_true_to_prop(
            ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
            term,
            prop,
            step_id,
        )?;
        let then_branch = ProofStep::Contradiction {
            hyp_a: Box::new(p_from_ht),
            hyp_b: Box::new(not_prop_proof),
            target: VclProp::Eq(term.clone(), VclTerm::bool_lit(false)),
        };
        Ok(ProofStep::CaseSplit {
            cond: term.clone(),
            true_hyp: ht,
            then_proof: Box::new(then_branch),
            false_hyp: hf.clone(),
            else_proof: Box::new(ProofStep::Assume(hf)),
        })
    }

    /// Derive `VclProp::BoolTrue(term)` from `proof: prop`.
    fn prop_to_bool_true(
        &mut self,
        proof: ProofStep,
        prop: &VclProp,
        term: &VclTerm,
        step_id: &str,
    ) -> Result<ProofStep, AletheError> {
        self.try_prop_to_bool_true(proof, prop, term)
            .ok_or_else(|| {
                invalid_step(
                    step_id,
                    "could not bridge logical proposition to equivalent Bool VCL term",
                )
            })
    }

    /// Derive `prop` from `proof: VclProp::BoolTrue(term)`.
    fn bool_true_to_prop(
        &mut self,
        proof: ProofStep,
        term: &VclTerm,
        prop: &VclProp,
        step_id: &str,
    ) -> Result<ProofStep, AletheError> {
        self.try_bool_true_to_prop(proof, term, prop)
            .ok_or_else(|| {
                invalid_step(
                    step_id,
                    "could not bridge Bool VCL term to equivalent logical proposition",
                )
            })
    }

    fn try_prop_to_bool_true(
        &mut self,
        proof: ProofStep,
        prop: &VclProp,
        term: &VclTerm,
    ) -> Option<ProofStep> {
        if let VclProp::BoolTrue(t) = prop
            && terms_alpha_eq(t, term)
        {
            return Some(proof);
        }

        match (prop, term) {
            (
                VclProp::Eq(a, b),
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: a2,
                    rhs: b2,
                    ..
                },
            ) if terms_alpha_eq(a, a2) && terms_alpha_eq(b, b2) => Some(ProofStep::BoolTrueIntro(
                Box::new(ProofStep::BoolEqIntro(Box::new(proof))),
            )),

            (
                VclProp::Not(inner_p),
                VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: inner_t,
                    ..
                },
            ) => {
                let ht = self.fresh_hyp("nb_t");
                let hf = self.fresh_hyp("nb_f");
                let inner_from_ht = self.try_bool_true_to_prop(
                    ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                    inner_t,
                    inner_p,
                )?;
                let then_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(inner_from_ht),
                    hyp_b: Box::new(proof),
                    target: VclProp::BoolTrue(term.clone()),
                };
                let red = ProofStep::StepReduce {
                    from: VclTerm::Unary {
                        op: VclUnaryOp::Not,
                        expr: Box::new(VclTerm::bool_lit(false)),
                        origin: None,
                    },
                    to: VclTerm::bool_lit(true),
                    rule: ReduceRule::BoolNotFalse,
                };
                let eq_true = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(red),
                    result_prop: VclProp::Eq(term.clone(), VclTerm::bool_lit(true)),
                };
                Some(ProofStep::CaseSplit {
                    cond: (**inner_t).clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_proof),
                    false_hyp: hf,
                    else_proof: Box::new(ProofStep::BoolTrueIntro(Box::new(eq_true))),
                })
            }

            (
                VclProp::Not(inner_p),
                VclTerm::Binary {
                    op: VclBinOp::Ne,
                    lhs: a2,
                    rhs: b2,
                    ..
                },
            ) if matches!(inner_p.as_ref(), VclProp::Eq(a, b) if terms_alpha_eq(a, a2) && terms_alpha_eq(b, b2)) =>
            {
                let ht = self.fresh_hyp("neb_t");
                let hf = self.fresh_hyp("neb_f");
                let eq_ab = ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hf.clone())));
                let else_proof = ProofStep::Contradiction {
                    hyp_a: Box::new(eq_ab),
                    hyp_b: Box::new(proof),
                    target: VclProp::BoolTrue(term.clone()),
                };
                Some(ProofStep::CaseSplit {
                    cond: term.clone(),
                    true_hyp: ht.clone(),
                    then_proof: Box::new(ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht)))),
                    false_hyp: hf,
                    else_proof: Box::new(else_proof),
                })
            }

            (
                VclProp::And(p1, p2),
                VclTerm::If {
                    cond: t1,
                    then_branch: t2,
                    else_branch,
                    ..
                },
            ) if is_bool_lit_term(else_branch, false) => {
                let bt1 = self.try_prop_to_bool_true(
                    ProofStep::AndElimLeft(Box::new(proof.clone())),
                    p1,
                    t1,
                )?;
                let bt2 =
                    self.try_prop_to_bool_true(ProofStep::AndElimRight(Box::new(proof)), p2, t2)?;
                let eq_t1 = ProofStep::BoolTrueElim(Box::new(bt1));
                let red = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    },
                    to: (**t2).clone(),
                    rule: ReduceRule::IfTrue,
                };
                let bt_if_true = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt2),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    }),
                };
                Some(ProofStep::Rewrite {
                    eq_proof: Box::new(eq_t1),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(bt_if_true),
                    result_prop: VclProp::BoolTrue(term.clone()),
                })
            }

            (
                VclProp::Implies(ant, p2),
                VclTerm::If {
                    cond: t1,
                    then_branch,
                    else_branch: t2,
                    ..
                },
            ) if is_bool_lit_term(then_branch, true) => {
                // Either `or`: `Implies(Not(p1), p2)` with `If(t1, true, t2)`
                // or `implies`: `Implies(p1, p2)` with `If(!t1, true, t2)`.
                if let VclProp::Not(p1) = ant.as_ref() {
                    let ht = self.fresh_hyp("orb_t");
                    let hf = self.fresh_hyp("orb_f");
                    let red_t = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(true)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: VclTerm::bool_lit(true),
                        rule: ReduceRule::IfTrue,
                    };
                    let then_p = ProofStep::BoolTrueIntro(Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(red_t),
                        result_prop: VclProp::Eq(term.clone(), VclTerm::bool_lit(true)),
                    }));

                    let h1 = self.fresh_hyp("orb_p1");
                    let bt1 = self.try_prop_to_bool_true(ProofStep::Assume(h1.clone()), p1, t1)?;
                    let not_p1 = ProofStep::NotIntro {
                        hyp_name: h1,
                        prop: p1.clone(),
                        proof_of_false: Box::new(ProofStep::Contradiction {
                            hyp_a: Box::new(bt1),
                            hyp_b: Box::new(ProofStep::Assume(hf.clone())),
                            target: bot(),
                        }),
                    };
                    let p2_step = ProofStep::ModusPonens {
                        imp: Box::new(proof),
                        ant: Box::new(not_p1),
                    };
                    let bt2 = self.try_prop_to_bool_true(p2_step, p2, t2)?;
                    let red_f = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: (**t2).clone(),
                        rule: ReduceRule::IfFalse,
                    };
                    let else_p = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Rewrite {
                            eq_proof: Box::new(red_f),
                            dir: RewriteDir::RightToLeft,
                            base_proof: Box::new(bt2),
                            result_prop: VclProp::BoolTrue(VclTerm::If {
                                cond: Box::new(VclTerm::bool_lit(false)),
                                then_branch: then_branch.clone(),
                                else_branch: t2.clone(),
                                origin: None,
                            }),
                        }),
                        result_prop: VclProp::BoolTrue(term.clone()),
                    };
                    return Some(ProofStep::CaseSplit {
                        cond: (**t1).clone(),
                        true_hyp: ht,
                        then_proof: Box::new(then_p),
                        false_hyp: hf,
                        else_proof: Box::new(else_p),
                    });
                }

                if let VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: inner_t1,
                    ..
                } = t1.as_ref()
                {
                    let ht = self.fresh_hyp("impb_t");
                    let hf = self.fresh_hyp("impb_f");
                    let p1_from_ht = self.try_bool_true_to_prop(
                        ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                        inner_t1,
                        ant,
                    )?;
                    let p2_step = ProofStep::ModusPonens {
                        imp: Box::new(proof),
                        ant: Box::new(p1_from_ht),
                    };
                    let bt2 = self.try_prop_to_bool_true(p2_step, p2, t2)?;
                    let not_true = ProofStep::StepReduce {
                        from: VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(true)),
                            origin: None,
                        },
                        to: VclTerm::bool_lit(false),
                        rule: ReduceRule::BoolNotTrue,
                    };
                    let neg_t1_false = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(not_true),
                        result_prop: VclProp::Eq((**t1).clone(), VclTerm::bool_lit(false)),
                    };
                    let red_f = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: (**t2).clone(),
                        rule: ReduceRule::IfFalse,
                    };
                    let then_p = ProofStep::Rewrite {
                        eq_proof: Box::new(neg_t1_false),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Rewrite {
                            eq_proof: Box::new(red_f),
                            dir: RewriteDir::RightToLeft,
                            base_proof: Box::new(bt2),
                            result_prop: VclProp::BoolTrue(VclTerm::If {
                                cond: Box::new(VclTerm::bool_lit(false)),
                                then_branch: then_branch.clone(),
                                else_branch: t2.clone(),
                                origin: None,
                            }),
                        }),
                        result_prop: VclProp::BoolTrue(term.clone()),
                    };

                    let not_false = ProofStep::StepReduce {
                        from: VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(false)),
                            origin: None,
                        },
                        to: VclTerm::bool_lit(true),
                        rule: ReduceRule::BoolNotFalse,
                    };
                    let neg_t1_true = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(not_false),
                        result_prop: VclProp::Eq((**t1).clone(), VclTerm::bool_lit(true)),
                    };
                    let red_t = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(true)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: VclTerm::bool_lit(true),
                        rule: ReduceRule::IfTrue,
                    };
                    let else_p = ProofStep::BoolTrueIntro(Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(neg_t1_true),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(red_t),
                        result_prop: VclProp::Eq(term.clone(), VclTerm::bool_lit(true)),
                    }));

                    return Some(ProofStep::CaseSplit {
                        cond: (**inner_t1).clone(),
                        true_hyp: ht,
                        then_proof: Box::new(then_p),
                        false_hyp: hf,
                        else_proof: Box::new(else_p),
                    });
                }

                None
            }

            (_, VclTerm::Let { var, val, body, .. }) => {
                let reduced = subst_term(body, *var, val);
                let inner = self.try_prop_to_bool_true(proof, prop, &reduced)?;
                let red = ProofStep::StepReduce {
                    from: term.clone(),
                    to: reduced,
                    rule: ReduceRule::LetBeta,
                };
                Some(ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::RightToLeft,
                    base_proof: Box::new(inner),
                    result_prop: VclProp::BoolTrue(term.clone()),
                })
            }

            _ => None,
        }
    }

    fn try_bool_true_to_prop(
        &mut self,
        proof: ProofStep,
        term: &VclTerm,
        prop: &VclProp,
    ) -> Option<ProofStep> {
        if let VclProp::BoolTrue(t) = prop
            && terms_alpha_eq(t, term)
        {
            return Some(proof);
        }

        if let VclTerm::Let { var, val, body, .. } = term {
            let reduced = subst_term(body, *var, val);
            let red = ProofStep::StepReduce {
                from: term.clone(),
                to: reduced.clone(),
                rule: ReduceRule::LetBeta,
            };
            let rew = ProofStep::Rewrite {
                eq_proof: Box::new(red),
                dir: RewriteDir::LeftToRight,
                base_proof: Box::new(proof),
                result_prop: VclProp::BoolTrue(reduced.clone()),
            };
            return self.try_bool_true_to_prop(rew, &reduced, prop);
        }

        match (term, prop) {
            (
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs: a,
                    rhs: b,
                    ..
                },
                VclProp::Eq(a2, b2),
            ) if terms_alpha_eq(a, a2) && terms_alpha_eq(b, b2) => {
                Some(ProofStep::BoolEqElim(Box::new(proof)))
            }

            (
                VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: inner_t,
                    ..
                },
                VclProp::Not(inner_p),
            ) => {
                let h = self.fresh_hyp("bn_in");
                let bt_in =
                    self.try_prop_to_bool_true(ProofStep::Assume(h.clone()), inner_p, inner_t)?;
                let eq_true = ProofStep::BoolTrueElim(Box::new(bt_in));
                let bt_not_true = ProofStep::Rewrite {
                    eq_proof: Box::new(eq_true),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(proof),
                    result_prop: VclProp::BoolTrue(VclTerm::Unary {
                        op: VclUnaryOp::Not,
                        expr: Box::new(VclTerm::bool_lit(true)),
                        origin: None,
                    }),
                };
                let red = ProofStep::StepReduce {
                    from: VclTerm::Unary {
                        op: VclUnaryOp::Not,
                        expr: Box::new(VclTerm::bool_lit(true)),
                        origin: None,
                    },
                    to: VclTerm::bool_lit(false),
                    rule: ReduceRule::BoolNotTrue,
                };
                let absurd = ProofStep::Rewrite {
                    eq_proof: Box::new(red),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(bt_not_true),
                    result_prop: bot(),
                };
                Some(ProofStep::NotIntro {
                    hyp_name: h,
                    prop: inner_p.clone(),
                    proof_of_false: Box::new(absurd),
                })
            }

            (
                VclTerm::If {
                    cond: t1,
                    then_branch: t2,
                    else_branch,
                    ..
                },
                VclProp::And(p1, p2),
            ) if is_bool_lit_term(else_branch, false) => {
                let ht = self.fresh_hyp("ba_t");
                let hf = self.fresh_hyp("ba_f");
                let p1_step = self.try_bool_true_to_prop(
                    ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                    t1,
                    p1,
                )?;
                let if_true = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(ht.clone())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(proof.clone()),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    }),
                };
                let red_t = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    },
                    to: (**t2).clone(),
                    rule: ReduceRule::IfTrue,
                };
                let bt2 = ProofStep::Rewrite {
                    eq_proof: Box::new(red_t),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(if_true),
                    result_prop: VclProp::BoolTrue((**t2).clone()),
                };
                let p2_step = self.try_bool_true_to_prop(bt2, t2, p2)?;
                let then_p = ProofStep::AndIntro(Box::new(p1_step), Box::new(p2_step));

                let if_false = ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(proof),
                    result_prop: VclProp::BoolTrue(VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    }),
                };
                let red_f = ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: t2.clone(),
                        else_branch: else_branch.clone(),
                        origin: None,
                    },
                    to: VclTerm::bool_lit(false),
                    rule: ReduceRule::IfFalse,
                };
                let absurd = ProofStep::Rewrite {
                    eq_proof: Box::new(red_f),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(if_false),
                    result_prop: bot(),
                };
                let else_p = ProofStep::Contradiction {
                    hyp_a: Box::new(absurd),
                    hyp_b: Box::new(ProofStep::BoolTrueIntro(Box::new(ProofStep::Refl(
                        VclTerm::bool_lit(true),
                    )))),
                    target: prop.clone(),
                };

                Some(ProofStep::CaseSplit {
                    cond: (**t1).clone(),
                    true_hyp: ht,
                    then_proof: Box::new(then_p),
                    false_hyp: hf,
                    else_proof: Box::new(else_p),
                })
            }

            (
                VclTerm::If {
                    cond: t1,
                    then_branch,
                    else_branch: t2,
                    ..
                },
                VclProp::Implies(ant, p2),
            ) if is_bool_lit_term(then_branch, true) => {
                if let VclProp::Not(p1) = ant.as_ref() {
                    let hn1 = self.fresh_hyp("bo_n1");
                    let ht = self.fresh_hyp("bo_t");
                    let hf = self.fresh_hyp("bo_f");
                    let p1_from_ht = self.try_bool_true_to_prop(
                        ProofStep::BoolTrueIntro(Box::new(ProofStep::Assume(ht.clone()))),
                        t1,
                        p1,
                    )?;
                    let then_p = ProofStep::Contradiction {
                        hyp_a: Box::new(p1_from_ht),
                        hyp_b: Box::new(ProofStep::Assume(hn1.clone())),
                        target: (**p2).clone(),
                    };
                    let if_false = ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume(hf.clone())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(proof),
                        result_prop: VclProp::BoolTrue(VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        }),
                    };
                    let red_f = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: (**t2).clone(),
                        rule: ReduceRule::IfFalse,
                    };
                    let bt2 = ProofStep::Rewrite {
                        eq_proof: Box::new(red_f),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(if_false),
                        result_prop: VclProp::BoolTrue((**t2).clone()),
                    };
                    let else_p = self.try_bool_true_to_prop(bt2, t2, p2)?;
                    return Some(ProofStep::ImplIntro {
                        hyp_name: hn1,
                        antecedent: (**ant).clone(),
                        body: Box::new(ProofStep::CaseSplit {
                            cond: (**t1).clone(),
                            true_hyp: ht,
                            then_proof: Box::new(then_p),
                            false_hyp: hf,
                            else_proof: Box::new(else_p),
                        }),
                    });
                }

                if let VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: inner_t1,
                    ..
                } = t1.as_ref()
                {
                    let h1 = self.fresh_hyp("bi_1");
                    let bt1 =
                        self.try_prop_to_bool_true(ProofStep::Assume(h1.clone()), ant, inner_t1)?;
                    let eq_t1_true = ProofStep::BoolTrueElim(Box::new(bt1));
                    let not_true = ProofStep::StepReduce {
                        from: VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(VclTerm::bool_lit(true)),
                            origin: None,
                        },
                        to: VclTerm::bool_lit(false),
                        rule: ReduceRule::BoolNotTrue,
                    };
                    let neg_t1_false = ProofStep::Rewrite {
                        eq_proof: Box::new(eq_t1_true),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(not_true),
                        result_prop: VclProp::Eq((**t1).clone(), VclTerm::bool_lit(false)),
                    };
                    let if_false = ProofStep::Rewrite {
                        eq_proof: Box::new(neg_t1_false),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(proof),
                        result_prop: VclProp::BoolTrue(VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        }),
                    };
                    let red_f = ProofStep::StepReduce {
                        from: VclTerm::If {
                            cond: Box::new(VclTerm::bool_lit(false)),
                            then_branch: then_branch.clone(),
                            else_branch: t2.clone(),
                            origin: None,
                        },
                        to: (**t2).clone(),
                        rule: ReduceRule::IfFalse,
                    };
                    let bt2 = ProofStep::Rewrite {
                        eq_proof: Box::new(red_f),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(if_false),
                        result_prop: VclProp::BoolTrue((**t2).clone()),
                    };
                    let p2_step = self.try_bool_true_to_prop(bt2, t2, p2)?;
                    return Some(ProofStep::ImplIntro {
                        hyp_name: h1,
                        antecedent: (**ant).clone(),
                        body: Box::new(p2_step),
                    });
                }

                None
            }

            _ => None,
        }
    }

    /// Attempt to derive `target` from `proof: source` using only sound kernel steps
    /// (alpha-equivalence, Prop <-> BoolTrue(VclTerm) bridging, `LetBeta`, symmetry of `Eq`,
    /// `Not` contravariance, and conjunction projection).
    fn try_derive_from_hyp(
        &mut self,
        proof: ProofStep,
        source: &VclProp,
        target: &VclProp,
    ) -> Option<ProofStep> {
        if props_alpha_eq(source, target) {
            return Some(proof);
        }

        if let VclProp::BoolTrue(t) = source
            && let Some(step) = self.try_bool_true_to_prop(proof.clone(), t, target)
        {
            return Some(step);
        }
        if let VclProp::BoolTrue(t) = target
            && let Some(step) = self.try_prop_to_bool_true(proof.clone(), source, t)
        {
            return Some(step);
        }

        if let (VclProp::Eq(a1, b1), VclProp::Eq(a2, b2)) = (source, target)
            && terms_alpha_eq(a1, b2)
            && terms_alpha_eq(b1, a2)
        {
            return Some(ProofStep::Sym(Box::new(proof)));
        }

        if let (VclProp::Not(s_in), VclProp::Not(t_in)) = (source, target) {
            let h = self.fresh_hyp("br_neg");
            if let Some(bridged) =
                self.try_derive_from_hyp(ProofStep::Assume(h.clone()), t_in, s_in)
            {
                return Some(ProofStep::NotIntro {
                    hyp_name: h,
                    prop: t_in.clone(),
                    proof_of_false: Box::new(ProofStep::Contradiction {
                        hyp_a: Box::new(bridged),
                        hyp_b: Box::new(proof),
                        target: bot(),
                    }),
                });
            }
        }

        if let VclProp::And(a, b) = source {
            let h_src = self.fresh_hyp("br_src");
            if let Some(inner) = self.try_derive_from_hyp(
                ProofStep::AndElimLeft(Box::new(ProofStep::Assume(h_src.clone()))),
                a,
                target,
            ) {
                return Some(ProofStep::Cut {
                    name: h_src,
                    prop: source.clone(),
                    proof: Box::new(proof),
                    cont: Box::new(inner),
                });
            }
            if let Some(inner) = self.try_derive_from_hyp(
                ProofStep::AndElimRight(Box::new(ProofStep::Assume(h_src.clone()))),
                b,
                target,
            ) {
                return Some(ProofStep::Cut {
                    name: h_src,
                    prop: source.clone(),
                    proof: Box::new(proof),
                    cont: Box::new(inner),
                });
            }
        }

        // If source is short-circuit `If(a, b, false)`, Cut to `And(BoolTrue(a), BoolTrue(b))`
        // so downstream derivations reuse a single shallow `Assume` (O(1) stack depth).
        if let VclProp::BoolTrue(VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        }) = source
            && is_bool_lit_term(else_branch, false)
        {
            let as_and = VclProp::And(
                Box::new(VclProp::BoolTrue((**cond).clone())),
                Box::new(VclProp::BoolTrue((**then_branch).clone())),
            );
            if let Some(and_proof) = self.try_bool_true_to_prop(
                proof.clone(),
                &VclTerm::If {
                    cond: cond.clone(),
                    then_branch: then_branch.clone(),
                    else_branch: else_branch.clone(),
                    origin: None,
                },
                &as_and,
            ) {
                let h_and = self.fresh_hyp("br_and");
                if let Some(cont) =
                    self.try_derive_from_hyp(ProofStep::Assume(h_and.clone()), &as_and, target)
                {
                    return Some(ProofStep::Cut {
                        name: h_and,
                        prop: as_and,
                        proof: Box::new(and_proof),
                        cont: Box::new(cont),
                    });
                }
            }
        }

        if let VclProp::And(t1, t2) = target {
            let h_src = self.fresh_hyp("br_and_src");
            let h_t1 = self.fresh_hyp("br_t1");
            let h_t2 = self.fresh_hyp("br_t2");
            if let Some(p1) = self.try_derive_from_hyp(ProofStep::Assume(h_src.clone()), source, t1)
                && let Some(p2) =
                    self.try_derive_from_hyp(ProofStep::Assume(h_src.clone()), source, t2)
            {
                return Some(wrap_cuts(
                    vec![
                        (h_src, source.clone(), proof),
                        (h_t1.clone(), (**t1).clone(), p1),
                        (h_t2.clone(), (**t2).clone(), p2),
                    ],
                    ProofStep::AndIntro(
                        Box::new(ProofStep::Assume(h_t1)),
                        Box::new(ProofStep::Assume(h_t2)),
                    ),
                ));
            }
        }

        None
    }
}

// =============================================================================
// Helper Functions
// =============================================================================

fn bot() -> VclProp {
    VclProp::BoolTrue(VclTerm::bool_lit(false))
}

fn wrap_cuts(cuts: Vec<CutBinding>, mut body: ProofStep) -> ProofStep {
    for (name, prop, proof) in cuts.into_iter().rev() {
        body = ProofStep::Cut {
            name,
            prop,
            proof: Box::new(proof),
            cont: Box::new(body),
        };
    }
    body
}

fn enc_clause(lits: &[VclProp]) -> VclProp {
    let mut prop = bot();
    for lit in lits.iter().rev() {
        prop = VclProp::Implies(
            Box::new(VclProp::Not(Box::new(lit.clone()))),
            Box::new(prop),
        );
    }
    prop
}

fn apply_clause(mut clause_step: ProofStep, neg_lit_proofs: Vec<ProofStep>) -> ProofStep {
    for arg in neg_lit_proofs {
        clause_step = ProofStep::ModusPonens {
            imp: Box::new(clause_step),
            ant: Box::new(arg),
        };
    }
    clause_step
}

fn invalid_step(step_id: &str, msg: impl Into<String>) -> AletheError {
    AletheError::InvalidStep {
        step_id: step_id.to_string(),
        message: msg.into(),
    }
}

fn assume_clause_lit(
    hyps: &[String],
    lits: &[VclProp],
    lit: &VclProp,
) -> Result<ProofStep, AletheError> {
    let pos = lits
        .iter()
        .position(|candidate| props_alpha_eq(candidate, lit))
        .ok_or_else(|| {
            invalid_step(
                "<clause-encoding>",
                "reconstructed clause literal is missing from the encoded hypothesis list",
            )
        })?;
    let hyp = hyps.get(pos).ok_or_else(|| {
        invalid_step(
            "<clause-encoding>",
            "clause hypothesis index is out of range",
        )
    })?;
    Ok(ProofStep::Assume(hyp.clone()))
}

fn expect_no_premises(
    step_id: &str,
    rule: &str,
    premises: &[DerivedStep],
) -> Result<(), AletheError> {
    if !premises.is_empty() {
        return Err(invalid_step(
            step_id,
            format!("`{rule}` takes 0 premises, got {}", premises.len()),
        ));
    }
    Ok(())
}

fn expect_one_premise<'a>(
    step_id: &str,
    rule: &str,
    premises: &'a [DerivedStep],
) -> Result<&'a DerivedStep, AletheError> {
    if premises.len() != 1 {
        return Err(invalid_step(
            step_id,
            format!("`{rule}` expects 1 premise, got {}", premises.len()),
        ));
    }
    Ok(&premises[0])
}

fn find_matching_anchor_close(
    commands: &[AletheCommand],
    open_idx: usize,
    target_step_id: &str,
) -> Result<usize, AletheError> {
    let mut depth = 0usize;
    for (i, cmd) in commands.iter().enumerate().skip(open_idx + 1) {
        match cmd {
            AletheCommand::Anchor { .. } => depth += 1,
            AletheCommand::Step { id, .. } => {
                if depth == 0 && id == target_step_id {
                    return Ok(i);
                }
                if depth > 0 {
                    // Check if this step closes a nested anchor by scanning stack?
                    // Parser already verified strict anchor nesting, so matching step IDs are unique.
                    // Decrement depth only if `id` matches a nested anchor opened after `open_idx`.
                    let closes_nested = commands[open_idx + 1..i].iter().any(
                        |c| matches!(c, AletheCommand::Anchor { step_id, .. } if step_id == id),
                    );
                    if closes_nested {
                        depth -= 1;
                    }
                }
            }
            _ => {}
        }
    }
    Err(invalid_step(
        target_step_id,
        "unclosed anchor has no matching closing step",
    ))
}

fn select_indexed_arg(
    step_id: &str,
    rule: &str,
    items: &[VclProp],
    target: &VclProp,
    args: &[SExpr],
) -> Result<usize, AletheError> {
    if args.is_empty() {
        return items
            .iter()
            .position(|it| props_alpha_eq(it, target))
            .ok_or_else(|| {
                invalid_step(
                    step_id,
                    format!("`{rule}` target formula is not among the compound operands"),
                )
            });
    }
    if args.len() != 1 {
        return Err(invalid_step(
            step_id,
            format!("`{rule}` expects at most 1 index argument"),
        ));
    }
    let idx = match &args[0] {
        SExpr::Numeral(n) if !n.is_negative() => n.to_usize(),
        _ => None,
    }
    .ok_or_else(|| {
        invalid_step(
            step_id,
            format!("`{rule}` index argument must be a non-negative integer"),
        )
    })?;
    let item = items.get(idx).ok_or_else(|| {
        invalid_step(
            step_id,
            format!(
                "`{rule}` index {idx} out of bounds for {} operands",
                items.len()
            ),
        )
    })?;
    if !props_alpha_eq(item, target) {
        return Err(invalid_step(
            step_id,
            format!("`{rule}` operand at index {idx} does not match conclusion"),
        ));
    }
    Ok(idx)
}

fn project_and_conjunct(mut step: ProofStep, total: usize, idx: usize) -> ProofStep {
    if total <= 1 {
        return step;
    }
    for _ in 0..idx {
        step = ProofStep::AndElimRight(Box::new(step));
    }
    if idx + 1 < total {
        step = ProofStep::AndElimLeft(Box::new(step));
    }
    step
}

fn build_and_proof(proofs: &[ProofStep]) -> ProofStep {
    match proofs {
        [] => ProofStep::BoolTrueIntro(Box::new(ProofStep::Refl(VclTerm::bool_lit(true)))),
        [only] => only.clone(),
        [first, rest @ ..] => {
            ProofStep::AndIntro(Box::new(first.clone()), Box::new(build_and_proof(rest)))
        }
    }
}

fn unwrap_raw_not(expr: &SExpr) -> Option<&SExpr> {
    let items = expr.as_list()?;
    if items.len() == 2 && items[0].as_symbol() == Some("not") {
        Some(&items[1])
    } else {
        None
    }
}

fn unwrap_raw_eq(expr: &SExpr) -> Option<(&SExpr, &SExpr)> {
    let items = expr.as_list()?;
    if items.len() == 3 && items[0].as_symbol() == Some("=") {
        Some((&items[1], &items[2]))
    } else {
        None
    }
}

fn unwrap_raw_ite(expr: &SExpr) -> Option<(&SExpr, &SExpr, &SExpr)> {
    let items = expr.as_list()?;
    if items.len() == 4 && items[0].as_symbol() == Some("ite") {
        Some((&items[1], &items[2], &items[3]))
    } else {
        None
    }
}

fn is_bool_lit_term(term: &VclTerm, expected: bool) -> bool {
    matches!(
        term,
        VclTerm::Lit {
            value: VclValue::Bool(b),
            ..
        } if *b == expected
    )
}

fn contains_prop(list: &[VclProp], target: &VclProp) -> bool {
    list.iter().any(|p| props_alpha_eq(p, target))
}

fn dedup_props(list: &[VclProp]) -> Vec<VclProp> {
    let mut out = Vec::with_capacity(list.len());
    for p in list {
        if !contains_prop(&out, p) {
            out.push(p.clone());
        }
    }
    out
}

fn find_complementary_pivot(
    acc: &[VclProp],
    rhs: &[VclProp],
    final_goal: &[VclProp],
) -> Option<(VclProp, bool)> {
    let mut candidates: Vec<(VclProp, bool)> = Vec::new();
    for la in acc {
        for lb in rhs {
            if let VclProp::Not(inner) = lb
                && props_alpha_eq(la, inner)
            {
                candidates.push((la.clone(), true));
            } else if let VclProp::Not(inner) = la
                && props_alpha_eq(inner, lb)
            {
                candidates.push((lb.clone(), false));
            }
        }
    }
    if candidates.is_empty() {
        return None;
    }
    // Prefer a pivot that does not appear in the target conclusion clause.
    if let Some(best) = candidates.iter().find(|(p, _)| {
        let np = VclProp::Not(Box::new(p.clone()));
        !contains_prop(final_goal, p) && !contains_prop(final_goal, &np)
    }) {
        return Some(best.clone());
    }
    Some(candidates[0].clone())
}

struct ResLink {
    prev_lits: Vec<VclProp>,
    rhs_hyp: String,
    rhs_lits: Vec<VclProp>,
    pivot: VclProp,
    acc_is_pos: bool,
    out_lits: Vec<VclProp>,
}

#[allow(clippy::too_many_arguments)]
fn build_binary_resolution_step(
    pgen: &mut ProofGen,
    a_hyp: &str,
    a_lits: &[VclProp],
    b_hyp: &str,
    b_lits: &[VclProp],
    pivot: &VclProp,
    a_has_pos: bool,
    out_lits: &[VclProp],
) -> Result<ProofStep, AletheError> {
    let (pos_hyp, pos_lits, neg_hyp, neg_lits) = if a_has_pos {
        (a_hyp, a_lits, b_hyp, b_lits)
    } else {
        (b_hyp, b_lits, a_hyp, a_lits)
    };
    let not_pivot = VclProp::Not(Box::new(pivot.clone()));

    pgen.wrap_clause_intros(out_lits, |pgen, hyps| {
        // Under `h_np: Not(pivot)`, every literal in `pos_lits` is negated -> `bot()`.
        // Thus `NotIntro` proves `Not(Not(pivot))`.
        let h_np = pgen.fresh_hyp("piv_np");
        let pos_args: Vec<ProofStep> = pos_lits
            .iter()
            .map(|l| {
                if props_alpha_eq(l, pivot) {
                    Ok(ProofStep::Assume(h_np.clone()))
                } else {
                    assume_clause_lit(hyps, out_lits, l)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let nnp_proof = ProofStep::NotIntro {
            hyp_name: h_np,
            prop: Box::new(not_pivot.clone()),
            proof_of_false: Box::new(apply_clause(
                ProofStep::Assume(pos_hyp.to_string()),
                pos_args,
            )),
        };

        // Cut `h_nnp: Not(Not(pivot))` once so multiple occurrences of `Not(pivot)` in `neg_lits`
        // share the proof in O(1) AST size.
        let h_nnp = pgen.fresh_hyp("piv_nnp");
        let neg_args: Vec<ProofStep> = neg_lits
            .iter()
            .map(|l| {
                if props_alpha_eq(l, &not_pivot) {
                    Ok(ProofStep::Assume(h_nnp.clone()))
                } else {
                    assume_clause_lit(hyps, out_lits, l)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;

        Ok(ProofStep::Cut {
            name: h_nnp,
            prop: VclProp::Not(Box::new(not_pivot.clone())),
            proof: Box::new(nnp_proof),
            cont: Box::new(apply_clause(
                ProofStep::Assume(neg_hyp.to_string()),
                neg_args,
            )),
        })
    })
}

fn chain_equalities(
    step_id: &str,
    mut eqs: Vec<(VclTerm, VclTerm, ProofStep)>,
    goal_l: &VclTerm,
    goal_r: &VclTerm,
) -> Result<ProofStep, AletheError> {
    if eqs.is_empty() {
        return Err(invalid_step(step_id, "transitivity chain cannot be empty"));
    }

    // Try direct left-to-right chain first (standard Alethe 2.0 order, supporting `Sym` orientation per edge).
    if let Some(step) = try_chain_ordered(&eqs, goal_l, goal_r) {
        return Ok(step);
    }

    // Also allow greedy reorder matching `goal_l -> ... -> goal_r` for unordered `eq_transitive` premises.
    let mut cur_term = goal_l.clone();
    let mut cur_proof: Option<ProofStep> = None;
    while !eqs.is_empty() {
        let found = eqs
            .iter()
            .position(|(l, r, _)| terms_alpha_eq(l, &cur_term) || terms_alpha_eq(r, &cur_term));
        let Some(pos) = found else {
            return Err(invalid_step(
                step_id,
                "equality transitivity premises do not connect LHS to RHS",
            ));
        };
        let (l, r, s) = eqs.remove(pos);
        let (next_term, oriented) = if terms_alpha_eq(&l, &cur_term) {
            (r, s)
        } else {
            (l, ProofStep::Sym(Box::new(s)))
        };
        cur_proof = Some(match cur_proof {
            None => oriented,
            Some(prev) => ProofStep::Trans(Box::new(prev), Box::new(oriented)),
        });
        cur_term = next_term;
    }

    if let Some(proof) = cur_proof
        && terms_alpha_eq(&cur_term, goal_r)
    {
        return Ok(proof);
    }
    Err(invalid_step(
        step_id,
        "equality transitivity chain endpoints do not match conclusion",
    ))
}

fn try_chain_ordered(
    eqs: &[(VclTerm, VclTerm, ProofStep)],
    goal_l: &VclTerm,
    goal_r: &VclTerm,
) -> Option<ProofStep> {
    let mut cur_term = goal_l.clone();
    let mut cur_proof: Option<ProofStep> = None;
    for (l, r, s) in eqs {
        let (next_term, oriented) = if terms_alpha_eq(l, &cur_term) {
            (r.clone(), s.clone())
        } else if terms_alpha_eq(r, &cur_term) {
            (l.clone(), ProofStep::Sym(Box::new(s.clone())))
        } else {
            return None;
        };
        cur_proof = Some(match cur_proof {
            None => oriented,
            Some(prev) => ProofStep::Trans(Box::new(prev), Box::new(oriented)),
        });
        cur_term = next_term;
    }
    if terms_alpha_eq(&cur_term, goal_r) {
        cur_proof
    } else {
        None
    }
}

fn build_cong_proof(
    step_id: &str,
    lhs: &VclTerm,
    rhs: &VclTerm,
    avail: &[(VclTerm, VclTerm, ProofStep)],
    term_env: &mut TermEnv<'_>,
) -> Result<ProofStep, AletheError> {
    if terms_alpha_eq(lhs, rhs) {
        return Ok(ProofStep::Refl(lhs.clone()));
    }
    let placeholders: Vec<(VclTerm, VclTerm, usize)> = avail
        .iter()
        .enumerate()
        .map(|(i, (a, b, _))| (a.clone(), b.clone(), i))
        .collect();
    let mut hole_vars = Vec::new();
    let (template, used_holes) =
        build_cong_template_indices(step_id, lhs, rhs, &placeholders, term_env, &mut hole_vars)?;
    if used_holes.is_empty() {
        return Ok(ProofStep::Refl(lhs.clone()));
    }
    let holes = used_holes
        .into_iter()
        .map(|(vid, idx, flip)| {
            let base = avail[idx].2.clone();
            let s = if flip {
                ProofStep::Sym(Box::new(base))
            } else {
                base
            };
            (vid, s)
        })
        .collect();
    Ok(ProofStep::Cong { template, holes })
}

#[allow(clippy::type_complexity)]
fn build_cong_template_indices(
    step_id: &str,
    lhs: &VclTerm,
    rhs: &VclTerm,
    avail: &[(VclTerm, VclTerm, usize)],
    term_env: &mut TermEnv<'_>,
    holes_out: &mut Vec<(VarId, usize, bool)>,
) -> Result<(VclTerm, Vec<(VarId, usize, bool)>), AletheError> {
    let tmpl = build_cong_rec(step_id, lhs, rhs, avail, term_env, holes_out)?;
    Ok((tmpl, holes_out.clone()))
}

fn build_cong_rec(
    step_id: &str,
    lhs: &VclTerm,
    rhs: &VclTerm,
    avail: &[(VclTerm, VclTerm, usize)],
    term_env: &mut TermEnv<'_>,
    holes_out: &mut Vec<(VarId, usize, bool)>,
) -> Result<VclTerm, AletheError> {
    if terms_alpha_eq(lhs, rhs) {
        return Ok(lhs.clone());
    }
    for (a, b, idx) in avail {
        if terms_alpha_eq(lhs, a) && terms_alpha_eq(rhs, b) {
            let v = term_env.alloc_fresh_var()?;
            holes_out.push((v, *idx, false));
            return Ok(VclTerm::var(v));
        }
        if terms_alpha_eq(lhs, b) && terms_alpha_eq(rhs, a) {
            let v = term_env.alloc_fresh_var()?;
            holes_out.push((v, *idx, true));
            return Ok(VclTerm::var(v));
        }
    }

    match (lhs, rhs) {
        (
            VclTerm::Unary {
                op: o1, expr: e1, ..
            },
            VclTerm::Unary {
                op: o2, expr: e2, ..
            },
        ) if o1 == o2 => Ok(VclTerm::Unary {
            op: *o1,
            expr: Box::new(build_cong_rec(step_id, e1, e2, avail, term_env, holes_out)?),
            origin: None,
        }),
        (
            VclTerm::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
                ..
            },
            VclTerm::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
                ..
            },
        ) if o1 == o2 => Ok(VclTerm::Binary {
            op: *o1,
            lhs: Box::new(build_cong_rec(step_id, l1, l2, avail, term_env, holes_out)?),
            rhs: Box::new(build_cong_rec(step_id, r1, r2, avail, term_env, holes_out)?),
            origin: None,
        }),
        (
            VclTerm::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
                ..
            },
            VclTerm::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
                ..
            },
        ) => Ok(VclTerm::If {
            cond: Box::new(build_cong_rec(step_id, c1, c2, avail, term_env, holes_out)?),
            then_branch: Box::new(build_cong_rec(step_id, t1, t2, avail, term_env, holes_out)?),
            else_branch: Box::new(build_cong_rec(step_id, e1, e2, avail, term_env, holes_out)?),
            origin: None,
        }),
        (
            VclTerm::Call {
                callee: c1,
                args: a1,
                ..
            },
            VclTerm::Call {
                callee: c2,
                args: a2,
                ..
            },
        ) if c1 == c2 && a1.len() == a2.len() => {
            let mut new_args = Vec::with_capacity(a1.len());
            for (x, y) in a1.iter().zip(a2) {
                new_args.push(build_cong_rec(step_id, x, y, avail, term_env, holes_out)?);
            }
            Ok(VclTerm::Call {
                callee: *c1,
                args: new_args,
                origin: None,
            })
        }
        (VclTerm::TupleLit { items: i1, .. }, VclTerm::TupleLit { items: i2, .. })
            if i1.len() == i2.len() =>
        {
            let mut new_items = Vec::with_capacity(i1.len());
            for (x, y) in i1.iter().zip(i2) {
                new_items.push(build_cong_rec(step_id, x, y, avail, term_env, holes_out)?);
            }
            Ok(VclTerm::TupleLit {
                items: new_items,
                origin: None,
            })
        }
        (
            VclTerm::TupleProj {
                tuple: t1,
                index: idx1,
                ..
            },
            VclTerm::TupleProj {
                tuple: t2,
                index: idx2,
                ..
            },
        ) if idx1 == idx2 => Ok(VclTerm::TupleProj {
            tuple: Box::new(build_cong_rec(step_id, t1, t2, avail, term_env, holes_out)?),
            index: *idx1,
            origin: None,
        }),
        (
            VclTerm::StructLit {
                id: id1,
                fields: f1,
                ..
            },
            VclTerm::StructLit {
                id: id2,
                fields: f2,
                ..
            },
        ) if id1 == id2 && f1.len() == f2.len() => {
            let mut new_fields = Vec::with_capacity(f1.len());
            for (x, y) in f1.iter().zip(f2) {
                new_fields.push(build_cong_rec(step_id, x, y, avail, term_env, holes_out)?);
            }
            Ok(VclTerm::StructLit {
                id: *id1,
                fields: new_fields,
                origin: None,
            })
        }
        (
            VclTerm::FieldProj {
                base: b1,
                field_idx: f1,
                ..
            },
            VclTerm::FieldProj {
                base: b2,
                field_idx: f2,
                ..
            },
        ) if f1 == f2 => Ok(VclTerm::FieldProj {
            base: Box::new(build_cong_rec(step_id, b1, b2, avail, term_env, holes_out)?),
            field_idx: *f1,
            origin: None,
        }),
        (
            VclTerm::EnumLit {
                id: id1,
                variant_idx: v1,
                payload: Some(p1),
                ..
            },
            VclTerm::EnumLit {
                id: id2,
                variant_idx: v2,
                payload: Some(p2),
                ..
            },
        ) if id1 == id2 && v1 == v2 => Ok(VclTerm::EnumLit {
            id: *id1,
            variant_idx: *v1,
            payload: Some(Box::new(build_cong_rec(
                step_id, p1, p2, avail, term_env, holes_out,
            )?)),
            origin: None,
        }),
        (
            VclTerm::SomeLit {
                elem_ty: ty1,
                value: v1,
                ..
            },
            VclTerm::SomeLit {
                elem_ty: ty2,
                value: v2,
                ..
            },
        ) if ty1 == ty2 => Ok(VclTerm::SomeLit {
            elem_ty: ty1.clone(),
            value: Box::new(build_cong_rec(step_id, v1, v2, avail, term_env, holes_out)?),
            origin: None,
        }),
        (
            VclTerm::ListCons {
                head: h1, tail: t1, ..
            },
            VclTerm::ListCons {
                head: h2, tail: t2, ..
            },
        ) => Ok(VclTerm::ListCons {
            head: Box::new(build_cong_rec(step_id, h1, h2, avail, term_env, holes_out)?),
            tail: Box::new(build_cong_rec(step_id, t1, t2, avail, term_env, holes_out)?),
            origin: None,
        }),
        (VclTerm::Container { op: op1, .. }, VclTerm::Container { op: op2, .. }) => {
            let new_op = build_cong_container(step_id, op1, op2, avail, term_env, holes_out)?;
            Ok(VclTerm::Container {
                op: new_op,
                origin: None,
            })
        }
        (VclTerm::CheckedValue { expr: e1, .. }, VclTerm::CheckedValue { expr: e2, .. }) => {
            Ok(VclTerm::CheckedValue {
                expr: Box::new(build_cong_rec(step_id, e1, e2, avail, term_env, holes_out)?),
                origin: None,
            })
        }
        _ => Err(invalid_step(
            step_id,
            "congruence LHS and RHS do not match given equality premises",
        )),
    }
}

fn build_cong_container(
    step_id: &str,
    op1: &VclContainerOp,
    op2: &VclContainerOp,
    avail: &[(VclTerm, VclTerm, usize)],
    term_env: &mut TermEnv<'_>,
    holes_out: &mut Vec<(VarId, usize, bool)>,
) -> Result<VclContainerOp, AletheError> {
    match (op1, op2) {
        (VclContainerOp::ListLen { list: a }, VclContainerOp::ListLen { list: b }) => {
            Ok(VclContainerOp::ListLen {
                list: Box::new(build_cong_rec(step_id, a, b, avail, term_env, holes_out)?),
            })
        }
        (VclContainerOp::ListSumInt { list: a }, VclContainerOp::ListSumInt { list: b }) => {
            Ok(VclContainerOp::ListSumInt {
                list: Box::new(build_cong_rec(step_id, a, b, avail, term_env, holes_out)?),
            })
        }
        (VclContainerOp::MapLen { map: a }, VclContainerOp::MapLen { map: b }) => {
            Ok(VclContainerOp::MapLen {
                map: Box::new(build_cong_rec(step_id, a, b, avail, term_env, holes_out)?),
            })
        }
        (VclContainerOp::MapKeys { map: a }, VclContainerOp::MapKeys { map: b }) => {
            Ok(VclContainerOp::MapKeys {
                map: Box::new(build_cong_rec(step_id, a, b, avail, term_env, holes_out)?),
            })
        }
        (VclContainerOp::MapValues { map: a }, VclContainerOp::MapValues { map: b }) => {
            Ok(VclContainerOp::MapValues {
                map: Box::new(build_cong_rec(step_id, a, b, avail, term_env, holes_out)?),
            })
        }
        (
            VclContainerOp::ListConcat { lhs: a1, rhs: a2 },
            VclContainerOp::ListConcat { lhs: b1, rhs: b2 },
        ) => Ok(VclContainerOp::ListConcat {
            lhs: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            rhs: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::ListGet {
                list: a1,
                index: a2,
            },
            VclContainerOp::ListGet {
                list: b1,
                index: b2,
            },
        ) => Ok(VclContainerOp::ListGet {
            list: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            index: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::ListContains { list: a1, elem: a2 },
            VclContainerOp::ListContains { list: b1, elem: b2 },
        ) => Ok(VclContainerOp::ListContains {
            list: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            elem: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::ListPush { list: a1, elem: a2 },
            VclContainerOp::ListPush { list: b1, elem: b2 },
        ) => Ok(VclContainerOp::ListPush {
            list: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            elem: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::MapContains { map: a1, key: a2 },
            VclContainerOp::MapContains { map: b1, key: b2 },
        ) => Ok(VclContainerOp::MapContains {
            map: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            key: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::MapGet { map: a1, key: a2 },
            VclContainerOp::MapGet { map: b1, key: b2 },
        ) => Ok(VclContainerOp::MapGet {
            map: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            key: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
        (
            VclContainerOp::MapRemove { map: a1, key: a2 },
            VclContainerOp::MapRemove { map: b1, key: b2 },
        ) => Ok(VclContainerOp::MapRemove {
            map: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            key: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
        }),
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
        ) => Ok(VclContainerOp::MapSet {
            map: Box::new(build_cong_rec(step_id, a1, b1, avail, term_env, holes_out)?),
            key: Box::new(build_cong_rec(step_id, a2, b2, avail, term_env, holes_out)?),
            val: Box::new(build_cong_rec(step_id, a3, b3, avail, term_env, holes_out)?),
        }),
        _ => Err(invalid_step(
            step_id,
            "congruence container operations do not match",
        )),
    }
}

fn effective_negated_lit(lit: &VclProp) -> VclProp {
    match lit {
        VclProp::Not(inner) => (**inner).clone(),
        other => VclProp::Not(Box::new(other.clone())),
    }
}

fn is_inequality_prop(prop: &VclProp) -> bool {
    let mut cur = prop;
    while let VclProp::Not(inner) = cur {
        cur = inner;
    }
    match cur {
        VclProp::BoolTrue(t) => {
            let mut inner_t = t;
            while let VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr,
                ..
            } = inner_t
            {
                inner_t = expr;
            }
            matches!(
                inner_t,
                VclTerm::Binary {
                    op: VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                    ..
                }
            )
        }
        _ => false,
    }
}

fn extract_le_pair(prop: &VclProp) -> Option<(VclTerm, VclTerm)> {
    let (mut term, mut truth) = match prop {
        VclProp::BoolTrue(t) => (t.clone(), true),
        VclProp::Not(inner) => match inner.as_ref() {
            VclProp::BoolTrue(t) => (t.clone(), false),
            _ => return None,
        },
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
    let VclTerm::Binary { op, lhs, rhs, .. } = term else {
        return None;
    };
    match (op, truth) {
        (VclBinOp::Le, true) | (VclBinOp::Gt, false) => Some((*lhs, *rhs)),
        (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => Some((*rhs, *lhs)),
        _ => None,
    }
}

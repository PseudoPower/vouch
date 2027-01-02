use std::collections::{BTreeMap, BTreeSet};

use vouch_kernel::{
    AdmittedEnv, DefId, EnumId, LemmaDecl, MatchSplitArm, ProofModule, ProofObligation, ProofStep,
    ReduceRule, RewriteDir, StructId, TheoremDecl, VarId, VclBinOp, VclContainerOp, VclDef,
    VclEnumDecl, VclMatchArm, VclPattern, VclProp, VclStructDecl, VclTerm, VclType, VclUnaryOp,
    VclValue, close_theorem_prop, props_alpha_eq, terms_alpha_eq, try_subst_prop,
    try_subst_prop_many, try_subst_term, try_subst_term_many,
};
use vouch_lower::LoweredEnv;
use vouch_sir::SirModule;

use crate::VpfError;
use crate::ast::*;
use crate::lia::{canonical_term_key, synthesize_lia_weights, unwrap_bool_prop};
use crate::parser::parse_vpf;

pub fn compile_module_with_obligations(
    vpf_src: &str,
    _module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
) -> Result<(String, ProofModule), VpfError> {
    let ast = parse_vpf(vpf_src)?;
    let mut ctx = CompileCtx::new(lowered, admitted, obligations, &ast.target_name)?;

    // 1. Register type aliases in declaration order
    for alias in &ast.type_aliases {
        let ty = ctx.resolve_type(&alias.ty)?;
        if ctx.type_aliases.insert(alias.name.clone(), ty).is_some() {
            return Err(VpfError::at(
                format!("duplicate type alias '{}'", alias.name),
                alias.pos.line,
                alias.pos.column,
            ));
        }
    }

    // 2. Compile helper definitions in declaration order
    let mut helper_defs = Vec::with_capacity(ast.helper_defs.len());
    for hdecl in &ast.helper_defs {
        let def = ctx.compile_helper_def(hdecl)?;
        ctx.defs_by_name.insert(def.name.clone(), def.id);
        ctx.defs_by_id.insert(def.id, def.clone());
        helper_defs.push(def);
    }

    // 3. Pre-register all lemma signatures (so forward/cyclic `use_lemma` compiles through to
    //    `ProofStep::UseLemma` and is independently caught and rejected by `vouch-kernel`!).
    let mut lemma_compiled_headers = Vec::with_capacity(ast.lemmas.len());
    for lemma in &ast.lemmas {
        if ctx.lemma_sigs.contains_key(&lemma.name) {
            return Err(VpfError::at(
                format!("duplicate lemma '{}'", lemma.name),
                lemma.pos.line,
                lemma.pos.column,
            ));
        }
        let mut scope = BTreeMap::new();
        let mut names = BTreeMap::new();
        let mut params = Vec::with_capacity(lemma.params.len());
        for (pname, pty_ast) in &lemma.params {
            let ty = ctx.resolve_type(pty_ast)?;
            let vid = ctx.fresh_var()?;
            if names.insert(pname.clone(), vid).is_some() {
                return Err(VpfError::at(
                    format!("duplicate parameter '{pname}' in lemma '{}'", lemma.name),
                    lemma.pos.line,
                    lemma.pos.column,
                ));
            }
            scope.insert(vid, ty.clone());
            params.push((vid, pname.clone(), ty));
        }
        let statement = ctx.compile_prop(&lemma.statement, &scope, &names)?;
        ctx.lemma_sigs.insert(
            lemma.name.clone(),
            LemmaSig {
                params: params.clone(),
                statement: statement.clone(),
            },
        );
        lemma_compiled_headers.push((params, scope, names, statement));
    }

    // 4. Compile lemma proofs
    let mut lemmas = Vec::with_capacity(ast.lemmas.len());
    for (lemma, (params, scope, names, statement)) in ast.lemmas.iter().zip(lemma_compiled_headers)
    {
        let state = ProofState {
            scope,
            names,
            hyps: BTreeMap::new(),
            goal: statement.clone(),
        };
        let proof = ctx.compile_tactic_block(&lemma.tactics, &state, lemma.pos)?;
        lemmas.push(LemmaDecl {
            name: lemma.name.clone(),
            params,
            statement,
            proof,
        });
    }

    // 5. Compile theorems
    let default_target_def = lowered.target_def;
    let precomputed_digests = vouch_kernel::compute_vcl_env_digests(&lowered.env)
        .ok()
        .map(|(m, _)| m);
    let mut theorems = Vec::with_capacity(ast.theorems.len());
    for thm in &ast.theorems {
        let mut scope = BTreeMap::new();
        let mut names = BTreeMap::new();
        let mut params = Vec::with_capacity(thm.params.len());
        for (pname, pty_ast) in &thm.params {
            let ty = ctx.resolve_type(pty_ast)?;
            let vid = ctx.fresh_var()?;
            if names.insert(pname.clone(), vid).is_some() {
                return Err(VpfError::at(
                    format!("duplicate parameter '{pname}' in theorem '{}'", thm.name),
                    thm.pos.line,
                    thm.pos.column,
                ));
            }
            scope.insert(vid, ty.clone());
            params.push((vid, pname.clone(), ty));
        }
        let statement = ctx.compile_prop(&thm.statement, &scope, &names)?;
        let closed_script_stmt = close_theorem_prop(&params, &statement);

        let all_id_matches: Vec<&ProofObligation> = obligations
            .iter()
            .filter(|ob| {
                ob.id.theorem_key() == thm.theorem_id || ob.id.display_id() == thm.theorem_id
            })
            .collect();
        let thm_target_def = if all_id_matches.len() == 1 {
            all_id_matches[0].target_def
        } else if all_id_matches
            .iter()
            .any(|ob| ob.target_def == default_target_def)
        {
            default_target_def
        } else if let Some((fn_name, _)) = thm.theorem_id.split_once("::checked::")
            && let Some(&did) = ctx.defs_by_name.get(fn_name)
        {
            did
        } else if let Some(rest) = thm.theorem_id.strip_prefix("checked:")
            && let Some((fn_name, _)) = rest.split_once('/')
            && let Some(&did) = ctx.defs_by_name.get(fn_name)
        {
            did
        } else {
            default_target_def
        };

        let target_digest = admitted
            .get(thm_target_def)
            .map(|a| a.digest.clone())
            .or_else(|| {
                precomputed_digests
                    .as_ref()
                    .and_then(|m| m.get(&thm_target_def).cloned())
            });

        // If `thm.theorem_id` targets a unique source obligation whose goal has
        // contract/law/fn preconditions `P_1 ==> ... ==> Q` and the script proves the exact
        // consequent `Q` (with matching parameter order and types), introduce `P_i` via
        // kernel `ImplIntro` so the kernel replays every step to derive exact `ob.goal`.
        let matched_obs: Vec<&ProofObligation> = obligations
            .iter()
            .filter(|ob| {
                ob.target_def == thm_target_def
                    && (ob.id.theorem_key() == thm.theorem_id
                        || ob.id.display_id() == thm.theorem_id)
            })
            .collect();

        let (final_statement, final_proof) = if matched_obs.len() == 1
            && !props_alpha_eq(&closed_script_stmt, &matched_obs[0].goal)
            && let Some(inst_preconds) = match_unconditional_obligation_consequent(
                &params,
                &statement,
                &matched_obs[0].goal,
            )? {
            let mut hyps = BTreeMap::new();
            for (idx, pre) in inst_preconds.iter().enumerate() {
                hyps.insert(format!("__vpf_ob_pre_{idx}"), pre.clone());
            }
            let state = ProofState {
                scope,
                names,
                hyps,
                goal: statement.clone(),
            };
            let mut wrapped_proof = ctx.compile_tactic_block(&thm.tactics, &state, thm.pos)?;
            let mut wrapped_stmt = statement;
            for (idx, pre) in inst_preconds.into_iter().enumerate().rev() {
                wrapped_proof = ProofStep::ImplIntro {
                    hyp_name: format!("__vpf_ob_pre_{idx}"),
                    antecedent: pre.clone(),
                    body: Box::new(wrapped_proof),
                };
                wrapped_stmt = VclProp::Implies(Box::new(pre), Box::new(wrapped_stmt));
            }
            (wrapped_stmt, wrapped_proof)
        } else {
            let state = ProofState {
                scope,
                names,
                hyps: BTreeMap::new(),
                goal: statement.clone(),
            };
            let proof = ctx.compile_tactic_block(&thm.tactics, &state, thm.pos)?;
            (statement, proof)
        };

        theorems.push(TheoremDecl {
            theorem_id: thm.theorem_id.clone(),
            target_def: thm_target_def,
            expected_target_digest: target_digest,
            params,
            statement: final_statement,
            proof: final_proof,
        });
    }

    if let Some(err) = ctx.alloc_err.take() {
        return Err(err);
    }
    let proof_module = ProofModule {
        module_name: ast.module_name,
        helper_defs,
        lemmas,
        theorems,
    };
    Ok((ast.target_name, proof_module))
}

fn match_unconditional_obligation_consequent(
    thm_params: &[(VarId, String, VclType)],
    thm_statement: &VclProp,
    obligation_goal: &VclProp,
) -> Result<Option<Vec<VclProp>>, VpfError> {
    let mut cur = obligation_goal;
    let mut ob_binders: Vec<(VarId, VclType)> = Vec::new();
    while let VclProp::Forall { var, ty, body } = cur {
        ob_binders.push((*var, ty.clone()));
        cur = body;
    }
    if ob_binders.len() != thm_params.len() {
        return Ok(None);
    }
    if !ob_binders
        .iter()
        .zip(thm_params)
        .all(|((_, ob_ty), (_, _, thm_ty))| ob_ty == thm_ty)
    {
        return Ok(None);
    }

    let mut ob_preconds: Vec<&VclProp> = Vec::new();
    while let VclProp::Implies(ant, cons) = cur {
        ob_preconds.push(ant);
        cur = cons;
    }
    if ob_preconds.is_empty() {
        return Ok(None);
    }

    let mut subst = BTreeMap::new();
    for ((ob_vid, _), (thm_vid, _, _)) in ob_binders.iter().zip(thm_params) {
        subst.insert(*ob_vid, VclTerm::var(*thm_vid));
    }

    let inst_consequent = try_subst_prop_many(cur, &subst)
        .map_err(|e| VpfError::new(format!("obligation instantiation failed: {e}")))?;
    if !props_alpha_eq(thm_statement, &inst_consequent) {
        return Ok(None);
    }

    let mut inst_preconds = Vec::with_capacity(ob_preconds.len());
    for p in ob_preconds {
        inst_preconds.push(try_subst_prop_many(p, &subst).map_err(|e| {
            VpfError::new(format!("obligation precondition instantiation failed: {e}"))
        })?);
    }
    Ok(Some(inst_preconds))
}

#[derive(Debug, Clone)]
struct LemmaSig {
    params: Vec<(VarId, String, VclType)>,
    statement: VclProp,
}

#[derive(Debug, Clone)]
struct ProofState {
    scope: BTreeMap<VarId, VclType>,
    names: BTreeMap<String, VarId>,
    hyps: BTreeMap<String, VclProp>,
    goal: VclProp,
}

struct CompileCtx {
    structs_by_name: BTreeMap<String, StructId>,
    structs_by_id: BTreeMap<StructId, VclStructDecl>,
    enums_by_name: BTreeMap<String, EnumId>,
    enums_by_id: BTreeMap<EnumId, VclEnumDecl>,
    /// Unqualified variant name -> `Some((enum_id, variant_idx, payload_ty))` if unique,
    /// `None` if ambiguous across multiple enums.
    unique_variants: BTreeMap<String, Option<(EnumId, usize, Option<VclType>)>>,
    type_aliases: BTreeMap<String, VclType>,
    defs_by_name: BTreeMap<String, DefId>,
    defs_by_id: BTreeMap<DefId, VclDef>,
    lifted_by_kind: BTreeMap<String, Vec<DefId>>,
    lemma_sigs: BTreeMap<String, LemmaSig>,
    used_defs: BTreeSet<DefId>,
    def_cursor: u32,
    used_vars: BTreeSet<VarId>,
    var_cursor: u32,
    next_hyp_id: u64,
    alloc_err: Option<VpfError>,
}

impl CompileCtx {
    fn new(
        lowered: &LoweredEnv,
        admitted: &AdmittedEnv,
        obligations: &[ProofObligation],
        target_alias: &str,
    ) -> Result<Self, VpfError> {
        let mut structs_by_name = BTreeMap::new();
        let mut structs_by_id = BTreeMap::new();
        for s in &lowered.env.structs {
            structs_by_name.insert(s.name.clone(), s.id);
            structs_by_id.insert(s.id, s.clone());
        }

        let mut enums_by_name = BTreeMap::new();
        let mut enums_by_id = BTreeMap::new();
        let mut unique_variants: BTreeMap<String, Option<(EnumId, usize, Option<VclType>)>> =
            BTreeMap::new();
        for e in &lowered.env.enums {
            enums_by_name.insert(e.name.clone(), e.id);
            enums_by_id.insert(e.id, e.clone());
            for (vidx, (vname, pty)) in e.variants.iter().enumerate() {
                unique_variants
                    .entry(vname.clone())
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some((e.id, vidx, pty.clone())));
            }
        }

        let mut defs_by_name = BTreeMap::new();
        let mut defs_by_id = BTreeMap::new();
        let mut used_defs = BTreeSet::new();
        let mut used_vars = BTreeSet::new();
        let mut max_def_id = 0u32;
        let mut max_var_id = 0u32;

        // Index lowered definitions without losing duplicates check, then merge with admitted
        // without duplicating definitions present in both.
        let mut lowered_defs_by_id: BTreeMap<DefId, &VclDef> = BTreeMap::new();
        let mut all_defs: BTreeMap<DefId, VclDef> = BTreeMap::new();
        for d in &lowered.env.defs {
            if lowered_defs_by_id.insert(d.id, d).is_some() {
                return Err(VpfError::new(format!(
                    "duplicate definition DefId({}) ('{}') in lowered environment",
                    d.id.0, d.name
                )));
            }
            all_defs.insert(d.id, d.clone());
        }
        for (id, adef) in admitted.iter() {
            all_defs.insert(*id, adef.def.clone());
        }

        for (id, def) in all_defs {
            used_defs.insert(id);
            max_def_id = max_def_id.max(id.0);
            for (vid, _, _) in &def.params {
                used_vars.insert(*vid);
                max_var_id = max_var_id.max(vid.0);
            }
            collect_all_vars_in_term(&def.body, &mut used_vars);
            if let Some(req) = &def.requires {
                collect_all_vars_in_term(req, &mut used_vars);
            }

            defs_by_name.insert(def.name.clone(), id);
            defs_by_id.insert(id, def);
        }

        // Preserve exact lifting order from `lowered.lifted_by_kind` (independent of numeric DefId),
        // verifying that every entry uniquely points to the same admitted closure.
        let mut lifted_by_kind: BTreeMap<String, Vec<DefId>> = BTreeMap::new();
        let mut seen_lifted: BTreeSet<DefId> = BTreeSet::new();
        for (kind, ids) in &lowered.lifted_by_kind {
            let mut ordered = Vec::with_capacity(ids.len());
            for (idx, &id) in ids.iter().enumerate() {
                if !seen_lifted.insert(id) {
                    return Err(VpfError::new(format!(
                        "duplicate lifted closure reference @lifted({kind}, {idx}) -> DefId({})",
                        id.0
                    )));
                }
                let lowered_def = lowered_defs_by_id.get(&id).copied().ok_or_else(|| {
                    VpfError::new(format!(
                        "lifted closure @lifted({kind}, {idx}) -> DefId({}) is missing from lowered environment",
                        id.0
                    ))
                })?;
                if let Some(admitted_def) = admitted.get(id)
                    && admitted_def.def != *lowered_def
                {
                    return Err(VpfError::new(format!(
                        "lifted closure @lifted({kind}, {idx}) -> DefId({}) differs between lowered and admitted environments",
                        id.0
                    )));
                }
                let parsed_kind = lowered_def
                    .name
                    .strip_prefix("lifted$")
                    .and_then(|rest| rest.rsplit_once('$'))
                    .map(|(k, _)| k);
                if parsed_kind != Some(kind.as_str()) {
                    return Err(VpfError::new(format!(
                        "lifted closure @lifted({kind}, {idx}) -> DefId({}) ('{}') does not match kind '{kind}'",
                        id.0, lowered_def.name
                    )));
                }
                ordered.push(id);
            }
            if !ordered.is_empty() {
                lifted_by_kind.insert(kind.clone(), ordered);
            }
        }
        // Fail closed if any lifted closure in lowered or admitted was omitted from `lifted_by_kind`.
        for (id, def) in &defs_by_id {
            if let Some(rest) = def.name.strip_prefix("lifted$")
                && rest.rsplit_once('$').is_some()
                && !seen_lifted.contains(id)
            {
                return Err(VpfError::new(format!(
                    "lifted closure DefId({}) ('{}') is missing from lowered lifted_by_kind metadata",
                    id.0, def.name
                )));
            }
        }

        for ob in obligations {
            collect_all_vars_in_prop(&ob.goal, &mut used_vars);
        }
        if let Some(last) = used_vars.iter().next_back() {
            max_var_id = max_var_id.max(last.0);
        }

        // Alias `target_alias` (e.g. `sum` -> `sum$body`) if not already bound
        if !defs_by_name.contains_key(target_alias) && defs_by_id.contains_key(&lowered.target_def)
        {
            defs_by_name.insert(target_alias.to_string(), lowered.target_def);
        }

        let def_cursor = max_def_id
            .checked_add(1)
            .map_or(100_000, |v| v.max(100_000));
        let var_cursor = max_var_id
            .checked_add(1000)
            .map_or(200_000, |v| v.max(200_000));

        Ok(Self {
            structs_by_name,
            structs_by_id,
            enums_by_name,
            enums_by_id,
            unique_variants,
            type_aliases: BTreeMap::new(),
            defs_by_name,
            defs_by_id,
            lifted_by_kind,
            lemma_sigs: BTreeMap::new(),
            used_defs,
            def_cursor,
            used_vars,
            var_cursor,
            next_hyp_id: 0,
            alloc_err: None,
        })
    }

    fn fresh_def(&mut self) -> Result<DefId, VpfError> {
        if self.used_defs.len() as u64 > u64::from(u32::MAX) {
            return Err(VpfError::new(
                "proof compiler exhausted fresh DefId space (0..=u32::MAX)",
            ));
        }
        let start = self.def_cursor;
        let mut cand = start;
        loop {
            let id = DefId(cand);
            if self.used_defs.insert(id) {
                self.def_cursor = cand.wrapping_add(1);
                return Ok(id);
            }
            cand = cand.wrapping_add(1);
            if cand == start {
                return Err(VpfError::new(
                    "proof compiler exhausted fresh DefId space (0..=u32::MAX)",
                ));
            }
        }
    }

    fn fresh_var(&mut self) -> Result<VarId, VpfError> {
        if self.used_vars.len() as u64 > u64::from(u32::MAX) {
            return Err(VpfError::new(
                "proof compiler exhausted fresh VarId space (0..=u32::MAX)",
            ));
        }
        let start = self.var_cursor;
        let mut cand = start;
        loop {
            let id = VarId(cand);
            if self.used_vars.insert(id) {
                self.var_cursor = cand.wrapping_add(1);
                return Ok(id);
            }
            cand = cand.wrapping_add(1);
            if cand == start {
                return Err(VpfError::new(
                    "proof compiler exhausted fresh VarId space (0..=u32::MAX)",
                ));
            }
        }
    }

    fn try_fresh_var_opt(&mut self) -> Option<VarId> {
        match self.fresh_var() {
            Ok(v) => Some(v),
            Err(e) => {
                if self.alloc_err.is_none() {
                    self.alloc_err = Some(e);
                }
                None
            }
        }
    }

    fn record_subst_err(&mut self, err: vouch_kernel::KernelError) {
        if self.alloc_err.is_none() {
            self.alloc_err = Some(VpfError::new(format!(
                "proof compiler substitution failed: {err}"
            )));
        }
    }

    fn fresh_hyp_name(&mut self, prefix: &str) -> String {
        let id = self.next_hyp_id;
        self.next_hyp_id += 1;
        format!("__vpf_{prefix}_{id}")
    }

    fn resolve_type(&self, ty: &TypeExpr) -> Result<VclType, VpfError> {
        match ty {
            TypeExpr::Unit => Ok(VclType::Unit),
            TypeExpr::Bool => Ok(VclType::Bool),
            TypeExpr::Int => Ok(VclType::Int),
            TypeExpr::I64 => Ok(VclType::I64),
            TypeExpr::U64 => Ok(VclType::U64),
            TypeExpr::U32 => Ok(VclType::U32),
            TypeExpr::U8 => Ok(VclType::U8),
            TypeExpr::Bytes => Ok(VclType::Bytes),
            TypeExpr::Tuple(ts) => {
                let mut out = Vec::with_capacity(ts.len());
                for t in ts {
                    out.push(self.resolve_type(t)?);
                }
                Ok(VclType::Tuple(out))
            }
            TypeExpr::Option(inner) => Ok(VclType::Option(Box::new(self.resolve_type(inner)?))),
            TypeExpr::List(inner) => Ok(VclType::List(Box::new(self.resolve_type(inner)?))),
            TypeExpr::Map(k, v) => Ok(VclType::Map(
                Box::new(self.resolve_type(k)?),
                Box::new(self.resolve_type(v)?),
            )),
            TypeExpr::Step(r, s) => Ok(VclType::Step {
                ret_ty: Box::new(self.resolve_type(r)?),
                state_ty: Box::new(self.resolve_type(s)?),
            }),
            TypeExpr::Checked { inner, pred, pos } => {
                let inner_ty = self.resolve_type(inner)?;
                let &pred_id = self.defs_by_name.get(pred).ok_or_else(|| {
                    VpfError::at(
                        format!("unknown Checked predicate '{pred}'"),
                        pos.line,
                        pos.column,
                    )
                })?;
                let pred_def = &self.defs_by_id[&pred_id];
                if pred_def.params.len() != 1
                    || pred_def.params[0].2 != inner_ty
                    || pred_def.ret_ty != VclType::Bool
                    || pred_def.requires.is_some()
                {
                    return Err(VpfError::at(
                        format!(
                            "invalid Checked predicate '{pred}': expected total unary predicate `({inner_ty}) -> Bool` without `requires`"
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(VclType::Checked {
                    inner: Box::new(inner_ty),
                    pred: pred_id,
                })
            }
            TypeExpr::Named(name, pos) => {
                if let Some(aliased) = self.type_aliases.get(name) {
                    return Ok(aliased.clone());
                }
                if let Some(&sid) = self.structs_by_name.get(name) {
                    return Ok(VclType::Struct(sid));
                }
                if let Some(&eid) = self.enums_by_name.get(name) {
                    return Ok(VclType::Enum(eid));
                }
                Err(VpfError::at(
                    format!("unknown type '{name}'"),
                    pos.line,
                    pos.column,
                ))
            }
        }
    }

    fn resolve_callee(&self, callee: &CalleeRef) -> Result<DefId, VpfError> {
        match callee {
            CalleeRef::Named(name, pos) => self.defs_by_name.get(name).copied().ok_or_else(|| {
                VpfError::at(format!("unknown definition '{name}'"), pos.line, pos.column)
            }),
            CalleeRef::Lifted { kind, index, pos } => {
                let list = self.lifted_by_kind.get(kind).ok_or_else(|| {
                    VpfError::at(
                        format!(
                            "no lifted definitions of kind '{kind}' exist in lowered environment"
                        ),
                        pos.line,
                        pos.column,
                    )
                })?;
                list.get(*index).copied().ok_or_else(|| {
                    VpfError::at(
                        format!(
                            "@lifted({kind}, {index}) out of bounds (available: 0..{})",
                            list.len()
                        ),
                        pos.line,
                        pos.column,
                    )
                })
            }
        }
    }

    fn compile_helper_def(&mut self, h: &HelperDefDecl) -> Result<VclDef, VpfError> {
        if self.defs_by_name.contains_key(&h.name) {
            return Err(VpfError::at(
                format!("helper def '{}' collides with existing definition", h.name),
                h.pos.line,
                h.pos.column,
            ));
        }
        let mut scope = BTreeMap::new();
        let mut names = BTreeMap::new();
        let mut params = Vec::with_capacity(h.params.len());
        for (pname, pty_ast) in &h.params {
            let ty = self.resolve_type(pty_ast)?;
            let vid = self.fresh_var()?;
            if names.insert(pname.clone(), vid).is_some() {
                return Err(VpfError::at(
                    format!("duplicate parameter '{pname}' in helper def '{}'", h.name),
                    h.pos.line,
                    h.pos.column,
                ));
            }
            scope.insert(vid, ty.clone());
            params.push((vid, pname.clone(), ty));
        }
        let ret_ty = self.resolve_type(&h.ret_ty)?;
        let (body, body_ty) = self.compile_term(&h.body, &scope, &names, Some(&ret_ty))?;
        if body_ty != ret_ty {
            return Err(VpfError::at(
                format!(
                    "helper def '{}' body type mismatch: expected {ret_ty}, got {body_ty}",
                    h.name
                ),
                h.pos.line,
                h.pos.column,
            ));
        }
        let id = self.fresh_def()?;
        Ok(VclDef {
            id,
            name: h.name.clone(),
            version: None,
            params,
            ret_ty,
            requires: None,
            body,
            origin: None,
        })
    }

    // -------------------------------------------------------------------------
    // Propositions & Terms
    // -------------------------------------------------------------------------

    fn compile_prop(
        &mut self,
        prop: &PropExpr,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
    ) -> Result<VclProp, VpfError> {
        match &prop.kind {
            PropKind::Eq(lhs, rhs) => {
                let (lt, rt) = self.compile_eq_pair(lhs, rhs, scope, names, prop.pos)?;
                Ok(VclProp::Eq(lt, rt))
            }
            PropKind::BoolTrue(t) => {
                let (vt, ty) = self.compile_term(t, scope, names, Some(&VclType::Bool))?;
                if ty != VclType::Bool {
                    return Err(VpfError::at(
                        format!("proposition term must have type Bool, got {ty}"),
                        prop.pos.line,
                        prop.pos.column,
                    ));
                }
                Ok(VclProp::BoolTrue(vt))
            }
            PropKind::Not(inner) => Ok(VclProp::Not(Box::new(
                self.compile_prop(inner, scope, names)?,
            ))),
            PropKind::And(a, b) => Ok(VclProp::And(
                Box::new(self.compile_prop(a, scope, names)?),
                Box::new(self.compile_prop(b, scope, names)?),
            )),
            PropKind::Implies(a, b) => Ok(VclProp::Implies(
                Box::new(self.compile_prop(a, scope, names)?),
                Box::new(self.compile_prop(b, scope, names)?),
            )),
            PropKind::Forall { params, body } => {
                let mut inner_scope = scope.clone();
                let mut inner_names = names.clone();
                let mut binders = Vec::with_capacity(params.len());
                for (pname, pty_ast) in params {
                    let ty = self.resolve_type(pty_ast)?;
                    let vid = self.fresh_var()?;
                    inner_scope.insert(vid, ty.clone());
                    inner_names.insert(pname.clone(), vid);
                    binders.push((vid, ty));
                }
                let mut cur = self.compile_prop(body, &inner_scope, &inner_names)?;
                for (vid, ty) in binders.into_iter().rev() {
                    cur = VclProp::Forall {
                        var: vid,
                        ty,
                        body: Box::new(cur),
                    };
                }
                Ok(cur)
            }
        }
    }

    fn compile_eq_pair(
        &mut self,
        lhs: &TermExpr,
        rhs: &TermExpr,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        pos: SpanPos,
    ) -> Result<(VclTerm, VclTerm), VpfError> {
        if let Ok((lt, lty)) = self.compile_term(lhs, scope, names, None) {
            let (rt, rty) = self.compile_term(rhs, scope, names, Some(&lty))?;
            if lty != rty {
                return Err(VpfError::at(
                    format!("equality operand type mismatch: {lty} vs {rty}"),
                    pos.line,
                    pos.column,
                ));
            }
            return Ok((lt, rt));
        }
        let (rt, rty) = self.compile_term(rhs, scope, names, None)?;
        let (lt, lty) = self.compile_term(lhs, scope, names, Some(&rty))?;
        if lty != rty {
            return Err(VpfError::at(
                format!("equality operand type mismatch: {lty} vs {rty}"),
                pos.line,
                pos.column,
            ));
        }
        Ok((lt, rt))
    }

    fn compile_term(
        &mut self,
        expr: &TermExpr,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        expected: Option<&VclType>,
    ) -> Result<(VclTerm, VclType), VpfError> {
        let pos = expr.pos;
        match &expr.kind {
            TermKind::Unit => Ok((VclTerm::unit_lit(), VclType::Unit)),
            TermKind::Bool(b) => Ok((VclTerm::bool_lit(*b), VclType::Bool)),
            TermKind::Int(n) => Ok((VclTerm::int_lit(n.clone()), VclType::Int)),
            TermKind::I64(i) => Ok((VclTerm::i64_lit(*i), VclType::I64)),
            TermKind::U64(u) => Ok((VclTerm::u64_lit(*u), VclType::U64)),
            TermKind::U32(u) => Ok((VclTerm::u32_lit(*u), VclType::U32)),
            TermKind::U8(u) => Ok((VclTerm::u8_lit(*u), VclType::U8)),
            TermKind::Bytes(bs) => Ok((VclTerm::bytes_lit(bs.clone()), VclType::Bytes)),
            TermKind::PathCall { ns, method, args } => {
                self.compile_path_call(ns, method, args, scope, names, pos)
            }
            TermKind::Typed(inner, ty_ast) => {
                let ty = self.resolve_type(ty_ast)?;
                let (t, actual) = self.compile_term(inner, scope, names, Some(&ty))?;
                if actual != ty {
                    return Err(VpfError::at(
                        format!("type ascription mismatch: expected {ty}, got {actual}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((t, ty))
            }
            TermKind::Var(name) => {
                if let Some(&vid) = names.get(name) {
                    let ty = scope.get(&vid).cloned().ok_or_else(|| {
                        VpfError::at(
                            format!("variable '{name}' missing from scope"),
                            pos.line,
                            pos.column,
                        )
                    })?;
                    return Ok((VclTerm::var(vid), ty));
                }
                if let Some(VclType::Enum(eid)) = expected
                    && let Some(edecl) = self.enums_by_id.get(eid)
                    && let Some((vidx, (_, None))) = edecl
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, (vn, _))| vn == name)
                {
                    return Ok((
                        VclTerm::EnumLit {
                            id: *eid,
                            variant_idx: vidx,
                            payload: None,
                            origin: None,
                        },
                        VclType::Enum(*eid),
                    ));
                }
                if let Some(Some((eid, vidx, None))) = self.unique_variants.get(name) {
                    return Ok((
                        VclTerm::EnumLit {
                            id: *eid,
                            variant_idx: *vidx,
                            payload: None,
                            origin: None,
                        },
                        VclType::Enum(*eid),
                    ));
                }
                Err(VpfError::at(
                    format!("unbound variable or constructor '{name}'"),
                    pos.line,
                    pos.column,
                ))
            }
            TermKind::Let {
                name,
                ty: ty_ast,
                val,
                body,
            } => {
                let ty = self.resolve_type(ty_ast)?;
                let (v_term, v_ty) = self.compile_term(val, scope, names, Some(&ty))?;
                if v_ty != ty {
                    return Err(VpfError::at(
                        format!("let '{name}' type mismatch: expected {ty}, got {v_ty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                let vid = self.fresh_var()?;
                let mut inner_scope = scope.clone();
                let mut inner_names = names.clone();
                inner_scope.insert(vid, ty.clone());
                inner_names.insert(name.clone(), vid);
                let (b_term, b_ty) =
                    self.compile_term(body, &inner_scope, &inner_names, expected)?;
                Ok((
                    VclTerm::Let {
                        var: vid,
                        ty,
                        val: Box::new(v_term),
                        body: Box::new(b_term),
                        origin: None,
                    },
                    b_ty,
                ))
            }
            TermKind::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    let hint = match expected {
                        Some(VclType::I64) => Some(&VclType::I64),
                        _ => Some(&VclType::Int),
                    };
                    let (t, ty) = self.compile_term(inner, scope, names, hint)?;
                    if !matches!(ty, VclType::Int | VclType::I64) {
                        return Err(VpfError::at(
                            format!("unary '-' expects Int or i64, got {ty}"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    Ok((
                        VclTerm::Unary {
                            op: VclUnaryOp::Neg,
                            expr: Box::new(t),
                            origin: None,
                        },
                        ty,
                    ))
                }
                UnaryOp::Not => {
                    let (t, ty) = self.compile_term(inner, scope, names, Some(&VclType::Bool))?;
                    if ty != VclType::Bool {
                        return Err(VpfError::at(
                            format!("unary '!' expects Bool, got {ty}"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    Ok((
                        VclTerm::Unary {
                            op: VclUnaryOp::Not,
                            expr: Box::new(t),
                            origin: None,
                        },
                        VclType::Bool,
                    ))
                }
            },
            TermKind::Binary { op, lhs, rhs } => match op {
                BinOp::Concat => {
                    let (lt, lty, rt, rty) =
                        if let Ok((l, ty)) = self.compile_term(lhs, scope, names, expected) {
                            let (r, rty) = self.compile_term(rhs, scope, names, Some(&ty))?;
                            (l, ty, r, rty)
                        } else {
                            let (r, rty) = self.compile_term(rhs, scope, names, expected)?;
                            let (l, lty) = self.compile_term(lhs, scope, names, Some(&rty))?;
                            (l, lty, r, rty)
                        };
                    if !matches!(lty, VclType::List(_)) || lty != rty {
                        return Err(VpfError::at(
                            format!("'++' expects matching List<T> operands, got {lty} and {rty}"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    Ok((
                        VclTerm::Container {
                            op: VclContainerOp::ListConcat {
                                lhs: Box::new(lt),
                                rhs: Box::new(rt),
                            },
                            origin: None,
                        },
                        lty,
                    ))
                }
                BinOp::Eq | BinOp::Ne => {
                    let (lt, rt) = self.compile_eq_pair(lhs, rhs, scope, names, pos)?;
                    let vop = if *op == BinOp::Eq {
                        VclBinOp::Eq
                    } else {
                        VclBinOp::Ne
                    };
                    Ok((
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(lt),
                            rhs: Box::new(rt),
                            origin: None,
                        },
                        VclType::Bool,
                    ))
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    let (lt, lty) = self.compile_term(lhs, scope, names, expected)?;
                    let (rt, rty) = self.compile_term(rhs, scope, names, Some(&lty))?;
                    if lty != rty
                        || !matches!(
                            lty,
                            VclType::Int | VclType::I64 | VclType::U64 | VclType::U32 | VclType::U8
                        )
                    {
                        return Err(VpfError::at(
                            format!(
                                "arithmetic op expects matching numeric operands, got {lty} and {rty}"
                            ),
                            pos.line,
                            pos.column,
                        ));
                    }
                    let vop = match op {
                        BinOp::Add => VclBinOp::Add,
                        BinOp::Sub => VclBinOp::Sub,
                        BinOp::Mul => VclBinOp::Mul,
                        BinOp::Div => VclBinOp::Div,
                        BinOp::Mod => VclBinOp::Mod,
                        _ => unreachable!(),
                    };
                    Ok((
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(lt),
                            rhs: Box::new(rt),
                            origin: None,
                        },
                        lty,
                    ))
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let (lt, lty) = self.compile_term(lhs, scope, names, None)?;
                    let (rt, rty) = self.compile_term(rhs, scope, names, Some(&lty))?;
                    if lty != rty
                        || !matches!(
                            lty,
                            VclType::Int | VclType::I64 | VclType::U64 | VclType::U32 | VclType::U8
                        )
                    {
                        return Err(VpfError::at(
                            format!(
                                "ordering op expects matching numeric operands, got {lty} and {rty}"
                            ),
                            pos.line,
                            pos.column,
                        ));
                    }
                    let vop = match op {
                        BinOp::Lt => VclBinOp::Lt,
                        BinOp::Le => VclBinOp::Le,
                        BinOp::Gt => VclBinOp::Gt,
                        BinOp::Ge => VclBinOp::Ge,
                        _ => unreachable!(),
                    };
                    Ok((
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(lt),
                            rhs: Box::new(rt),
                            origin: None,
                        },
                        VclType::Bool,
                    ))
                }
            },
            TermKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (ct, cty) = self.compile_term(cond, scope, names, Some(&VclType::Bool))?;
                if cty != VclType::Bool {
                    return Err(VpfError::at(
                        format!("if condition must be Bool, got {cty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                let (tt, tty, et, ety) =
                    if let Ok((t, ty)) = self.compile_term(then_branch, scope, names, expected) {
                        let (e, ety) = self.compile_term(else_branch, scope, names, Some(&ty))?;
                        (t, ty, e, ety)
                    } else {
                        let (e, ety) = self.compile_term(else_branch, scope, names, expected)?;
                        let (t, tty) = self.compile_term(then_branch, scope, names, Some(&ety))?;
                        (t, tty, e, ety)
                    };
                if tty != ety {
                    return Err(VpfError::at(
                        format!("if branch type mismatch: {tty} vs {ety}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::If {
                        cond: Box::new(ct),
                        then_branch: Box::new(tt),
                        else_branch: Box::new(et),
                        origin: None,
                    },
                    tty,
                ))
            }
            TermKind::TupleLit(items) => {
                let exp_items = match expected {
                    Some(VclType::Tuple(ts)) if ts.len() == items.len() => Some(ts.as_slice()),
                    _ => None,
                };
                let mut vitems = Vec::with_capacity(items.len());
                let mut vtys = Vec::with_capacity(items.len());
                for (i, item) in items.iter().enumerate() {
                    let exp = exp_items.map(|ts| &ts[i]);
                    let (t, ty) = self.compile_term(item, scope, names, exp)?;
                    vitems.push(t);
                    vtys.push(ty);
                }
                Ok((
                    VclTerm::TupleLit {
                        items: vitems,
                        origin: None,
                    },
                    VclType::Tuple(vtys),
                ))
            }
            TermKind::TupleProj { tuple, index } => {
                let (tt, tty) = self.compile_term(tuple, scope, names, None)?;
                let VclType::Tuple(ts) = tty else {
                    return Err(VpfError::at(
                        format!("tuple projection .{index} requires tuple type, got {tty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let Some(fty) = ts.get(*index).cloned() else {
                    return Err(VpfError::at(
                        format!("tuple index {index} out of bounds for len {}", ts.len()),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok((
                    VclTerm::TupleProj {
                        tuple: Box::new(tt),
                        index: *index,
                        origin: None,
                    },
                    fty,
                ))
            }
            TermKind::FieldIndex { base, index } => {
                let (bt, bty) = self.compile_term(base, scope, names, None)?;
                let VclType::Struct(sid) = bty else {
                    return Err(VpfError::at(
                        format!("field projection .#{index} requires struct type, got {bty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let sdecl = self.structs_by_id.get(&sid).ok_or_else(|| {
                    VpfError::at(format!("unknown struct #{sid:?}"), pos.line, pos.column)
                })?;
                let Some((_, fty)) = sdecl.fields.get(*index) else {
                    return Err(VpfError::at(
                        format!(
                            "field index #{index} out of bounds for struct '{}'",
                            sdecl.name
                        ),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok((
                    VclTerm::FieldProj {
                        base: Box::new(bt),
                        field_idx: *index,
                        origin: None,
                    },
                    fty.clone(),
                ))
            }
            TermKind::FieldName { base, field } => {
                let (bt, bty) = self.compile_term(base, scope, names, None)?;
                let VclType::Struct(sid) = bty else {
                    return Err(VpfError::at(
                        format!("field access '.{field}' requires struct type, got {bty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let sdecl = self.structs_by_id.get(&sid).ok_or_else(|| {
                    VpfError::at(format!("unknown struct #{sid:?}"), pos.line, pos.column)
                })?;
                let Some((fidx, (_, fty))) = sdecl
                    .fields
                    .iter()
                    .enumerate()
                    .find(|(_, (fname, _))| fname == field)
                else {
                    return Err(VpfError::at(
                        format!("struct '{}' has no field '{field}'", sdecl.name),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok((
                    VclTerm::FieldProj {
                        base: Box::new(bt),
                        field_idx: fidx,
                        origin: None,
                    },
                    fty.clone(),
                ))
            }
            TermKind::SomeLit(inner) => {
                let exp_elem = match expected {
                    Some(VclType::Option(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let (val, elem_ty) = self.compile_term(inner, scope, names, exp_elem)?;
                Ok((
                    VclTerm::SomeLit {
                        elem_ty: elem_ty.clone(),
                        value: Box::new(val),
                        origin: None,
                    },
                    VclType::Option(Box::new(elem_ty)),
                ))
            }
            TermKind::NoneLit => {
                let Some(VclType::Option(elem_ty)) = expected else {
                    return Err(VpfError::at(
                        "cannot infer element type of `None`; add type annotation `(None : Option<T>)`",
                        pos.line,
                        pos.column,
                    ));
                };
                Ok((
                    VclTerm::NoneLit {
                        elem_ty: (**elem_ty).clone(),
                        origin: None,
                    },
                    VclType::Option(elem_ty.clone()),
                ))
            }
            TermKind::ListLit(items) => {
                if items.is_empty() {
                    let Some(VclType::List(elem_ty)) = expected else {
                        return Err(VpfError::at(
                            "cannot infer element type of empty list `[]`; add type annotation `([] : List<T>)`",
                            pos.line,
                            pos.column,
                        ));
                    };
                    return Ok((
                        VclTerm::ListLit {
                            elem_ty: (**elem_ty).clone(),
                            items: vec![],
                            origin: None,
                        },
                        VclType::List(elem_ty.clone()),
                    ));
                }
                let exp_elem = match expected {
                    Some(VclType::List(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let (first_t, elem_ty) = self.compile_term(&items[0], scope, names, exp_elem)?;
                let mut vitems = vec![first_t];
                for item in &items[1..] {
                    let (t, ty) = self.compile_term(item, scope, names, Some(&elem_ty))?;
                    if ty != elem_ty {
                        return Err(VpfError::at(
                            format!("list element type mismatch: expected {elem_ty}, got {ty}"),
                            item.pos.line,
                            item.pos.column,
                        ));
                    }
                    vitems.push(t);
                }
                Ok((
                    VclTerm::ListLit {
                        elem_ty: elem_ty.clone(),
                        items: vitems,
                        origin: None,
                    },
                    VclType::List(Box::new(elem_ty)),
                ))
            }
            TermKind::ListCons { head, tail } => {
                let exp_elem = match expected {
                    Some(VclType::List(e)) => Some(e.as_ref()),
                    _ => None,
                };
                let (ht, elem_ty) = self.compile_term(head, scope, names, exp_elem)?;
                let list_ty = VclType::List(Box::new(elem_ty.clone()));
                let (tt, tty) = self.compile_term(tail, scope, names, Some(&list_ty))?;
                if tty != list_ty {
                    return Err(VpfError::at(
                        format!("cons tail type mismatch: expected {list_ty}, got {tty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((VclTerm::list_cons(ht, tt), list_ty))
            }
            TermKind::MapLit(entries) => {
                if entries.is_empty() {
                    let Some(VclType::Map(kty, vty)) = expected else {
                        return Err(VpfError::at(
                            "cannot infer type of empty `Map{}`; add type annotation `(Map{} : Map<K, V>)`",
                            pos.line,
                            pos.column,
                        ));
                    };
                    return Ok((
                        VclTerm::MapLit {
                            key_ty: (**kty).clone(),
                            val_ty: (**vty).clone(),
                            entries: vec![],
                            origin: None,
                        },
                        VclType::Map(kty.clone(), vty.clone()),
                    ));
                }
                let (exp_k, exp_v) = match expected {
                    Some(VclType::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let (k0, kty) = self.compile_term(&entries[0].0, scope, names, exp_k)?;
                let (v0, vty) = self.compile_term(&entries[0].1, scope, names, exp_v)?;
                let mut ventries = vec![(k0, v0)];
                for (ke, ve) in &entries[1..] {
                    let (kt, kt_ty) = self.compile_term(ke, scope, names, Some(&kty))?;
                    let (vt, vt_ty) = self.compile_term(ve, scope, names, Some(&vty))?;
                    if kt_ty != kty || vt_ty != vty {
                        return Err(VpfError::at(
                            format!(
                                "Map entry type mismatch: expected ({kty}, {vty}), got ({kt_ty}, {vt_ty})"
                            ),
                            ke.pos.line,
                            ke.pos.column,
                        ));
                    }
                    ventries.push((kt, vt));
                }
                Ok((
                    VclTerm::MapLit {
                        key_ty: kty.clone(),
                        val_ty: vty.clone(),
                        entries: ventries,
                        origin: None,
                    },
                    VclType::Map(Box::new(kty), Box::new(vty)),
                ))
            }
            TermKind::StructLit { name, fields } => {
                let &sid = self.structs_by_name.get(name).ok_or_else(|| {
                    VpfError::at(format!("unknown struct '{name}'"), pos.line, pos.column)
                })?;
                let sdecl = self.structs_by_id[&sid].clone();
                if fields.len() != sdecl.fields.len() {
                    return Err(VpfError::at(
                        format!(
                            "struct '{name}' expects {} fields, got {}",
                            sdecl.fields.len(),
                            fields.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut by_name: BTreeMap<&str, &TermExpr> = BTreeMap::new();
                for (fn_, fv) in fields {
                    if by_name.insert(fn_.as_str(), fv).is_some() {
                        return Err(VpfError::at(
                            format!("duplicate field '{fn_}' in struct '{name}'"),
                            fv.pos.line,
                            fv.pos.column,
                        ));
                    }
                }
                let mut vfields = Vec::with_capacity(sdecl.fields.len());
                for (fname, fty) in &sdecl.fields {
                    let fexpr = by_name.get(fname.as_str()).ok_or_else(|| {
                        VpfError::at(
                            format!("missing field '{fname}' in struct '{name}'"),
                            pos.line,
                            pos.column,
                        )
                    })?;
                    let (ft, actual) = self.compile_term(fexpr, scope, names, Some(fty))?;
                    if &actual != fty {
                        return Err(VpfError::at(
                            format!(
                                "struct '{name}' field '{fname}' type mismatch: expected {fty}, got {actual}"
                            ),
                            fexpr.pos.line,
                            fexpr.pos.column,
                        ));
                    }
                    vfields.push(ft);
                }
                Ok((
                    VclTerm::StructLit {
                        id: sid,
                        fields: vfields,
                        origin: None,
                    },
                    VclType::Struct(sid),
                ))
            }
            TermKind::CheckedConstruct {
                target,
                is_check,
                arg,
            } => {
                self.compile_checked_construct(target, *is_check, arg, scope, names, expected, pos)
            }
            TermKind::EnumLit {
                enum_name,
                variant_name,
                payload,
            } => {
                if let (Some(en), Some(pexpr)) = (enum_name.as_deref(), payload.as_deref())
                    && matches!(variant_name.as_str(), "check" | "from_proved")
                    && !self.enums_by_name.contains_key(en)
                {
                    return self.compile_checked_construct(
                        &CheckedTargetAst::Alias(en.to_string(), pos),
                        variant_name == "check",
                        pexpr,
                        scope,
                        names,
                        expected,
                        pos,
                    );
                }
                let (eid, vidx, expected_pty) =
                    self.resolve_enum_variant(enum_name.as_deref(), variant_name, expected, pos)?;
                let vpayload = match (expected_pty, payload) {
                    (None, None) => None,
                    (Some(pty), Some(pexpr)) => {
                        let (pt, actual) = self.compile_term(pexpr, scope, names, Some(&pty))?;
                        if actual != pty {
                            return Err(VpfError::at(
                                format!(
                                    "variant '{variant_name}' payload mismatch: expected {pty}, got {actual}"
                                ),
                                pexpr.pos.line,
                                pexpr.pos.column,
                            ));
                        }
                        Some(Box::new(pt))
                    }
                    _ => {
                        return Err(VpfError::at(
                            format!("variant '{variant_name}' payload arity mismatch"),
                            pos.line,
                            pos.column,
                        ));
                    }
                };
                Ok((
                    VclTerm::EnumLit {
                        id: eid,
                        variant_idx: vidx,
                        payload: vpayload,
                        origin: None,
                    },
                    VclType::Enum(eid),
                ))
            }
            TermKind::StepContinue(inner) => {
                let Some(VclType::Step { ret_ty, state_ty }) = expected else {
                    return Err(VpfError::at(
                        "cannot infer full `Step<R, S>` type for `Continue(...)`; add type annotation `(Continue(...) : Step<R, S>)`",
                        pos.line,
                        pos.column,
                    ));
                };
                let (st, sty) = self.compile_term(inner, scope, names, Some(state_ty))?;
                if &sty != state_ty.as_ref() {
                    return Err(VpfError::at(
                        format!("Continue state type mismatch: expected {state_ty}, got {sty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::StepContinue {
                        ret_ty: (**ret_ty).clone(),
                        state_ty: (**state_ty).clone(),
                        state: Box::new(st),
                        origin: None,
                    },
                    VclType::Step {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                    },
                ))
            }
            TermKind::StepReturn(inner) => {
                let Some(VclType::Step { ret_ty, state_ty }) = expected else {
                    return Err(VpfError::at(
                        "cannot infer full `Step<R, S>` type for `Return(...)`; add type annotation `(Return(...) : Step<R, S>)`",
                        pos.line,
                        pos.column,
                    ));
                };
                let (rv, rty) = self.compile_term(inner, scope, names, Some(ret_ty))?;
                if &rty != ret_ty.as_ref() {
                    return Err(VpfError::at(
                        format!("Return value type mismatch: expected {ret_ty}, got {rty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::StepReturn {
                        ret_ty: (**ret_ty).clone(),
                        state_ty: (**state_ty).clone(),
                        value: Box::new(rv),
                        origin: None,
                    },
                    VclType::Step {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                    },
                ))
            }
            TermKind::Match { scrutinee, arms } => {
                let (st, sty) = self.compile_term(scrutinee, scope, names, None)?;
                if arms.is_empty() {
                    return Err(VpfError::at(
                        "match expression must have at least one arm",
                        pos.line,
                        pos.column,
                    ));
                }
                let mut varms = Vec::with_capacity(arms.len());
                let mut res_ty: Option<VclType> = expected.cloned();
                for arm in arms {
                    let mut arm_scope = scope.clone();
                    let mut arm_names = names.clone();
                    let vpat = self.compile_pattern(
                        &arm.pattern,
                        &sty,
                        &mut arm_scope,
                        &mut arm_names,
                        arm.pos,
                    )?;
                    let (bt, bty) =
                        self.compile_term(&arm.body, &arm_scope, &arm_names, res_ty.as_ref())?;
                    if let Some(prev) = &res_ty {
                        if prev != &bty {
                            return Err(VpfError::at(
                                format!("match arm type mismatch: expected {prev}, got {bty}"),
                                arm.pos.line,
                                arm.pos.column,
                            ));
                        }
                    } else {
                        res_ty = Some(bty);
                    }
                    varms.push(VclMatchArm {
                        pattern: vpat,
                        guard: None,
                        body: bt,
                    });
                }
                Ok((
                    VclTerm::Match {
                        scrutinee: Box::new(st),
                        arms: varms,
                        origin: None,
                    },
                    res_ty.expect("non-empty match arms"),
                ))
            }
            TermKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let (rt, rty) = self.compile_term(receiver, scope, names, None)?;
                self.compile_method_call(rt, rty, method, args, scope, names, pos)
            }
            TermKind::Call { callee, args } => {
                if let CalleeRef::Named(name, cpos) = callee {
                    if let Some(res) =
                        self.try_compile_builtin_call(name, args, scope, names, expected, *cpos)?
                    {
                        return Ok(res);
                    }
                    if let Some(&def_id) = self.defs_by_name.get(name) {
                        return self.compile_def_call(def_id, args, scope, names, *cpos);
                    }
                    // Unqualified enum variant constructor `Commit(after)`
                    if args.len() == 1
                        && let Ok((eid, vidx, Some(pty))) =
                            self.resolve_enum_variant(None, name, expected, *cpos)
                    {
                        let (pt, actual) = self.compile_term(&args[0], scope, names, Some(&pty))?;
                        if actual != pty {
                            return Err(VpfError::at(
                                format!(
                                    "variant '{name}' payload mismatch: expected {pty}, got {actual}"
                                ),
                                args[0].pos.line,
                                args[0].pos.column,
                            ));
                        }
                        return Ok((
                            VclTerm::EnumLit {
                                id: eid,
                                variant_idx: vidx,
                                payload: Some(Box::new(pt)),
                                origin: None,
                            },
                            VclType::Enum(eid),
                        ));
                    }
                    // Positional struct constructor `Transfer(from, to, amount)`
                    if let Some(&sid) = self.structs_by_name.get(name) {
                        let sdecl = self.structs_by_id[&sid].clone();
                        if args.len() != sdecl.fields.len() {
                            return Err(VpfError::at(
                                format!(
                                    "struct '{name}' expects {} arguments, got {}",
                                    sdecl.fields.len(),
                                    args.len()
                                ),
                                cpos.line,
                                cpos.column,
                            ));
                        }
                        let mut vfields = Vec::with_capacity(args.len());
                        for (arg, (fname, fty)) in args.iter().zip(&sdecl.fields) {
                            let (ft, actual) = self.compile_term(arg, scope, names, Some(fty))?;
                            if &actual != fty {
                                return Err(VpfError::at(
                                    format!(
                                        "struct '{name}' field '{fname}' mismatch: expected {fty}, got {actual}"
                                    ),
                                    arg.pos.line,
                                    arg.pos.column,
                                ));
                            }
                            vfields.push(ft);
                        }
                        return Ok((
                            VclTerm::StructLit {
                                id: sid,
                                fields: vfields,
                                origin: None,
                            },
                            VclType::Struct(sid),
                        ));
                    }
                    return Err(VpfError::at(
                        format!("unknown function or constructor '{name}'"),
                        cpos.line,
                        cpos.column,
                    ));
                }
                let def_id = self.resolve_callee(callee)?;
                self.compile_def_call(def_id, args, scope, names, pos)
            }
            TermKind::FoldUntil {
                coll,
                init,
                step_callee,
                env_args,
            } => {
                let step_def = self.resolve_callee(step_callee)?;
                let def = self.defs_by_id[&step_def].clone();
                if def.params.len() < 2 || env_args.len() + 2 != def.params.len() {
                    return Err(VpfError::at(
                        format!(
                            "fold_until step '{}' expects {} env args, got {}",
                            def.name,
                            def.params.len().saturating_sub(2),
                            env_args.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut venv = Vec::with_capacity(env_args.len());
                for (a, (_, _, pty)) in env_args.iter().zip(&def.params[..env_args.len()]) {
                    let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
                    if &aty != pty {
                        return Err(VpfError::at(
                            format!("fold_until env arg mismatch: expected {pty}, got {aty}"),
                            a.pos.line,
                            a.pos.column,
                        ));
                    }
                    venv.push(at);
                }
                let state_pty = &def.params[env_args.len()].2;
                let elem_pty = &def.params[env_args.len() + 1].2;
                let (vinit, ity) = self.compile_term(init, scope, names, Some(state_pty))?;
                if &ity != state_pty {
                    return Err(VpfError::at(
                        format!("fold_until init mismatch: expected {state_pty}, got {ity}"),
                        init.pos.line,
                        init.pos.column,
                    ));
                }
                let exp_coll = VclType::List(Box::new(elem_pty.clone()));
                let (vcoll, _) = self.compile_term(coll, scope, names, Some(&exp_coll))?;
                Ok((
                    VclTerm::FoldUntil {
                        coll: Box::new(vcoll),
                        init: Box::new(vinit),
                        step_def,
                        env_args: venv,
                        origin: None,
                    },
                    def.ret_ty,
                ))
            }
            TermKind::ListFold {
                coll,
                init,
                step_callee,
                env_args,
            } => {
                let step_def = self.resolve_callee(step_callee)?;
                let def = self.defs_by_id[&step_def].clone();
                if def.params.len() < 2 || env_args.len() + 2 != def.params.len() {
                    return Err(VpfError::at(
                        format!(
                            "list_fold step '{}' expects {} env args, got {}",
                            def.name,
                            def.params.len().saturating_sub(2),
                            env_args.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut venv = Vec::with_capacity(env_args.len());
                for (a, (_, _, pty)) in env_args.iter().zip(&def.params[..env_args.len()]) {
                    let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
                    if &aty != pty {
                        return Err(VpfError::at(
                            format!("list_fold env arg mismatch: expected {pty}, got {aty}"),
                            a.pos.line,
                            a.pos.column,
                        ));
                    }
                    venv.push(at);
                }
                let acc_pty = &def.params[env_args.len()].2;
                let elem_pty = &def.params[env_args.len() + 1].2;
                let (vinit, ity) = self.compile_term(init, scope, names, Some(acc_pty))?;
                if &ity != acc_pty {
                    return Err(VpfError::at(
                        format!("list_fold init mismatch: expected {acc_pty}, got {ity}"),
                        init.pos.line,
                        init.pos.column,
                    ));
                }
                let exp_coll = VclType::List(Box::new(elem_pty.clone()));
                let (vcoll, _) = self.compile_term(coll, scope, names, Some(&exp_coll))?;
                Ok((
                    VclTerm::ListFold {
                        coll: Box::new(vcoll),
                        init: Box::new(vinit),
                        step_def,
                        env_args: venv,
                        origin: None,
                    },
                    def.ret_ty,
                ))
            }
            TermKind::ListMap {
                list,
                map_callee,
                env_args,
            } => {
                let map_def = self.resolve_callee(map_callee)?;
                let def = self.defs_by_id[&map_def].clone();
                if def.params.is_empty() || env_args.len() + 1 != def.params.len() {
                    return Err(VpfError::at(
                        format!(
                            "list_map fn '{}' expects {} env args, got {}",
                            def.name,
                            def.params.len().saturating_sub(1),
                            env_args.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut venv = Vec::with_capacity(env_args.len());
                for (a, (_, _, pty)) in env_args.iter().zip(&def.params[..env_args.len()]) {
                    let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
                    if &aty != pty {
                        return Err(VpfError::at(
                            format!("list_map env arg mismatch: expected {pty}, got {aty}"),
                            a.pos.line,
                            a.pos.column,
                        ));
                    }
                    venv.push(at);
                }
                let elem_pty = &def.params[env_args.len()].2;
                let exp_list = VclType::List(Box::new(elem_pty.clone()));
                let (vlist, lty) = self.compile_term(list, scope, names, Some(&exp_list))?;
                if lty != exp_list {
                    return Err(VpfError::at(
                        format!("list_map list mismatch: expected {exp_list}, got {lty}"),
                        list.pos.line,
                        list.pos.column,
                    ));
                }
                Ok((
                    VclTerm::ListMap {
                        list: Box::new(vlist),
                        map_def,
                        env_args: venv,
                        origin: None,
                    },
                    VclType::List(Box::new(def.ret_ty)),
                ))
            }
            TermKind::ListFilter {
                list,
                pred_callee,
                env_args,
            } => {
                let pred_def = self.resolve_callee(pred_callee)?;
                let def = self.defs_by_id[&pred_def].clone();
                if def.params.is_empty() || env_args.len() + 1 != def.params.len() {
                    return Err(VpfError::at(
                        format!(
                            "list_filter pred '{}' expects {} env args, got {}",
                            def.name,
                            def.params.len().saturating_sub(1),
                            env_args.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut venv = Vec::with_capacity(env_args.len());
                for (a, (_, _, pty)) in env_args.iter().zip(&def.params[..env_args.len()]) {
                    let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
                    if &aty != pty {
                        return Err(VpfError::at(
                            format!("list_filter env arg mismatch: expected {pty}, got {aty}"),
                            a.pos.line,
                            a.pos.column,
                        ));
                    }
                    venv.push(at);
                }
                let elem_pty = &def.params[env_args.len()].2;
                let exp_list = VclType::List(Box::new(elem_pty.clone()));
                let (vlist, lty) = self.compile_term(list, scope, names, Some(&exp_list))?;
                if lty != exp_list {
                    return Err(VpfError::at(
                        format!("list_filter list mismatch: expected {exp_list}, got {lty}"),
                        list.pos.line,
                        list.pos.column,
                    ));
                }
                Ok((
                    VclTerm::ListFilter {
                        list: Box::new(vlist),
                        pred_def,
                        env_args: venv,
                        origin: None,
                    },
                    exp_list,
                ))
            }
            TermKind::MapMapValues {
                map,
                map_callee,
                env_args,
            } => {
                let map_def = self.resolve_callee(map_callee)?;
                let def = self.defs_by_id[&map_def].clone();
                if def.params.len() < 2 || env_args.len() + 2 != def.params.len() {
                    return Err(VpfError::at(
                        format!(
                            "map_map_values fn '{}' expects {} env args, got {}",
                            def.name,
                            def.params.len().saturating_sub(2),
                            env_args.len()
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                let mut venv = Vec::with_capacity(env_args.len());
                for (a, (_, _, pty)) in env_args.iter().zip(&def.params[..env_args.len()]) {
                    let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
                    if &aty != pty {
                        return Err(VpfError::at(
                            format!("map_map_values env arg mismatch: expected {pty}, got {aty}"),
                            a.pos.line,
                            a.pos.column,
                        ));
                    }
                    venv.push(at);
                }
                let key_pty = def.params[env_args.len()].2.clone();
                let val_pty = def.params[env_args.len() + 1].2.clone();
                let exp_map = VclType::Map(Box::new(key_pty.clone()), Box::new(val_pty));
                let (vmap, mty) = self.compile_term(map, scope, names, Some(&exp_map))?;
                if mty != exp_map {
                    return Err(VpfError::at(
                        format!("map_map_values map mismatch: expected {exp_map}, got {mty}"),
                        map.pos.line,
                        map.pos.column,
                    ));
                }
                Ok((
                    VclTerm::MapMapValues {
                        map: Box::new(vmap),
                        map_def,
                        env_args: venv,
                        origin: None,
                    },
                    VclType::Map(Box::new(key_pty), Box::new(def.ret_ty)),
                ))
            }
        }
    }

    fn compile_def_call(
        &mut self,
        def_id: DefId,
        args: &[TermExpr],
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        pos: SpanPos,
    ) -> Result<(VclTerm, VclType), VpfError> {
        let def = self.defs_by_id[&def_id].clone();
        if args.len() != def.params.len() {
            return Err(VpfError::at(
                format!(
                    "function '{}' expects {} arguments, got {}",
                    def.name,
                    def.params.len(),
                    args.len()
                ),
                pos.line,
                pos.column,
            ));
        }
        let mut vargs = Vec::with_capacity(args.len());
        for (a, (_, pname, pty)) in args.iter().zip(&def.params) {
            let (at, aty) = self.compile_term(a, scope, names, Some(pty))?;
            if &aty != pty {
                return Err(VpfError::at(
                    format!(
                        "argument '{pname}' to '{}' type mismatch: expected {pty}, got {aty}",
                        def.name
                    ),
                    a.pos.line,
                    a.pos.column,
                ));
            }
            vargs.push(at);
        }
        Ok((
            VclTerm::Call {
                callee: def_id,
                args: vargs,
                origin: None,
            },
            def.ret_ty,
        ))
    }

    fn try_compile_builtin_call(
        &mut self,
        name: &str,
        args: &[TermExpr],
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        expected: Option<&VclType>,
        pos: SpanPos,
    ) -> Result<Option<(VclTerm, VclType)>, VpfError> {
        let expect_arity = |n: usize| -> Result<(), VpfError> {
            if args.len() != n {
                Err(VpfError::at(
                    format!(
                        "built-in '{name}' expects {n} argument(s), got {}",
                        args.len()
                    ),
                    pos.line,
                    pos.column,
                ))
            } else {
                Ok(())
            }
        };

        match name {
            "list_sum" => {
                expect_arity(1)?;
                let exp_l = VclType::List(Box::new(VclType::Int));
                let (l, ty) = self.compile_term(&args[0], scope, names, Some(&exp_l))?;
                if ty != exp_l {
                    return Err(VpfError::at(
                        format!("list_sum expects List<Int>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListSumInt { list: Box::new(l) },
                        origin: None,
                    },
                    VclType::Int,
                )))
            }
            "list_len" => {
                expect_arity(1)?;
                let (l, ty) = self.compile_term(&args[0], scope, names, None)?;
                if !matches!(ty, VclType::List(_)) {
                    return Err(VpfError::at(
                        format!("list_len expects List<T>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListLen { list: Box::new(l) },
                        origin: None,
                    },
                    VclType::Int,
                )))
            }
            "list_concat" => {
                expect_arity(2)?;
                let (a, aty) = self.compile_term(&args[0], scope, names, expected)?;
                let (b, bty) = self.compile_term(&args[1], scope, names, Some(&aty))?;
                if !matches!(aty, VclType::List(_)) || aty != bty {
                    return Err(VpfError::at(
                        format!("list_concat expects matching List<T>, got {aty} and {bty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListConcat {
                            lhs: Box::new(a),
                            rhs: Box::new(b),
                        },
                        origin: None,
                    },
                    aty,
                )))
            }
            "list_get" => {
                expect_arity(2)?;
                let (l, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::List(elem_ty) = ty else {
                    return Err(VpfError::at(
                        format!("list_get expects List<T>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (idx, ity) = self.compile_term(&args[1], scope, names, Some(&VclType::Int))?;
                if ity != VclType::Int {
                    return Err(VpfError::at(
                        format!("list_get index expects Int, got {ity}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListGet {
                            list: Box::new(l),
                            index: Box::new(idx),
                        },
                        origin: None,
                    },
                    VclType::Option(elem_ty),
                )))
            }
            "list_contains" => {
                expect_arity(2)?;
                let (l, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::List(elem_ty) = ty else {
                    return Err(VpfError::at(
                        format!("list_contains expects List<T>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (e, ety) = self.compile_term(&args[1], scope, names, Some(&elem_ty))?;
                if ety != *elem_ty {
                    return Err(VpfError::at(
                        format!("list_contains elem mismatch: expected {elem_ty}, got {ety}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListContains {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin: None,
                    },
                    VclType::Bool,
                )))
            }
            "list_push" => {
                expect_arity(2)?;
                let (l, ty) = self.compile_term(&args[0], scope, names, expected)?;
                let VclType::List(elem_ty) = ty.clone() else {
                    return Err(VpfError::at(
                        format!("list_push expects List<T>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (e, ety) = self.compile_term(&args[1], scope, names, Some(&elem_ty))?;
                if ety != *elem_ty {
                    return Err(VpfError::at(
                        format!("list_push elem mismatch: expected {elem_ty}, got {ety}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::ListPush {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin: None,
                    },
                    ty,
                )))
            }
            "map_values" => {
                expect_arity(1)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::Map(_, vty) = ty else {
                    return Err(VpfError::at(
                        format!("map_values expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapValues { map: Box::new(m) },
                        origin: None,
                    },
                    VclType::List(vty),
                )))
            }
            "map_keys" => {
                expect_arity(1)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::Map(kty, _) = ty else {
                    return Err(VpfError::at(
                        format!("map_keys expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapKeys { map: Box::new(m) },
                        origin: None,
                    },
                    VclType::List(kty),
                )))
            }
            "map_len" => {
                expect_arity(1)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, None)?;
                if !matches!(ty, VclType::Map(_, _)) {
                    return Err(VpfError::at(
                        format!("map_len expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapLen { map: Box::new(m) },
                        origin: None,
                    },
                    VclType::Int,
                )))
            }
            "map_contains" => {
                expect_arity(2)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::Map(kty, _) = ty else {
                    return Err(VpfError::at(
                        format!("map_contains expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (k, kt) = self.compile_term(&args[1], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!("map_contains key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    VclType::Bool,
                )))
            }
            "map_get" => {
                expect_arity(2)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::Map(kty, vty) = ty else {
                    return Err(VpfError::at(
                        format!("map_get expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (k, kt) = self.compile_term(&args[1], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!("map_get key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapGet {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    VclType::Option(vty),
                )))
            }
            "map_set" => {
                expect_arity(3)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, expected)?;
                let VclType::Map(kty, vty) = ty.clone() else {
                    return Err(VpfError::at(
                        format!("map_set expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (k, kt) = self.compile_term(&args[1], scope, names, Some(&kty))?;
                let (v, vt) = self.compile_term(&args[2], scope, names, Some(&vty))?;
                if kt != *kty || vt != *vty {
                    return Err(VpfError::at(
                        format!("map_set args mismatch: expected ({kty}, {vty}), got ({kt}, {vt})"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(m),
                            key: Box::new(k),
                            val: Box::new(v),
                        },
                        origin: None,
                    },
                    ty,
                )))
            }
            "map_remove" => {
                expect_arity(2)?;
                let (m, ty) = self.compile_term(&args[0], scope, names, expected)?;
                let VclType::Map(kty, _) = ty.clone() else {
                    return Err(VpfError::at(
                        format!("map_remove expects Map<K, V>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let (k, kt) = self.compile_term(&args[1], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!("map_remove key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok(Some((
                    VclTerm::Container {
                        op: VclContainerOp::MapRemove {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    ty,
                )))
            }
            "checked_value" => {
                expect_arity(1)?;
                let (c, ty) = self.compile_term(&args[0], scope, names, None)?;
                let VclType::Checked { inner, .. } = ty else {
                    return Err(VpfError::at(
                        format!("checked_value expects Checked<T, P>, got {ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                Ok(Some((
                    VclTerm::CheckedValue {
                        expr: Box::new(c),
                        origin: None,
                    },
                    *inner,
                )))
            }
            _ => Ok(None),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_method_call(
        &mut self,
        recv: VclTerm,
        rty: VclType,
        method: &str,
        args: &[TermExpr],
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        pos: SpanPos,
    ) -> Result<(VclTerm, VclType), VpfError> {
        match (rty, method) {
            (VclType::Map(_, vty), "values") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::MapValues {
                        map: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::List(vty),
            )),
            (VclType::Map(kty, _), "keys") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::MapKeys {
                        map: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::List(kty),
            )),
            (VclType::Map(_, _), "len") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::MapLen {
                        map: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::Int,
            )),
            (VclType::Map(kty, _), "contains") if args.len() == 1 => {
                let (k, kt) = self.compile_term(&args[0], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!(".contains key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(recv),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    VclType::Bool,
                ))
            }
            (VclType::Map(kty, vty), "get") if args.len() == 1 => {
                let (k, kt) = self.compile_term(&args[0], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!(".get key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::MapGet {
                            map: Box::new(recv),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    VclType::Option(vty),
                ))
            }
            (VclType::Map(kty, vty), "set") if args.len() == 2 => {
                let (k, kt) = self.compile_term(&args[0], scope, names, Some(&kty))?;
                let (v, vt) = self.compile_term(&args[1], scope, names, Some(&vty))?;
                if kt != *kty || vt != *vty {
                    return Err(VpfError::at(
                        format!(".set mismatch: expected ({kty}, {vty}), got ({kt}, {vt})"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(recv),
                            key: Box::new(k),
                            val: Box::new(v),
                        },
                        origin: None,
                    },
                    VclType::Map(kty, vty),
                ))
            }
            (VclType::Map(kty, vty), "remove") if args.len() == 1 => {
                let (k, kt) = self.compile_term(&args[0], scope, names, Some(&kty))?;
                if kt != *kty {
                    return Err(VpfError::at(
                        format!(".remove key mismatch: expected {kty}, got {kt}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::MapRemove {
                            map: Box::new(recv),
                            key: Box::new(k),
                        },
                        origin: None,
                    },
                    VclType::Map(kty, vty),
                ))
            }
            (VclType::List(elem_ty), "sum") if *elem_ty == VclType::Int && args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt {
                        list: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::Int,
            )),
            (VclType::List(_), "len") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::Int,
            )),
            (VclType::List(elem_ty), "contains") if args.len() == 1 => {
                let (e, ety) = self.compile_term(&args[0], scope, names, Some(&elem_ty))?;
                if ety != *elem_ty {
                    return Err(VpfError::at(
                        format!(".contains elem mismatch: expected {elem_ty}, got {ety}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::ListContains {
                            list: Box::new(recv),
                            elem: Box::new(e),
                        },
                        origin: None,
                    },
                    VclType::Bool,
                ))
            }
            (VclType::List(elem_ty), "push") if args.len() == 1 => {
                let (e, ety) = self.compile_term(&args[0], scope, names, Some(&elem_ty))?;
                if ety != *elem_ty {
                    return Err(VpfError::at(
                        format!(".push elem mismatch: expected {elem_ty}, got {ety}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::ListPush {
                            list: Box::new(recv),
                            elem: Box::new(e),
                        },
                        origin: None,
                    },
                    VclType::List(elem_ty),
                ))
            }
            (VclType::List(elem_ty), "get") if args.len() == 1 => {
                let (i, ity) = self.compile_term(&args[0], scope, names, Some(&VclType::Int))?;
                if ity != VclType::Int {
                    return Err(VpfError::at(
                        format!(".get index mismatch: expected Int, got {ity}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::ListGet {
                            list: Box::new(recv),
                            index: Box::new(i),
                        },
                        origin: None,
                    },
                    VclType::Option(elem_ty),
                ))
            }
            (VclType::Checked { inner, .. }, "value") if args.is_empty() => Ok((
                VclTerm::CheckedValue {
                    expr: Box::new(recv),
                    origin: None,
                },
                *inner,
            )),
            (VclType::Bytes, "len") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::BytesLen {
                        bytes: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::Int,
            )),
            (VclType::Bytes, "is_empty") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::BytesIsEmpty {
                        bytes: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::Bool,
            )),
            (VclType::Bytes, "get") if args.len() == 1 => {
                let (i, ity) = self.compile_term(&args[0], scope, names, Some(&VclType::Int))?;
                if ity != VclType::Int {
                    return Err(VpfError::at(
                        format!("Bytes::get index mismatch: expected Int, got {ity}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::BytesGet {
                            bytes: Box::new(recv),
                            index: Box::new(i),
                        },
                        origin: None,
                    },
                    VclType::Option(Box::new(VclType::U8)),
                ))
            }
            (VclType::Bytes, "slice") if args.len() == 2 => {
                let (s, sty) = self.compile_term(&args[0], scope, names, Some(&VclType::Int))?;
                let (e, ety) = self.compile_term(&args[1], scope, names, Some(&VclType::Int))?;
                if sty != VclType::Int || ety != VclType::Int {
                    return Err(VpfError::at(
                        format!(
                            "Bytes::slice bounds mismatch: expected (Int, Int), got ({sty}, {ety})"
                        ),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Container {
                        op: VclContainerOp::BytesSlice {
                            bytes: Box::new(recv),
                            start: Box::new(s),
                            end: Box::new(e),
                        },
                        origin: None,
                    },
                    VclType::Option(Box::new(VclType::Bytes)),
                ))
            }
            (VclType::Bytes, "to_list") if args.is_empty() => Ok((
                VclTerm::Container {
                    op: VclContainerOp::BytesToList {
                        bytes: Box::new(recv),
                    },
                    origin: None,
                },
                VclType::List(Box::new(VclType::U8)),
            )),
            (VclType::Bytes, "eq") if args.len() == 1 => {
                let (o, oty) = self.compile_term(&args[0], scope, names, Some(&VclType::Bytes))?;
                if oty != VclType::Bytes {
                    return Err(VpfError::at(
                        format!("Bytes::eq arg mismatch: expected Bytes, got {oty}"),
                        pos.line,
                        pos.column,
                    ));
                }
                Ok((
                    VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(recv),
                        rhs: Box::new(o),
                        origin: None,
                    },
                    VclType::Bool,
                ))
            }
            (ty, m) => Err(VpfError::at(
                format!(
                    "unsupported method '.{m}' with {} arg(s) on type {ty}",
                    args.len()
                ),
                pos.line,
                pos.column,
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_path_call(
        &mut self,
        ns: &str,
        method: &str,
        args: &[TermExpr],
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        pos: SpanPos,
    ) -> Result<(VclTerm, VclType), VpfError> {
        if ns == "Bytes" {
            return match method {
                "empty" => {
                    if !args.is_empty() {
                        return Err(VpfError::at(
                            format!("Bytes::empty expects 0 args, got {}", args.len()),
                            pos.line,
                            pos.column,
                        ));
                    }
                    Ok((VclTerm::bytes_lit(Vec::new()), VclType::Bytes))
                }
                "from_list" => {
                    if args.len() != 1 {
                        return Err(VpfError::at(
                            format!("Bytes::from_list expects 1 arg, got {}", args.len()),
                            pos.line,
                            pos.column,
                        ));
                    }
                    let u8_list = VclType::List(Box::new(VclType::U8));
                    let (lt, lty) = self.compile_term(&args[0], scope, names, Some(&u8_list))?;
                    if lty != u8_list {
                        return Err(VpfError::at(
                            format!("Bytes::from_list expects List<u8>, got {lty}"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    Ok((
                        VclTerm::Container {
                            op: VclContainerOp::BytesFromList { list: Box::new(lt) },
                            origin: None,
                        },
                        VclType::Bytes,
                    ))
                }
                _ => Err(VpfError::at(
                    format!("unknown `Bytes` path function '{ns}::{method}'"),
                    pos.line,
                    pos.column,
                )),
            };
        }
        let spec = match (ns, method) {
            ("u8", "to_u32") => Some((VclType::U8, VclType::U32, false)),
            ("u8", "to_u64") => Some((VclType::U8, VclType::U64, false)),
            ("u8", "to_i64") => Some((VclType::U8, VclType::I64, false)),
            ("u8", "to_int") => Some((VclType::U8, VclType::Int, false)),
            ("u32", "to_u64") => Some((VclType::U32, VclType::U64, false)),
            ("u32", "to_i64") => Some((VclType::U32, VclType::I64, false)),
            ("u32", "to_int") => Some((VclType::U32, VclType::Int, false)),
            ("u64", "to_int") => Some((VclType::U64, VclType::Int, false)),
            ("i64", "to_int") => Some((VclType::I64, VclType::Int, false)),
            ("Int" | "int", "try_to_i64") => Some((VclType::Int, VclType::I64, true)),
            ("Int" | "int", "try_to_u64") => Some((VclType::Int, VclType::U64, true)),
            ("Int" | "int", "try_to_u32") => Some((VclType::Int, VclType::U32, true)),
            ("Int" | "int", "try_to_u8") => Some((VclType::Int, VclType::U8, true)),
            ("i64", "try_to_u64") => Some((VclType::I64, VclType::U64, true)),
            ("i64", "try_to_u32") => Some((VclType::I64, VclType::U32, true)),
            ("i64", "try_to_u8") => Some((VclType::I64, VclType::U8, true)),
            ("u64", "try_to_i64") => Some((VclType::U64, VclType::I64, true)),
            ("u64", "try_to_u32") => Some((VclType::U64, VclType::U32, true)),
            ("u64", "try_to_u8") => Some((VclType::U64, VclType::U8, true)),
            ("u32", "try_to_u8") => Some((VclType::U32, VclType::U8, true)),
            _ => None,
        };
        let Some((from_ty, to_ty, checked)) = spec else {
            return Err(VpfError::at(
                format!("unknown path function '{ns}::{method}'"),
                pos.line,
                pos.column,
            ));
        };
        if args.len() != 1 {
            return Err(VpfError::at(
                format!("{ns}::{method} expects 1 arg, got {}", args.len()),
                pos.line,
                pos.column,
            ));
        }
        let (et, actual_ty) = self.compile_term(&args[0], scope, names, Some(&from_ty))?;
        if actual_ty != from_ty {
            return Err(VpfError::at(
                format!("{ns}::{method} expects {from_ty}, got {actual_ty}"),
                pos.line,
                pos.column,
            ));
        }
        let ret_ty = if checked {
            VclType::Option(Box::new(to_ty.clone()))
        } else {
            to_ty.clone()
        };
        Ok((
            VclTerm::IntCast {
                expr: Box::new(et),
                from_ty,
                to_ty,
                checked,
                origin: None,
            },
            ret_ty,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_checked_construct(
        &mut self,
        target: &CheckedTargetAst,
        is_check: bool,
        arg: &TermExpr,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<String, VarId>,
        expected: Option<&VclType>,
        pos: SpanPos,
    ) -> Result<(VclTerm, VclType), VpfError> {
        let checked_ty = match target {
            CheckedTargetAst::Explicit { inner, pred, pos } => {
                self.resolve_type(&TypeExpr::Checked {
                    inner: inner.clone(),
                    pred: pred.clone(),
                    pos: *pos,
                })?
            }
            CheckedTargetAst::Alias(alias, apos) => {
                let ty = self.type_aliases.get(alias).cloned().ok_or_else(|| {
                    VpfError::at(
                        format!(
                            "unknown Checked type alias '{alias}' (declare `type {alias} = Checked<T, P>;` in proof_module)"
                        ),
                        apos.line,
                        apos.column,
                    )
                })?;
                if !matches!(ty, VclType::Checked { .. }) {
                    return Err(VpfError::at(
                        format!("type alias '{alias}' resolves to {ty}, expected Checked<T, P>"),
                        apos.line,
                        apos.column,
                    ));
                }
                ty
            }
            CheckedTargetAst::Inferred => {
                if is_check {
                    match expected {
                        Some(VclType::Option(inner_opt))
                            if matches!(inner_opt.as_ref(), VclType::Checked { .. }) =>
                        {
                            (**inner_opt).clone()
                        }
                        _ => {
                            return Err(VpfError::at(
                                "cannot infer `Checked<T, P>` type for `Checked::check(...)`; use `Checked::<T, P>::check(...)` or `<Alias>::check(...)`",
                                pos.line,
                                pos.column,
                            ));
                        }
                    }
                } else {
                    match expected {
                        Some(cty @ VclType::Checked { .. }) => cty.clone(),
                        _ => {
                            return Err(VpfError::at(
                                "cannot infer `Checked<T, P>` type for `Checked::from_proved(...)`; use `Checked::<T, P>::from_proved(...)` or `<Alias>::from_proved(...)`",
                                pos.line,
                                pos.column,
                            ));
                        }
                    }
                }
            }
        };

        let VclType::Checked { inner, pred } = &checked_ty else {
            unreachable!("checked_ty is guaranteed to be VclType::Checked")
        };
        let (varg, actual_ty) = self.compile_term(arg, scope, names, Some(inner))?;
        if &actual_ty != inner.as_ref() {
            return Err(VpfError::at(
                format!(
                    "Checked::{} argument type mismatch: expected {inner}, got {actual_ty}",
                    if is_check { "check" } else { "from_proved" }
                ),
                arg.pos.line,
                arg.pos.column,
            ));
        }

        if is_check {
            Ok((
                VclTerm::CheckedCheck {
                    inner_ty: (**inner).clone(),
                    pred: *pred,
                    expr: Box::new(varg),
                    origin: None,
                },
                VclType::Option(Box::new(checked_ty)),
            ))
        } else {
            Ok((
                VclTerm::CheckedFromProved {
                    site_id: 0,
                    inner_ty: (**inner).clone(),
                    pred: *pred,
                    expr: Box::new(varg),
                    origin: None,
                },
                checked_ty,
            ))
        }
    }

    fn resolve_enum_variant(
        &self,
        enum_name: Option<&str>,
        variant_name: &str,
        expected: Option<&VclType>,
        pos: SpanPos,
    ) -> Result<(EnumId, usize, Option<VclType>), VpfError> {
        if let Some(en) = enum_name {
            let &eid = self.enums_by_name.get(en).ok_or_else(|| {
                VpfError::at(format!("unknown enum '{en}'"), pos.line, pos.column)
            })?;
            let edecl = &self.enums_by_id[&eid];
            let (vidx, (_, pty)) = edecl
                .variants
                .iter()
                .enumerate()
                .find(|(_, (vn, _))| vn == variant_name)
                .ok_or_else(|| {
                    VpfError::at(
                        format!("enum '{en}' has no variant '{variant_name}'"),
                        pos.line,
                        pos.column,
                    )
                })?;
            return Ok((eid, vidx, pty.clone()));
        }
        if let Some(VclType::Enum(eid)) = expected
            && let Some(edecl) = self.enums_by_id.get(eid)
            && let Some((vidx, (_, pty))) = edecl
                .variants
                .iter()
                .enumerate()
                .find(|(_, (vn, _))| vn == variant_name)
        {
            return Ok((*eid, vidx, pty.clone()));
        }
        match self.unique_variants.get(variant_name) {
            Some(Some(res)) => Ok(res.clone()),
            Some(None) => Err(VpfError::at(
                format!("ambiguous variant '{variant_name}'; qualify with `Enum::{variant_name}`"),
                pos.line,
                pos.column,
            )),
            None => Err(VpfError::at(
                format!("unknown enum variant '{variant_name}'"),
                pos.line,
                pos.column,
            )),
        }
    }

    fn compile_pattern(
        &mut self,
        pat: &PatternExpr,
        scrut_ty: &VclType,
        scope: &mut BTreeMap<VarId, VclType>,
        names: &mut BTreeMap<String, VarId>,
        pos: SpanPos,
    ) -> Result<VclPattern, VpfError> {
        match pat {
            PatternExpr::Wildcard => Ok(VclPattern::Wildcard),
            PatternExpr::UnitLit => Ok(VclPattern::Lit(VclValue::Unit)),
            PatternExpr::BoolLit(b) => Ok(VclPattern::Lit(VclValue::Bool(*b))),
            PatternExpr::IntLit(n) => Ok(VclPattern::Lit(VclValue::Int(n.clone()))),
            PatternExpr::I64Lit(i) => Ok(VclPattern::Lit(VclValue::I64(*i))),
            PatternExpr::U64Lit(u) => Ok(VclPattern::Lit(VclValue::U64(*u))),
            PatternExpr::U32Lit(u) => Ok(VclPattern::Lit(VclValue::U32(*u))),
            PatternExpr::U8Lit(u) => Ok(VclPattern::Lit(VclValue::U8(*u))),
            PatternExpr::BytesLit(b) => Ok(VclPattern::Lit(VclValue::Bytes(b.clone()))),
            PatternExpr::Bind(name) => {
                // Disambiguate nullary enum variant (e.g. `Reject`) vs variable binding
                if let VclType::Enum(eid) = scrut_ty
                    && let Some(edecl) = self.enums_by_id.get(eid)
                    && let Some((vidx, (_, None))) = edecl
                        .variants
                        .iter()
                        .enumerate()
                        .find(|(_, (vn, _))| vn == name)
                {
                    return Ok(VclPattern::EnumVariant {
                        enum_id: *eid,
                        variant_idx: vidx,
                        payload: None,
                    });
                }
                let vid = self.fresh_var()?;
                scope.insert(vid, scrut_ty.clone());
                names.insert(name.clone(), vid);
                Ok(VclPattern::Bind(vid))
            }
            PatternExpr::Tuple(ps) => {
                let VclType::Tuple(ts) = scrut_ty else {
                    return Err(VpfError::at(
                        format!("tuple pattern does not match {scrut_ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                if ps.len() != ts.len() {
                    return Err(VpfError::at(
                        "tuple pattern arity mismatch",
                        pos.line,
                        pos.column,
                    ));
                }
                let mut out = Vec::with_capacity(ps.len());
                for (p, t) in ps.iter().zip(ts) {
                    out.push(self.compile_pattern(p, t, scope, names, pos)?);
                }
                Ok(VclPattern::Tuple(out))
            }
            PatternExpr::OptionSome(inner) => {
                let VclType::Option(ety) = scrut_ty else {
                    return Err(VpfError::at(
                        format!("Some pattern requires Option, got {scrut_ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let p = self.compile_pattern(inner, ety, scope, names, pos)?;
                Ok(VclPattern::OptionSome(Box::new(p)))
            }
            PatternExpr::OptionNone => Ok(VclPattern::OptionNone),
            PatternExpr::StepContinue(inner) => {
                let VclType::Step { state_ty, .. } = scrut_ty else {
                    return Err(VpfError::at(
                        format!("Continue pattern requires Step, got {scrut_ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let p = self.compile_pattern(inner, state_ty, scope, names, pos)?;
                Ok(VclPattern::StepContinue(Box::new(p)))
            }
            PatternExpr::StepReturn(inner) => {
                let VclType::Step { ret_ty, .. } = scrut_ty else {
                    return Err(VpfError::at(
                        format!("Return pattern requires Step, got {scrut_ty}"),
                        pos.line,
                        pos.column,
                    ));
                };
                let p = self.compile_pattern(inner, ret_ty, scope, names, pos)?;
                Ok(VclPattern::StepReturn(Box::new(p)))
            }
            PatternExpr::EnumVariant {
                enum_name,
                variant_name,
                payload,
                pos: epos,
            } => {
                let (eid, vidx, expected_pty) = self.resolve_enum_variant(
                    enum_name.as_deref(),
                    variant_name,
                    Some(scrut_ty),
                    *epos,
                )?;
                let vpayload = match (expected_pty, payload) {
                    (None, None) => None,
                    (Some(pty), Some(inner)) => Some(Box::new(
                        self.compile_pattern(inner, &pty, scope, names, *epos)?,
                    )),
                    _ => {
                        return Err(VpfError::at(
                            format!("pattern payload arity mismatch for variant '{variant_name}'"),
                            epos.line,
                            epos.column,
                        ));
                    }
                };
                Ok(VclPattern::EnumVariant {
                    enum_id: eid,
                    variant_idx: vidx,
                    payload: vpayload,
                })
            }
        }
    }

    fn infer_vcl_type(&self, term: &VclTerm, scope: &BTreeMap<VarId, VclType>) -> Option<VclType> {
        match term {
            VclTerm::Lit { value, .. } => Some(value.ty()),
            VclTerm::Var { id, .. } => scope.get(id).cloned(),
            VclTerm::Let { var, ty, body, .. } => {
                let mut inner = scope.clone();
                inner.insert(*var, ty.clone());
                self.infer_vcl_type(body, &inner)
            }
            VclTerm::Unary { op, expr, .. } => match op {
                VclUnaryOp::Neg => self.infer_vcl_type(expr, scope),
                VclUnaryOp::Not => Some(VclType::Bool),
            },
            VclTerm::Binary { op, lhs, .. } => match op {
                VclBinOp::Eq
                | VclBinOp::Ne
                | VclBinOp::Lt
                | VclBinOp::Le
                | VclBinOp::Gt
                | VclBinOp::Ge => Some(VclType::Bool),
                VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul | VclBinOp::Div | VclBinOp::Mod => {
                    self.infer_vcl_type(lhs, scope)
                }
            },
            VclTerm::If { then_branch, .. } => self.infer_vcl_type(then_branch, scope),
            VclTerm::Call { callee, .. } => self.defs_by_id.get(callee).map(|d| d.ret_ty.clone()),
            VclTerm::TupleLit { items, .. } => {
                let mut tys = Vec::with_capacity(items.len());
                for i in items {
                    tys.push(self.infer_vcl_type(i, scope)?);
                }
                Some(VclType::Tuple(tys))
            }
            VclTerm::TupleProj { tuple, index, .. } => {
                let VclType::Tuple(ts) = self.infer_vcl_type(tuple, scope)? else {
                    return None;
                };
                ts.get(*index).cloned()
            }
            VclTerm::SomeLit { elem_ty, .. } | VclTerm::NoneLit { elem_ty, .. } => {
                Some(VclType::Option(Box::new(elem_ty.clone())))
            }
            VclTerm::ListLit { elem_ty, .. } => Some(VclType::List(Box::new(elem_ty.clone()))),
            VclTerm::ListCons { tail, .. } => self.infer_vcl_type(tail, scope),
            VclTerm::MapLit { key_ty, val_ty, .. } => Some(VclType::Map(
                Box::new(key_ty.clone()),
                Box::new(val_ty.clone()),
            )),
            VclTerm::StructLit { id, .. } => Some(VclType::Struct(*id)),
            VclTerm::FieldProj {
                base, field_idx, ..
            } => {
                let VclType::Struct(sid) = self.infer_vcl_type(base, scope)? else {
                    return None;
                };
                self.structs_by_id
                    .get(&sid)?
                    .fields
                    .get(*field_idx)
                    .map(|(_, t)| t.clone())
            }
            VclTerm::EnumLit { id, .. } => Some(VclType::Enum(*id)),
            VclTerm::StepContinue {
                ret_ty, state_ty, ..
            }
            | VclTerm::StepReturn {
                ret_ty, state_ty, ..
            } => Some(VclType::Step {
                ret_ty: Box::new(ret_ty.clone()),
                state_ty: Box::new(state_ty.clone()),
            }),
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                let sty = self.infer_vcl_type(scrutinee, scope)?;
                let arm = arms.first()?;
                let mut inner = scope.clone();
                self.bind_pattern_types(&arm.pattern, &sty, &mut inner);
                self.infer_vcl_type(&arm.body, &inner)
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListConcat { lhs, .. } => self.infer_vcl_type(lhs, scope),
                VclContainerOp::ListLen { .. }
                | VclContainerOp::ListSumInt { .. }
                | VclContainerOp::MapLen { .. } => Some(VclType::Int),
                VclContainerOp::ListContains { .. } | VclContainerOp::MapContains { .. } => {
                    Some(VclType::Bool)
                }
                VclContainerOp::ListPush { list, .. } => self.infer_vcl_type(list, scope),
                VclContainerOp::ListGet { list, .. } => {
                    let VclType::List(e) = self.infer_vcl_type(list, scope)? else {
                        return None;
                    };
                    Some(VclType::Option(e))
                }
                VclContainerOp::MapGet { map, .. } => {
                    let VclType::Map(_, v) = self.infer_vcl_type(map, scope)? else {
                        return None;
                    };
                    Some(VclType::Option(v))
                }
                VclContainerOp::MapSet { map, .. } | VclContainerOp::MapRemove { map, .. } => {
                    self.infer_vcl_type(map, scope)
                }
                VclContainerOp::MapKeys { map } => {
                    let VclType::Map(k, _) = self.infer_vcl_type(map, scope)? else {
                        return None;
                    };
                    Some(VclType::List(k))
                }
                VclContainerOp::MapValues { map } => {
                    let VclType::Map(_, v) = self.infer_vcl_type(map, scope)? else {
                        return None;
                    };
                    Some(VclType::List(v))
                }
                VclContainerOp::BytesLen { .. } => Some(VclType::Int),
                VclContainerOp::BytesIsEmpty { .. } => Some(VclType::Bool),
                VclContainerOp::BytesGet { .. } => Some(VclType::Option(Box::new(VclType::U8))),
                VclContainerOp::BytesSlice { .. } => {
                    Some(VclType::Option(Box::new(VclType::Bytes)))
                }
                VclContainerOp::BytesToList { .. } => Some(VclType::List(Box::new(VclType::U8))),
                VclContainerOp::BytesFromList { .. } => Some(VclType::Bytes),
            },
            VclTerm::FoldUntil { step_def, .. } | VclTerm::ListFold { step_def, .. } => {
                self.defs_by_id.get(step_def).map(|d| d.ret_ty.clone())
            }
            VclTerm::ListMap { map_def, .. } => self
                .defs_by_id
                .get(map_def)
                .map(|d| VclType::List(Box::new(d.ret_ty.clone()))),
            VclTerm::ListFilter { list, .. } => self.infer_vcl_type(list, scope),
            VclTerm::MapMapValues { map, map_def, .. } => {
                let VclType::Map(k, _) = self.infer_vcl_type(map, scope)? else {
                    return None;
                };
                let v = self.defs_by_id.get(map_def)?.ret_ty.clone();
                Some(VclType::Map(k, Box::new(v)))
            }
            VclTerm::CheckedCheck { inner_ty, pred, .. } => {
                Some(VclType::Option(Box::new(VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred: *pred,
                })))
            }
            VclTerm::CheckedFromProved { inner_ty, pred, .. } => Some(VclType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred: *pred,
            }),
            VclTerm::CheckedValue { expr, .. } => {
                let VclType::Checked { inner, .. } = self.infer_vcl_type(expr, scope)? else {
                    return None;
                };
                Some(*inner)
            }
            VclTerm::IntCast { to_ty, checked, .. } => Some(if *checked {
                VclType::Option(Box::new(to_ty.clone()))
            } else {
                to_ty.clone()
            }),
        }
    }

    fn bind_pattern_types(
        &self,
        pat: &VclPattern,
        ty: &VclType,
        scope: &mut BTreeMap<VarId, VclType>,
    ) {
        match (pat, ty) {
            (VclPattern::Bind(vid), _) => {
                scope.insert(*vid, ty.clone());
            }
            (VclPattern::Tuple(ps), VclType::Tuple(ts)) => {
                for (p, t) in ps.iter().zip(ts) {
                    self.bind_pattern_types(p, t, scope);
                }
            }
            (VclPattern::OptionSome(p), VclType::Option(e)) => {
                self.bind_pattern_types(p, e, scope);
            }
            (VclPattern::StepContinue(p), VclType::Step { state_ty, .. }) => {
                self.bind_pattern_types(p, state_ty, scope);
            }
            (VclPattern::StepReturn(p), VclType::Step { ret_ty, .. }) => {
                self.bind_pattern_types(p, ret_ty, scope);
            }
            (
                VclPattern::EnumVariant {
                    enum_id,
                    variant_idx,
                    payload: Some(p),
                },
                _,
            ) => {
                if let Some(edecl) = self.enums_by_id.get(enum_id)
                    && let Some((_, Some(pty))) = edecl.variants.get(*variant_idx)
                {
                    self.bind_pattern_types(p, pty, scope);
                }
            }
            _ => {}
        }
    }

    // -------------------------------------------------------------------------
    // Tactic Compiler (strictly lowers to primitive `vouch_kernel::ProofStep`)
    // -------------------------------------------------------------------------

    #[inline(never)]
    fn compile_tactic_block(
        &mut self,
        tactics: &[Tactic],
        initial_state: &ProofState,
        block_pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let mut state = initial_state.clone();
        let mut frames: Vec<WrapFrame> = Vec::new();
        let mut idx = 0usize;

        let closing_step = loop {
            let Some(first) = tactics.get(idx) else {
                return Err(VpfError::at(
                    "incomplete proof block: remaining goal not discharged",
                    block_pos.line,
                    block_pos.column,
                ));
            };
            let rest = &tactics[idx + 1..];
            let pos = first.pos;

            match &first.kind {
                TacticKind::Assume(h) => {
                    ensure_closing(rest, "assume", pos)?;
                    let hprop = state.hyps.get(h).ok_or_else(|| {
                        VpfError::at(format!("unknown hypothesis '{h}'"), pos.line, pos.column)
                    })?;
                    break adapt_proof_to_goal(ProofStep::Assume(h.clone()), hprop, &state.goal);
                }

                TacticKind::Refl => {
                    ensure_closing(rest, "refl", pos)?;
                    break self.prove_refl_goal(&state.goal, pos)?;
                }

                TacticKind::EvalEq => {
                    ensure_closing(rest, "eval_eq", pos)?;
                    break match &state.goal {
                        VclProp::Eq(lhs, rhs) => ProofStep::EvalEq {
                            lhs: lhs.clone(),
                            rhs: rhs.clone(),
                        },
                        VclProp::BoolTrue(t) => {
                            ProofStep::BoolTrueIntro(Box::new(ProofStep::EvalEq {
                                lhs: t.clone(),
                                rhs: VclTerm::bool_lit(true),
                            }))
                        }
                        _ => {
                            return Err(VpfError::at(
                                "eval_eq requires an Eq or BoolTrue goal",
                                pos.line,
                                pos.column,
                            ));
                        }
                    };
                }

                TacticKind::Intro(names_list) => {
                    self.step_intro(&mut state, &mut frames, names_list, pos)?;
                    idx += 1;
                }

                TacticKind::SplitAnd { left, right } => {
                    ensure_closing(rest, "split_and", pos)?;
                    break self.compile_split_and(&state, left, right, pos)?;
                }

                TacticKind::DestructAnd {
                    hyp,
                    left_name,
                    right_name,
                } => {
                    self.step_destruct_and(
                        &mut state,
                        &mut frames,
                        hyp,
                        left_name,
                        right_name,
                        pos,
                    )?;
                    idx += 1;
                }

                TacticKind::Have { name, prop, proof } => {
                    let vprop = self.compile_prop(prop, &state.scope, &state.names)?;
                    let mut sub_state = state.clone();
                    sub_state.goal = vprop.clone();
                    let sub_proof = self.compile_tactic_block(proof, &sub_state, pos)?;
                    state.hyps.insert(name.clone(), vprop.clone());
                    frames.push(WrapFrame::Cut {
                        name: name.clone(),
                        prop: vprop,
                        proof: sub_proof,
                    });
                    idx += 1;
                }

                TacticKind::Specialize { hyp, args, as_name } => {
                    if let Some(done) = self.step_specialize(
                        &mut state,
                        &mut frames,
                        hyp,
                        args,
                        as_name.as_deref(),
                        rest.is_empty(),
                        pos,
                    )? {
                        break done;
                    }
                    idx += 1;
                }

                TacticKind::Mp {
                    imp_hyp,
                    ant_hyp,
                    as_name,
                } => {
                    if let Some(done) = self.step_mp(
                        &mut state,
                        &mut frames,
                        imp_hyp,
                        ant_hyp,
                        as_name.as_deref(),
                        rest.is_empty(),
                        pos,
                    )? {
                        break done;
                    }
                    idx += 1;
                }

                TacticKind::UseLemma {
                    name,
                    args,
                    as_name,
                } => {
                    let (lemma_step, lemma_prop) =
                        self.compile_lemma_invocation(name, args, &state, pos)?;
                    if rest.is_empty() && as_name.is_none() {
                        break adapt_proof_to_goal(lemma_step, &lemma_prop, &state.goal);
                    }
                    let out_name = as_name
                        .clone()
                        .unwrap_or_else(|| self.fresh_hyp_name("lemma"));
                    state.hyps.insert(out_name.clone(), lemma_prop.clone());
                    frames.push(WrapFrame::Cut {
                        name: out_name,
                        prop: lemma_prop,
                        proof: lemma_step,
                    });
                    idx += 1;
                }

                TacticKind::ApplyLemma { name, args } => {
                    ensure_closing(rest, "apply_lemma", pos)?;
                    let (lemma_step, lemma_prop) =
                        self.compile_lemma_invocation(name, args, &state, pos)?;
                    break adapt_proof_to_goal(lemma_step, &lemma_prop, &state.goal);
                }

                TacticKind::Unfold {
                    callee,
                    args,
                    precond_hyps,
                    as_name,
                    in_hyp,
                } => {
                    self.step_unfold(
                        &mut state,
                        &mut frames,
                        callee,
                        args,
                        precond_hyps,
                        as_name.as_deref(),
                        in_hyp.as_deref(),
                        pos,
                    )?;
                    idx += 1;
                }

                TacticKind::Reduce { fresh_hyps } => {
                    let allowed = check_allowed_fresh(&state, fresh_hyps, "reduce", pos)?;
                    if let Some(done) =
                        self.step_reduce_goal(&mut state, &mut frames, allowed, rest.is_empty())
                    {
                        break done;
                    }
                    idx += 1;
                }

                TacticKind::ReduceHyp { hyp, fresh_hyps } => {
                    let allowed = check_allowed_fresh(&state, fresh_hyps, "reduce_hyp", pos)?;
                    self.step_reduce_hyp(&mut state, &mut frames, hyp, allowed, pos)?;
                    idx += 1;
                }

                TacticKind::Rewrite {
                    hyp,
                    reverse,
                    in_hyp,
                } => {
                    self.step_rewrite(
                        &mut state,
                        &mut frames,
                        hyp,
                        *reverse,
                        in_hyp.as_deref(),
                        pos,
                    )?;
                    idx += 1;
                }

                TacticKind::BoolEqElim { hyp, as_name } => {
                    if let Some(done) = self.step_bool_eq_elim(
                        &mut state,
                        &mut frames,
                        hyp,
                        as_name.as_deref(),
                        rest.is_empty(),
                        pos,
                    )? {
                        break done;
                    }
                    idx += 1;
                }

                TacticKind::InjectCtor { hyp, as_name } => {
                    if let Some(done) = self.step_inject_ctor(
                        &mut state,
                        &mut frames,
                        hyp,
                        as_name.as_deref(),
                        rest.is_empty(),
                        pos,
                    )? {
                        break done;
                    }
                    idx += 1;
                }

                TacticKind::CaseSplit {
                    cond,
                    true_hyp,
                    then_tactics,
                    false_hyp,
                    else_tactics,
                } => {
                    ensure_closing(rest, "case_split", pos)?;
                    break self.compile_case_split(
                        &state,
                        cond,
                        true_hyp,
                        then_tactics,
                        false_hyp,
                        else_tactics,
                        pos,
                    )?;
                }

                TacticKind::MatchSplit { scrutinee, arms } => {
                    ensure_closing(rest, "match_split", pos)?;
                    break self.compile_match_split(&state, scrutinee, arms, pos)?;
                }

                TacticKind::ListInduct {
                    var,
                    base,
                    head_name,
                    tail_name,
                    ih_name,
                    step,
                } => {
                    ensure_closing(rest, "list_induct", pos)?;
                    break self.compile_list_induct(
                        &state, var, base, head_name, tail_name, ih_name, step, pos,
                    )?;
                }

                TacticKind::MapInduct {
                    var,
                    base,
                    rest_name,
                    key_name,
                    val_name,
                    fresh_name,
                    ih_name,
                    step,
                } => {
                    ensure_closing(rest, "map_induct", pos)?;
                    break self.compile_map_induct(
                        &state, var, base, rest_name, key_name, val_name, fresh_name, ih_name,
                        step, pos,
                    )?;
                }

                TacticKind::Lia { explicit_weights } => {
                    ensure_closing(rest, "lia", pos)?;
                    let weights = if let Some(explicit) = explicit_weights {
                        explicit.clone()
                    } else {
                        let scope_ref = &state.scope;
                        synthesize_lia_weights(&state.goal, &state.hyps, &|t| {
                            self.infer_vcl_type(t, scope_ref)
                        })
                        .map_err(|msg| VpfError::at(msg, pos.line, pos.column))?
                    };
                    break ProofStep::LinearArith {
                        goal: state.goal.clone(),
                        hyps: weights,
                    };
                }

                TacticKind::Contradiction { hyp_a, hyp_b } => {
                    ensure_closing(rest, "contradiction", pos)?;
                    if !state.hyps.contains_key(hyp_a) {
                        return Err(VpfError::at(
                            format!("contradiction references unknown hypothesis '{hyp_a}'"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    let hb = hyp_b.as_deref().unwrap_or(hyp_a.as_str());
                    if !state.hyps.contains_key(hb) {
                        return Err(VpfError::at(
                            format!("contradiction references unknown hypothesis '{hb}'"),
                            pos.line,
                            pos.column,
                        ));
                    }
                    break ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume(hyp_a.clone())),
                        hyp_b: Box::new(ProofStep::Assume(hb.to_string())),
                        target: state.goal.clone(),
                    };
                }

                TacticKind::CheckedPred { term, as_name } => {
                    let (vt, ty) = self.compile_term(term, &state.scope, &state.names, None)?;
                    let VclType::Checked { pred, .. } = ty else {
                        return Err(VpfError::at(
                            format!("checked_pred expects a term of type Checked<T, P>, got {ty}"),
                            pos.line,
                            pos.column,
                        ));
                    };
                    let step = ProofStep::CheckedPred(vt.clone());
                    let derived_prop = VclProp::BoolTrue(VclTerm::Call {
                        callee: pred,
                        args: vec![VclTerm::CheckedValue {
                            expr: Box::new(vt),
                            origin: None,
                        }],
                        origin: None,
                    });
                    if rest.is_empty() && as_name.is_none() {
                        break adapt_proof_to_goal(step, &derived_prop, &state.goal);
                    }
                    let out_name = as_name.clone().unwrap_or_else(|| "h_checked".to_string());
                    state.hyps.insert(out_name.clone(), derived_prop.clone());
                    frames.push(WrapFrame::Cut {
                        name: out_name,
                        prop: derived_prop,
                        proof: step,
                    });
                    idx += 1;
                }
            }
        };

        Ok(unwind_frames(closing_step, frames))
    }

    #[inline(never)]
    fn step_intro(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        names_list: &[String],
        pos: SpanPos,
    ) -> Result<(), VpfError> {
        for name in names_list {
            match state.goal.clone() {
                VclProp::Forall { var, ty, body } => {
                    let fresh_vid = self.fresh_var()?;
                    let new_goal = try_subst_prop(&body, var, &VclTerm::var(fresh_vid))
                        .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
                    state.scope.insert(fresh_vid, ty.clone());
                    state.names.insert(name.clone(), fresh_vid);
                    state.goal = new_goal;
                    frames.push(WrapFrame::ForallIntro(fresh_vid, ty));
                }
                VclProp::Implies(ant, cons) => {
                    state.hyps.insert(name.clone(), (*ant).clone());
                    state.goal = *cons;
                    frames.push(WrapFrame::ImplIntro(name.clone(), *ant));
                }
                _ => {
                    return Err(VpfError::at(
                        format!("`intro {name}` requires a `forall` or `==>` goal"),
                        pos.line,
                        pos.column,
                    ));
                }
            }
        }
        Ok(())
    }

    #[inline(never)]
    fn compile_split_and(
        &mut self,
        state: &ProofState,
        left: &[Tactic],
        right: &[Tactic],
        pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let VclProp::And(a, b) = &state.goal else {
            return Err(VpfError::at(
                "split_and requires a conjunction (`&&`) goal",
                pos.line,
                pos.column,
            ));
        };
        let mut left_state = state.clone();
        left_state.goal = (**a).clone();
        let mut right_state = state.clone();
        right_state.goal = (**b).clone();
        let p_left = self.compile_tactic_block(left, &left_state, pos)?;
        let p_right = self.compile_tactic_block(right, &right_state, pos)?;
        Ok(ProofStep::AndIntro(Box::new(p_left), Box::new(p_right)))
    }

    #[inline(never)]
    fn step_destruct_and(
        &self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        left_name: &str,
        right_name: &str,
        pos: SpanPos,
    ) -> Result<(), VpfError> {
        let hprop = state.hyps.get(hyp).ok_or_else(|| {
            VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
        })?;
        let VclProp::And(a, b) = hprop.clone() else {
            return Err(VpfError::at(
                format!("destruct_and requires '{hyp}' to be a conjunction (`&&`)"),
                pos.line,
                pos.column,
            ));
        };
        state.hyps.insert(left_name.to_string(), (*a).clone());
        state.hyps.insert(right_name.to_string(), (*b).clone());
        frames.push(WrapFrame::Cut {
            name: left_name.to_string(),
            prop: *a,
            proof: ProofStep::AndElimLeft(Box::new(ProofStep::Assume(hyp.to_string()))),
        });
        frames.push(WrapFrame::Cut {
            name: right_name.to_string(),
            prop: *b,
            proof: ProofStep::AndElimRight(Box::new(ProofStep::Assume(hyp.to_string()))),
        });
        Ok(())
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn step_specialize(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        args: &[TermExpr],
        as_name: Option<&str>,
        is_last: bool,
        pos: SpanPos,
    ) -> Result<Option<ProofStep>, VpfError> {
        let mut cur_prop = state
            .hyps
            .get(hyp)
            .ok_or_else(|| {
                VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
            })?
            .clone();
        let mut cur_proof = ProofStep::Assume(hyp.to_string());

        for arg in args {
            match cur_prop {
                VclProp::Forall { var, ty, body } => {
                    let (w, wty) = self.compile_term(arg, &state.scope, &state.names, Some(&ty))?;
                    if wty != ty {
                        return Err(VpfError::at(
                            format!("specialize witness type mismatch: expected {ty}, got {wty}"),
                            arg.pos.line,
                            arg.pos.column,
                        ));
                    }
                    cur_prop = try_subst_prop(&body, var, &w)
                        .map_err(|e| VpfError::at(e.to_string(), arg.pos.line, arg.pos.column))?;
                    cur_proof = ProofStep::ForallElim {
                        forall_proof: Box::new(cur_proof),
                        witness: w,
                    };
                }
                VclProp::Implies(ant, cons) => {
                    let TermKind::Var(ant_h) = &arg.kind else {
                        return Err(VpfError::at(
                            "specialize for `==>` expects a hypothesis name",
                            arg.pos.line,
                            arg.pos.column,
                        ));
                    };
                    let ant_prop = state.hyps.get(ant_h).ok_or_else(|| {
                        VpfError::at(
                            format!("unknown hypothesis '{ant_h}'"),
                            arg.pos.line,
                            arg.pos.column,
                        )
                    })?;
                    let adapted_ant =
                        adapt_proof_to_goal(ProofStep::Assume(ant_h.clone()), ant_prop, &ant);
                    cur_proof = ProofStep::ModusPonens {
                        imp: Box::new(cur_proof),
                        ant: Box::new(adapted_ant),
                    };
                    cur_prop = *cons;
                }
                _ => {
                    return Err(VpfError::at(
                        format!("cannot specialize non-forall/implication hypothesis '{hyp}'"),
                        arg.pos.line,
                        arg.pos.column,
                    ));
                }
            }
        }

        if is_last && as_name.is_none() {
            return Ok(Some(adapt_proof_to_goal(cur_proof, &cur_prop, &state.goal)));
        }
        let out_name = as_name
            .map(ToString::to_string)
            .unwrap_or_else(|| self.fresh_hyp_name("spec"));
        state.hyps.insert(out_name.clone(), cur_prop.clone());
        frames.push(WrapFrame::Cut {
            name: out_name,
            prop: cur_prop,
            proof: cur_proof,
        });
        Ok(None)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn step_mp(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        imp_hyp: &str,
        ant_hyp: &str,
        as_name: Option<&str>,
        is_last: bool,
        pos: SpanPos,
    ) -> Result<Option<ProofStep>, VpfError> {
        let imp_prop = state.hyps.get(imp_hyp).ok_or_else(|| {
            VpfError::at(
                format!("unknown hypothesis '{imp_hyp}'"),
                pos.line,
                pos.column,
            )
        })?;
        let VclProp::Implies(ant, cons) = imp_prop.clone() else {
            return Err(VpfError::at(
                format!("mp requires '{imp_hyp}' to be an implication (`==>`)"),
                pos.line,
                pos.column,
            ));
        };
        let ant_prop = state.hyps.get(ant_hyp).ok_or_else(|| {
            VpfError::at(
                format!("unknown hypothesis '{ant_hyp}'"),
                pos.line,
                pos.column,
            )
        })?;
        let ant_step = adapt_proof_to_goal(ProofStep::Assume(ant_hyp.to_string()), ant_prop, &ant);
        let mp_step = ProofStep::ModusPonens {
            imp: Box::new(ProofStep::Assume(imp_hyp.to_string())),
            ant: Box::new(ant_step),
        };
        if is_last && as_name.is_none() {
            return Ok(Some(adapt_proof_to_goal(mp_step, &cons, &state.goal)));
        }
        let out_name = as_name
            .map(ToString::to_string)
            .unwrap_or_else(|| self.fresh_hyp_name("mp"));
        state.hyps.insert(out_name.clone(), (*cons).clone());
        frames.push(WrapFrame::Cut {
            name: out_name,
            prop: *cons,
            proof: mp_step,
        });
        Ok(None)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn step_unfold(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        callee: &CalleeRef,
        args: &[TermExpr],
        precond_hyps: &[String],
        as_name: Option<&str>,
        in_hyp: Option<&str>,
        pos: SpanPos,
    ) -> Result<(), VpfError> {
        let def_id = self.resolve_callee(callee)?;
        let def = self.defs_by_id[&def_id].clone();
        if args.len() != def.params.len() {
            return Err(VpfError::at(
                format!(
                    "unfold '{}' arity mismatch: expected {}, got {}",
                    def.name,
                    def.params.len(),
                    args.len()
                ),
                pos.line,
                pos.column,
            ));
        }
        let mut vargs = Vec::with_capacity(args.len());
        let mut subst = BTreeMap::new();
        for (a, (vid, pname, pty)) in args.iter().zip(&def.params) {
            let (at, aty) = self.compile_term(a, &state.scope, &state.names, Some(pty))?;
            if &aty != pty {
                return Err(VpfError::at(
                    format!(
                        "unfold '{}' arg '{pname}' mismatch: expected {pty}, got {aty}",
                        def.name
                    ),
                    a.pos.line,
                    a.pos.column,
                ));
            }
            subst.insert(*vid, at.clone());
            vargs.push(at);
        }

        let mut precond_proofs = Vec::new();
        if let Some(req) = &def.requires {
            let expected_req = try_subst_term_many(req, &subst)
                .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
            if let Some(hname) = precond_hyps.first() {
                precond_proofs.push(ProofStep::Assume(hname.clone()));
            } else if let Some((hname, _)) = state.hyps.iter().find(|(_, hp)| {
                matches!(
                    unwrap_bool_prop(hp),
                    Some((t, true)) if terms_alpha_eq(&t, &expected_req)
                )
            }) {
                precond_proofs.push(ProofStep::Assume(hname.clone()));
            }
        } else {
            for h in precond_hyps {
                precond_proofs.push(ProofStep::Assume(h.clone()));
            }
        }

        let call_term = VclTerm::Call {
            callee: def_id,
            args: vargs.clone(),
            origin: None,
        };
        let unfolded_term = try_subst_term_many(&def.body, &subst)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let eq_prop = VclProp::Eq(call_term.clone(), unfolded_term.clone());
        let unfold_step = ProofStep::DefUnfold {
            callee: def_id,
            args: vargs,
            precond_proofs,
        };

        if let Some(hname) = as_name {
            state.hyps.insert(hname.to_string(), eq_prop.clone());
            frames.push(WrapFrame::Cut {
                name: hname.to_string(),
                prop: eq_prop,
                proof: unfold_step,
            });
            return Ok(());
        }

        if let Some(target_h) = in_hyp {
            let old_h = state
                .hyps
                .get(target_h)
                .ok_or_else(|| {
                    VpfError::at(
                        format!("unknown hypothesis '{target_h}'"),
                        pos.line,
                        pos.column,
                    )
                })?
                .clone();
            let new_h = replace_free_term_in_prop(&old_h, &call_term, &unfolded_term);
            state.hyps.insert(target_h.to_string(), new_h.clone());
            frames.push(WrapFrame::Cut {
                name: target_h.to_string(),
                prop: new_h.clone(),
                proof: ProofStep::Rewrite {
                    eq_proof: Box::new(unfold_step),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ProofStep::Assume(target_h.to_string())),
                    result_prop: new_h,
                },
            });
            return Ok(());
        }

        let new_goal = replace_free_term_in_prop(&state.goal, &call_term, &unfolded_term);
        if props_alpha_eq(&new_goal, &state.goal) {
            let hname = self.fresh_hyp_name("unfold");
            state.hyps.insert(hname.clone(), eq_prop.clone());
            frames.push(WrapFrame::Cut {
                name: hname,
                prop: eq_prop,
                proof: unfold_step,
            });
        } else {
            let old_goal = std::mem::replace(&mut state.goal, new_goal);
            frames.push(WrapFrame::Rewrite {
                eq_proof: unfold_step,
                dir: RewriteDir::RightToLeft,
                result_prop: old_goal,
            });
        }
        Ok(())
    }

    #[inline(never)]
    fn step_bool_eq_elim(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        as_name: Option<&str>,
        is_last: bool,
        pos: SpanPos,
    ) -> Result<Option<ProofStep>, VpfError> {
        let hprop = state.hyps.get(hyp).ok_or_else(|| {
            VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
        })?;
        let Some((
            VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs,
                rhs,
                ..
            },
            true,
        )) = unwrap_bool_prop(hprop)
        else {
            return Err(VpfError::at(
                format!(
                    "bool_eq_elim requires '{hyp}' to be `(a == b) == true` or `BoolTrue(a == b)`"
                ),
                pos.line,
                pos.column,
            ));
        };
        let eq_prop = VclProp::Eq(*lhs, *rhs);
        let step = ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hyp.to_string())));
        if is_last && as_name.is_none() {
            return Ok(Some(adapt_proof_to_goal(step, &eq_prop, &state.goal)));
        }
        let out_name = as_name.unwrap_or(hyp).to_string();
        state.hyps.insert(out_name.clone(), eq_prop.clone());
        frames.push(WrapFrame::Cut {
            name: out_name,
            prop: eq_prop,
            proof: step,
        });
        Ok(None)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn compile_case_split(
        &mut self,
        state: &ProofState,
        cond: &TermExpr,
        true_hyp: &str,
        then_tactics: &[Tactic],
        false_hyp: &str,
        else_tactics: &[Tactic],
        pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let (vcond, cty) =
            self.compile_term(cond, &state.scope, &state.names, Some(&VclType::Bool))?;
        if cty != VclType::Bool {
            return Err(VpfError::at(
                format!("case_split condition must be Bool, got {cty}"),
                pos.line,
                pos.column,
            ));
        }
        let mut then_state = state.clone();
        then_state.hyps.insert(
            true_hyp.to_string(),
            VclProp::Eq(vcond.clone(), VclTerm::bool_lit(true)),
        );
        let then_proof = self.compile_tactic_block(then_tactics, &then_state, pos)?;

        let mut else_state = state.clone();
        else_state.hyps.insert(
            false_hyp.to_string(),
            VclProp::Eq(vcond.clone(), VclTerm::bool_lit(false)),
        );
        let else_proof = self.compile_tactic_block(else_tactics, &else_state, pos)?;

        Ok(ProofStep::CaseSplit {
            cond: vcond,
            true_hyp: true_hyp.to_string(),
            then_proof: Box::new(then_proof),
            false_hyp: false_hyp.to_string(),
            else_proof: Box::new(else_proof),
        })
    }

    #[inline(never)]
    fn compile_match_split(
        &mut self,
        state: &ProofState,
        scrutinee: &TermExpr,
        arms: &[MatchSplitArmAst],
        _pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let (vscrut, sty) = self.compile_term(scrutinee, &state.scope, &state.names, None)?;
        let mut varms = Vec::with_capacity(arms.len());
        for arm in arms {
            let mut arm_state = state.clone();
            let vpat = self.compile_pattern(
                &arm.pattern,
                &sty,
                &mut arm_state.scope,
                &mut arm_state.names,
                arm.pos,
            )?;
            let ctor_term = self.pattern_to_ctor_term(&vpat, &sty, arm.pos)?;
            arm_state.hyps.insert(
                arm.eq_hyp_name.clone(),
                VclProp::Eq(vscrut.clone(), ctor_term),
            );
            let arm_proof = self.compile_tactic_block(&arm.tactics, &arm_state, arm.pos)?;
            varms.push(MatchSplitArm {
                pattern: vpat,
                eq_hyp_name: arm.eq_hyp_name.clone(),
                proof: arm_proof,
            });
        }
        Ok(ProofStep::MatchSplit {
            scrutinee: vscrut,
            arms: varms,
        })
    }

    fn compile_lemma_invocation(
        &mut self,
        name: &str,
        args: &[TermExpr],
        state: &ProofState,
        pos: SpanPos,
    ) -> Result<(ProofStep, VclProp), VpfError> {
        let sig =
            self.lemma_sigs.get(name).cloned().ok_or_else(|| {
                VpfError::at(format!("unknown lemma '{name}'"), pos.line, pos.column)
            })?;
        if args.len() != sig.params.len() {
            return Err(VpfError::at(
                format!(
                    "lemma '{name}' arity mismatch: expected {}, got {}",
                    sig.params.len(),
                    args.len()
                ),
                pos.line,
                pos.column,
            ));
        }
        let mut vargs = Vec::with_capacity(args.len());
        let mut subst = BTreeMap::new();
        for (a, (vid, pname, pty)) in args.iter().zip(&sig.params) {
            let (at, aty) = self.compile_term(a, &state.scope, &state.names, Some(pty))?;
            if &aty != pty {
                return Err(VpfError::at(
                    format!("lemma '{name}' arg '{pname}' mismatch: expected {pty}, got {aty}"),
                    a.pos.line,
                    a.pos.column,
                ));
            }
            subst.insert(*vid, at.clone());
            vargs.push(at);
        }
        let inst_prop = try_subst_prop_many(&sig.statement, &subst)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        Ok((
            ProofStep::UseLemma {
                name: name.to_string(),
                args: vargs,
            },
            inst_prop,
        ))
    }

    fn prove_refl_goal(&self, goal: &VclProp, pos: SpanPos) -> Result<ProofStep, VpfError> {
        match goal {
            VclProp::Eq(a, b) if terms_alpha_eq(a, b) => Ok(ProofStep::Refl(a.clone())),
            VclProp::BoolTrue(VclTerm::Lit {
                value: VclValue::Bool(true),
                ..
            }) => Ok(ProofStep::BoolTrueIntro(Box::new(ProofStep::Refl(
                VclTerm::bool_lit(true),
            )))),
            VclProp::BoolTrue(
                t @ VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs,
                    rhs,
                    ..
                },
            ) if terms_alpha_eq(lhs, rhs) => {
                Ok(ProofStep::BoolTrueIntro(Box::new(ProofStep::StepReduce {
                    from: t.clone(),
                    to: VclTerm::bool_lit(true),
                    rule: ReduceRule::BoolEqRefl,
                })))
            }
            VclProp::Eq(
                t @ VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs,
                    rhs,
                    ..
                },
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            ) if terms_alpha_eq(lhs, rhs) => Ok(ProofStep::StepReduce {
                from: t.clone(),
                to: VclTerm::bool_lit(true),
                rule: ReduceRule::BoolEqRefl,
            }),
            _ => Err(VpfError::at(
                "refl does not match current goal",
                pos.line,
                pos.column,
            )),
        }
    }

    #[inline(never)]
    fn step_rewrite(
        &self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        reverse: bool,
        in_hyp: Option<&str>,
        pos: SpanPos,
    ) -> Result<(), VpfError> {
        let hprop = state
            .hyps
            .get(hyp)
            .ok_or_else(|| {
                VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
            })?
            .clone();

        let target_prop_ref = if let Some(th) = in_hyp {
            state.hyps.get(th).ok_or_else(|| {
                VpfError::at(format!("unknown hypothesis '{th}'"), pos.line, pos.column)
            })?
        } else {
            &state.goal
        };

        let (eq_proof, l, r) = match &hprop {
            VclProp::Eq(lhs, rhs) => {
                let bool_eq_inner = match (lhs, rhs) {
                    (
                        VclTerm::Binary {
                            op: VclBinOp::Eq,
                            lhs: a,
                            rhs: b,
                            ..
                        },
                        VclTerm::Lit {
                            value: VclValue::Bool(true),
                            ..
                        },
                    ) => Some(((**a).clone(), (**b).clone())),
                    _ => None,
                };
                if let Some((a, b)) = bool_eq_inner {
                    if !reverse {
                        let try_direct = replace_free_term_in_prop(target_prop_ref, lhs, rhs);
                        if !props_alpha_eq(&try_direct, target_prop_ref) {
                            (ProofStep::Assume(hyp.to_string()), lhs.clone(), rhs.clone())
                        } else {
                            (
                                ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hyp.to_string()))),
                                a,
                                b,
                            )
                        }
                    } else {
                        let try_elim = replace_free_term_in_prop(target_prop_ref, &b, &a);
                        if !props_alpha_eq(&try_elim, target_prop_ref) {
                            (
                                ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hyp.to_string()))),
                                a,
                                b,
                            )
                        } else {
                            (ProofStep::Assume(hyp.to_string()), lhs.clone(), rhs.clone())
                        }
                    }
                } else {
                    (ProofStep::Assume(hyp.to_string()), lhs.clone(), rhs.clone())
                }
            }
            VclProp::BoolTrue(VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs,
                rhs,
                ..
            }) => (
                ProofStep::BoolEqElim(Box::new(ProofStep::Assume(hyp.to_string()))),
                (**lhs).clone(),
                (**rhs).clone(),
            ),
            VclProp::BoolTrue(t) => (
                ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(hyp.to_string()))),
                t.clone(),
                VclTerm::bool_lit(true),
            ),
            _ => {
                return Err(VpfError::at(
                    format!("rewrite hypothesis '{hyp}' is not an equality"),
                    pos.line,
                    pos.column,
                ));
            }
        };

        let (src, dst) = if reverse { (&r, &l) } else { (&l, &r) };

        if let Some(th) = in_hyp {
            let old_h = target_prop_ref.clone();
            let new_h = replace_free_term_in_prop(&old_h, src, dst);
            let dir = if reverse {
                RewriteDir::RightToLeft
            } else {
                RewriteDir::LeftToRight
            };
            state.hyps.insert(th.to_string(), new_h.clone());
            frames.push(WrapFrame::Cut {
                name: th.to_string(),
                prop: new_h.clone(),
                proof: ProofStep::Rewrite {
                    eq_proof: Box::new(eq_proof),
                    dir,
                    base_proof: Box::new(ProofStep::Assume(th.to_string())),
                    result_prop: new_h,
                },
            });
        } else {
            let new_goal = replace_free_term_in_prop(&state.goal, src, dst);
            let old_goal = std::mem::replace(&mut state.goal, new_goal);
            let dir = if reverse {
                RewriteDir::LeftToRight
            } else {
                RewriteDir::RightToLeft
            };
            frames.push(WrapFrame::Rewrite {
                eq_proof,
                dir,
                result_prop: old_goal,
            });
        }
        Ok(())
    }

    #[inline(never)]
    fn step_inject_ctor(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        as_name: Option<&str>,
        is_last: bool,
        pos: SpanPos,
    ) -> Result<Option<ProofStep>, VpfError> {
        let hprop = state
            .hyps
            .get(hyp)
            .ok_or_else(|| {
                VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
            })?
            .clone();
        let VclProp::Eq(lhs, rhs) = hprop else {
            return Err(VpfError::at(
                format!("inject_ctor requires '{hyp}' to be an Eq proposition"),
                pos.line,
                pos.column,
            ));
        };

        let hole_v = self.fresh_var()?;
        let x_v = self.fresh_var()?;

        let (a, b, template) = match (&lhs, &rhs) {
            (VclTerm::StepReturn { value: va, .. }, VclTerm::StepReturn { value: vb, .. }) => {
                let tmpl = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(hole_v)),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(x_v))),
                            guard: None,
                            body: VclTerm::var(x_v),
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Wildcard)),
                            guard: None,
                            body: (**va).clone(),
                        },
                    ],
                    origin: None,
                };
                ((**va).clone(), (**vb).clone(), tmpl)
            }
            (VclTerm::StepContinue { state: sa, .. }, VclTerm::StepContinue { state: sb, .. }) => {
                let tmpl = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(hole_v)),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(x_v))),
                            guard: None,
                            body: VclTerm::var(x_v),
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Wildcard)),
                            guard: None,
                            body: (**sa).clone(),
                        },
                    ],
                    origin: None,
                };
                ((**sa).clone(), (**sb).clone(), tmpl)
            }
            (VclTerm::SomeLit { value: va, .. }, VclTerm::SomeLit { value: vb, .. }) => {
                let tmpl = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(hole_v)),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::OptionSome(Box::new(VclPattern::Bind(x_v))),
                            guard: None,
                            body: VclTerm::var(x_v),
                        },
                        VclMatchArm {
                            pattern: VclPattern::OptionNone,
                            guard: None,
                            body: (**va).clone(),
                        },
                    ],
                    origin: None,
                };
                ((**va).clone(), (**vb).clone(), tmpl)
            }
            (
                VclTerm::EnumLit {
                    id: id1,
                    variant_idx: v1,
                    payload: Some(pa),
                    ..
                },
                VclTerm::EnumLit {
                    id: id2,
                    variant_idx: v2,
                    payload: Some(pb),
                    ..
                },
            ) if id1 == id2 && v1 == v2 => {
                let edecl = self.enums_by_id[id1].clone();
                let mut arms = Vec::with_capacity(edecl.variants.len());
                for (idx, (_, pty)) in edecl.variants.iter().enumerate() {
                    if idx == *v1 {
                        arms.push(VclMatchArm {
                            pattern: VclPattern::EnumVariant {
                                enum_id: *id1,
                                variant_idx: idx,
                                payload: Some(Box::new(VclPattern::Bind(x_v))),
                            },
                            guard: None,
                            body: VclTerm::var(x_v),
                        });
                    } else {
                        arms.push(VclMatchArm {
                            pattern: VclPattern::EnumVariant {
                                enum_id: *id1,
                                variant_idx: idx,
                                payload: pty.as_ref().map(|_| Box::new(VclPattern::Wildcard)),
                            },
                            guard: None,
                            body: (**pa).clone(),
                        });
                    }
                }
                let tmpl = VclTerm::Match {
                    scrutinee: Box::new(VclTerm::var(hole_v)),
                    arms,
                    origin: None,
                };
                ((**pa).clone(), (**pb).clone(), tmpl)
            }
            _ => {
                return Err(VpfError::at(
                    format!("inject_ctor cannot inject constructor equality in '{hyp}'"),
                    pos.line,
                    pos.column,
                ));
            }
        };

        let match_lhs = try_subst_term(&template, hole_v, &lhs)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let match_rhs = try_subst_term(&template, hole_v, &rhs)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let p_cong = ProofStep::Cong {
            template,
            holes: vec![(hole_v, ProofStep::Assume(hyp.to_string()))],
        };
        let p_lhs = ProofStep::StepReduce {
            from: match_lhs,
            to: a.clone(),
            rule: ReduceRule::MatchCtor,
        };
        let p_rhs = ProofStep::StepReduce {
            from: match_rhs,
            to: b.clone(),
            rule: ReduceRule::MatchCtor,
        };
        let eq_step = ProofStep::Trans(
            Box::new(ProofStep::Sym(Box::new(p_lhs))),
            Box::new(ProofStep::Trans(Box::new(p_cong), Box::new(p_rhs))),
        );
        let eq_prop = VclProp::Eq(a, b);

        if is_last && as_name.is_none() {
            return Ok(Some(adapt_proof_to_goal(eq_step, &eq_prop, &state.goal)));
        }
        let out_name = as_name
            .map(ToString::to_string)
            .unwrap_or_else(|| self.fresh_hyp_name("inj"));
        state.hyps.insert(out_name.clone(), eq_prop.clone());
        frames.push(WrapFrame::Cut {
            name: out_name,
            prop: eq_prop,
            proof: eq_step,
        });
        Ok(None)
    }

    fn pattern_to_ctor_term(
        &self,
        pat: &VclPattern,
        scrut_ty: &VclType,
        pos: SpanPos,
    ) -> Result<VclTerm, VpfError> {
        match (scrut_ty, pat) {
            (VclType::Bool, VclPattern::Lit(VclValue::Bool(b))) => Ok(VclTerm::bool_lit(*b)),
            (VclType::Option(ety), VclPattern::OptionNone) => Ok(VclTerm::NoneLit {
                elem_ty: (**ety).clone(),
                origin: None,
            }),
            (VclType::Option(ety), VclPattern::OptionSome(inner)) => Ok(VclTerm::SomeLit {
                elem_ty: (**ety).clone(),
                value: Box::new(self.irrefutable_pat_to_term(inner, ety, pos)?),
                origin: None,
            }),
            (VclType::Step { ret_ty, state_ty }, VclPattern::StepContinue(inner)) => {
                Ok(VclTerm::StepContinue {
                    ret_ty: (**ret_ty).clone(),
                    state_ty: (**state_ty).clone(),
                    state: Box::new(self.irrefutable_pat_to_term(inner, state_ty, pos)?),
                    origin: None,
                })
            }
            (VclType::Step { ret_ty, state_ty }, VclPattern::StepReturn(inner)) => {
                Ok(VclTerm::StepReturn {
                    ret_ty: (**ret_ty).clone(),
                    state_ty: (**state_ty).clone(),
                    value: Box::new(self.irrefutable_pat_to_term(inner, ret_ty, pos)?),
                    origin: None,
                })
            }
            (
                VclType::Enum(eid),
                VclPattern::EnumVariant {
                    enum_id,
                    variant_idx,
                    payload,
                },
            ) if eid == enum_id => {
                let edecl = &self.enums_by_id[eid];
                let (_, pty) = &edecl.variants[*variant_idx];
                let ctor_payload = match (pty, payload) {
                    (None, None) => None,
                    (Some(t), Some(inner)) => {
                        Some(Box::new(self.irrefutable_pat_to_term(inner, t, pos)?))
                    }
                    _ => {
                        return Err(VpfError::at(
                            "match_split enum payload mismatch",
                            pos.line,
                            pos.column,
                        ));
                    }
                };
                Ok(VclTerm::EnumLit {
                    id: *eid,
                    variant_idx: *variant_idx,
                    payload: ctor_payload,
                    origin: None,
                })
            }
            _ => Err(VpfError::at(
                format!("unsupported match_split constructor pattern for {scrut_ty}"),
                pos.line,
                pos.column,
            )),
        }
    }

    fn irrefutable_pat_to_term(
        &self,
        pat: &VclPattern,
        ty: &VclType,
        pos: SpanPos,
    ) -> Result<VclTerm, VpfError> {
        match pat {
            VclPattern::Bind(vid) => Ok(VclTerm::var(*vid)),
            VclPattern::Wildcard if *ty == VclType::Unit => Ok(VclTerm::unit_lit()),
            VclPattern::Lit(VclValue::Unit) if *ty == VclType::Unit => Ok(VclTerm::unit_lit()),
            VclPattern::Tuple(ps) => {
                let VclType::Tuple(ts) = ty else {
                    return Err(VpfError::at("tuple pattern mismatch", pos.line, pos.column));
                };
                let mut items = Vec::with_capacity(ps.len());
                for (p, t) in ps.iter().zip(ts) {
                    items.push(self.irrefutable_pat_to_term(p, t, pos)?);
                }
                Ok(VclTerm::TupleLit {
                    items,
                    origin: None,
                })
            }
            _ => Err(VpfError::at(
                "match_split wildcard payload on non-Unit type must bind a variable name",
                pos.line,
                pos.column,
            )),
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn compile_list_induct(
        &mut self,
        state: &ProofState,
        var: &str,
        base: &[Tactic],
        head_name: &str,
        tail_name: &str,
        ih_name: &str,
        step: &[Tactic],
        pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let (ind_var, elem_ty, predicate, wrap_witness) = if let VclProp::Forall {
            var: fv,
            ty: VclType::List(ety),
            body,
        } = &state.goal
        {
            (*fv, (**ety).clone(), (**body).clone(), None)
        } else {
            let &vid = state.names.get(var).ok_or_else(|| {
                VpfError::at(
                    format!("list_induct variable '{var}' not found in scope"),
                    pos.line,
                    pos.column,
                )
            })?;
            let Some(VclType::List(ety)) = state.scope.get(&vid).cloned() else {
                return Err(VpfError::at(
                    format!("list_induct variable '{var}' does not have List<T> type"),
                    pos.line,
                    pos.column,
                ));
            };
            let ind_v = self.fresh_var()?;
            let pred = try_subst_prop(&state.goal, vid, &VclTerm::var(ind_v))
                .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
            (ind_v, *ety, pred, Some(VclTerm::var(vid)))
        };

        let list_ty = VclType::List(Box::new(elem_ty.clone()));
        let nil_term = VclTerm::ListLit {
            elem_ty: elem_ty.clone(),
            items: vec![],
            origin: None,
        };

        let mut base_state = state.clone();
        base_state.goal = try_subst_prop(&predicate, ind_var, &nil_term)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let base_proof = self.compile_tactic_block(base, &base_state, pos)?;

        let head_var = self.fresh_var()?;
        let tail_var = self.fresh_var()?;
        let ih_prop = try_subst_prop(&predicate, ind_var, &VclTerm::var(tail_var))
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let cons_term = VclTerm::list_cons(VclTerm::var(head_var), VclTerm::var(tail_var));

        let mut step_state = state.clone();
        step_state.scope.insert(head_var, elem_ty.clone());
        step_state.scope.insert(tail_var, list_ty);
        step_state.names.insert(head_name.to_string(), head_var);
        step_state.names.insert(tail_name.to_string(), tail_var);
        step_state.hyps.insert(ih_name.to_string(), ih_prop);
        step_state.goal = try_subst_prop(&predicate, ind_var, &cons_term)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let step_proof = self.compile_tactic_block(step, &step_state, pos)?;

        let induct = ProofStep::ListInduct {
            var: ind_var,
            elem_ty,
            predicate,
            base: Box::new(base_proof),
            head_var,
            tail_var,
            ih_name: ih_name.to_string(),
            step: Box::new(step_proof),
        };

        Ok(match wrap_witness {
            Some(witness) => ProofStep::ForallElim {
                forall_proof: Box::new(induct),
                witness,
            },
            None => induct,
        })
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn compile_map_induct(
        &mut self,
        state: &ProofState,
        var: &str,
        base: &[Tactic],
        rest_name: &str,
        key_name: &str,
        val_name: &str,
        fresh_name: &str,
        ih_name: &str,
        step: &[Tactic],
        pos: SpanPos,
    ) -> Result<ProofStep, VpfError> {
        let (ind_var, key_ty, val_ty, predicate, wrap_witness) = if let VclProp::Forall {
            var: fv,
            ty: VclType::Map(kty, vty),
            body,
        } = &state.goal
        {
            (
                *fv,
                (**kty).clone(),
                (**vty).clone(),
                (**body).clone(),
                None,
            )
        } else {
            let &vid = state.names.get(var).ok_or_else(|| {
                VpfError::at(
                    format!("map_induct variable '{var}' not found in scope"),
                    pos.line,
                    pos.column,
                )
            })?;
            let Some(VclType::Map(kty, vty)) = state.scope.get(&vid).cloned() else {
                return Err(VpfError::at(
                    format!("map_induct variable '{var}' does not have Map<K, V> type"),
                    pos.line,
                    pos.column,
                ));
            };
            let ind_v = self.fresh_var()?;
            let pred = try_subst_prop(&state.goal, vid, &VclTerm::var(ind_v))
                .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
            (ind_v, *kty, *vty, pred, Some(VclTerm::var(vid)))
        };

        let map_ty = VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()));
        let empty_map = VclTerm::MapLit {
            key_ty: key_ty.clone(),
            val_ty: val_ty.clone(),
            entries: vec![],
            origin: None,
        };

        let mut base_state = state.clone();
        base_state.goal = try_subst_prop(&predicate, ind_var, &empty_map)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let base_proof = self.compile_tactic_block(base, &base_state, pos)?;

        let rest_var = self.fresh_var()?;
        let key_var = self.fresh_var()?;
        let val_var = self.fresh_var()?;
        let fresh_prop = VclProp::Eq(
            VclTerm::Container {
                op: VclContainerOp::MapContains {
                    map: Box::new(VclTerm::var(rest_var)),
                    key: Box::new(VclTerm::var(key_var)),
                },
                origin: None,
            },
            VclTerm::bool_lit(false),
        );
        let ih_prop = try_subst_prop(&predicate, ind_var, &VclTerm::var(rest_var))
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let ins_term = VclTerm::Container {
            op: VclContainerOp::MapSet {
                map: Box::new(VclTerm::var(rest_var)),
                key: Box::new(VclTerm::var(key_var)),
                val: Box::new(VclTerm::var(val_var)),
            },
            origin: None,
        };

        let mut step_state = state.clone();
        step_state.scope.insert(rest_var, map_ty);
        step_state.scope.insert(key_var, key_ty.clone());
        step_state.scope.insert(val_var, val_ty.clone());
        step_state.names.insert(rest_name.to_string(), rest_var);
        step_state.names.insert(key_name.to_string(), key_var);
        step_state.names.insert(val_name.to_string(), val_var);
        step_state.hyps.insert(fresh_name.to_string(), fresh_prop);
        step_state.hyps.insert(ih_name.to_string(), ih_prop);
        step_state.goal = try_subst_prop(&predicate, ind_var, &ins_term)
            .map_err(|e| VpfError::at(e.to_string(), pos.line, pos.column))?;
        let step_proof = self.compile_tactic_block(step, &step_state, pos)?;

        let induct = ProofStep::MapInduct {
            var: ind_var,
            key_ty,
            val_ty,
            predicate,
            base: Box::new(base_proof),
            rest_var,
            key_var,
            val_var,
            fresh_name: fresh_name.to_string(),
            ih_name: ih_name.to_string(),
            step: Box::new(step_proof),
        };

        Ok(match wrap_witness {
            Some(witness) => ProofStep::ForallElim {
                forall_proof: Box::new(induct),
                witness,
            },
            None => induct,
        })
    }

    // -------------------------------------------------------------------------
    // Sound Symbolic Reduction Engine (`reduce` & `reduce_hyp`)
    // -------------------------------------------------------------------------

    #[inline(never)]
    fn step_reduce_goal(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        allowed_fresh: Option<&[String]>,
        is_last: bool,
    ) -> Option<ProofStep> {
        match state.goal.clone() {
            VclProp::Eq(lhs, rhs) => {
                let lhs_red = self.reduce_term_full(&lhs, &state.scope, &state.hyps, allowed_fresh);
                let rhs_red = self.reduce_term_full(&rhs, &state.scope, &state.hyps, allowed_fresh);

                let new_lhs = lhs_red.as_ref().map(|(t, _)| t.clone()).unwrap_or(lhs);
                let new_rhs = rhs_red.as_ref().map(|(t, _)| t.clone()).unwrap_or(rhs);

                if let Some((_, p_lhs)) = lhs_red {
                    frames.push(WrapFrame::TransLeft(p_lhs));
                }
                if let Some((_, p_rhs)) = rhs_red {
                    frames.push(WrapFrame::TransRightSym(p_rhs));
                }
                if is_last && terms_alpha_eq(&new_lhs, &new_rhs) {
                    return Some(ProofStep::Refl(new_lhs));
                }
                state.goal = VclProp::Eq(new_lhs, new_rhs);
                None
            }
            VclProp::BoolTrue(t) => {
                let t_red = self.reduce_term_full(&t, &state.scope, &state.hyps, allowed_fresh);
                let new_t = t_red.as_ref().map(|(nt, _)| nt.clone()).unwrap_or(t);
                if is_last
                    && matches!(
                        new_t,
                        VclTerm::Lit {
                            value: VclValue::Bool(true),
                            ..
                        }
                    )
                {
                    return Some(match t_red {
                        Some((_, p_t)) => ProofStep::BoolTrueIntro(Box::new(p_t)),
                        None => ProofStep::BoolTrueIntro(Box::new(ProofStep::Refl(
                            VclTerm::bool_lit(true),
                        ))),
                    });
                }
                if let Some((_, p_t)) = t_red {
                    frames.push(WrapFrame::BoolTrueTrans(p_t));
                }
                state.goal = VclProp::BoolTrue(new_t);
                None
            }
            other => {
                let mut terms = Vec::new();
                collect_outer_terms_in_prop(&other, &mut terms);
                let mut cur_goal = other;
                for t in terms {
                    if let Some((nt, eq_p)) =
                        self.reduce_term_full(&t, &state.scope, &state.hyps, allowed_fresh)
                    {
                        let next_g = replace_free_term_in_prop(&cur_goal, &t, &nt);
                        if !props_alpha_eq(&next_g, &cur_goal) {
                            frames.push(WrapFrame::Rewrite {
                                eq_proof: eq_p,
                                dir: RewriteDir::RightToLeft,
                                result_prop: cur_goal,
                            });
                            cur_goal = next_g;
                        }
                    }
                }
                state.goal = cur_goal;
                None
            }
        }
    }

    #[inline(never)]
    fn step_reduce_hyp(
        &mut self,
        state: &mut ProofState,
        frames: &mut Vec<WrapFrame>,
        hyp: &str,
        allowed_fresh: Option<&[String]>,
        pos: SpanPos,
    ) -> Result<(), VpfError> {
        let old_h = state
            .hyps
            .get(hyp)
            .ok_or_else(|| {
                VpfError::at(format!("unknown hypothesis '{hyp}'"), pos.line, pos.column)
            })?
            .clone();

        let (new_h, red_proof) = match old_h {
            VclProp::Eq(lhs, rhs) => {
                let lhs_red = self.reduce_term_full(&lhs, &state.scope, &state.hyps, allowed_fresh);
                let rhs_red = self.reduce_term_full(&rhs, &state.scope, &state.hyps, allowed_fresh);
                let new_lhs = lhs_red.as_ref().map(|(t, _)| t.clone()).unwrap_or(lhs);
                let new_rhs = rhs_red.as_ref().map(|(t, _)| t.clone()).unwrap_or(rhs);

                let mut p = ProofStep::Assume(hyp.to_string());
                if let Some((_, p_lhs)) = lhs_red {
                    p = ProofStep::Trans(Box::new(ProofStep::Sym(Box::new(p_lhs))), Box::new(p));
                }
                if let Some((_, p_rhs)) = rhs_red {
                    p = ProofStep::Trans(Box::new(p), Box::new(p_rhs));
                }
                (VclProp::Eq(new_lhs, new_rhs), p)
            }
            VclProp::BoolTrue(t) => {
                let t_red = self.reduce_term_full(&t, &state.scope, &state.hyps, allowed_fresh);
                let new_t = t_red.as_ref().map(|(nt, _)| nt.clone()).unwrap_or(t);
                let p = match t_red {
                    Some((_, p_t)) => ProofStep::BoolTrueIntro(Box::new(ProofStep::Trans(
                        Box::new(ProofStep::Sym(Box::new(p_t))),
                        Box::new(ProofStep::BoolTrueElim(Box::new(ProofStep::Assume(
                            hyp.to_string(),
                        )))),
                    ))),
                    None => ProofStep::Assume(hyp.to_string()),
                };
                (VclProp::BoolTrue(new_t), p)
            }
            other => {
                let mut terms = Vec::new();
                collect_outer_terms_in_prop(&other, &mut terms);
                let mut cur_h = other;
                let mut cur_p = ProofStep::Assume(hyp.to_string());
                for t in terms {
                    if let Some((nt, eq_p)) =
                        self.reduce_term_full(&t, &state.scope, &state.hyps, allowed_fresh)
                    {
                        let next_h = replace_free_term_in_prop(&cur_h, &t, &nt);
                        if !props_alpha_eq(&next_h, &cur_h) {
                            cur_p = ProofStep::Rewrite {
                                eq_proof: Box::new(eq_p),
                                dir: RewriteDir::LeftToRight,
                                base_proof: Box::new(cur_p),
                                result_prop: next_h.clone(),
                            };
                            cur_h = next_h;
                        }
                    }
                }
                (cur_h, cur_p)
            }
        };

        state.hyps.insert(hyp.to_string(), new_h.clone());
        frames.push(WrapFrame::Cut {
            name: hyp.to_string(),
            prop: new_h,
            proof: red_proof,
        });
        Ok(())
    }

    /// Reduce `term` to normal form under `vouch-kernel`'s sound `StepReduce` rules (including M1-M3).
    /// Returns `Some((reduced_term, eq_proof))` if at least one reduction step fired, else `None`.
    fn reduce_term_full(
        &mut self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        allowed_fresh: Option<&[String]>,
    ) -> Option<(VclTerm, ProofStep)> {
        let mut pending_cuts: Vec<(String, VclProp, ProofStep)> = Vec::new();
        let mut fresh_cache: BTreeMap<(Vec<u8>, Vec<u8>), String> = BTreeMap::new();

        let mut cur = term.clone();
        let mut acc_proof: Option<ProofStep> = None;

        for _ in 0..32 {
            let Some((next, step_eq)) = self.reduce_term_pass(
                &cur,
                scope,
                hyps,
                allowed_fresh,
                &mut pending_cuts,
                &mut fresh_cache,
            ) else {
                break;
            };
            cur = next;
            acc_proof = Some(match acc_proof {
                None => step_eq,
                Some(prev) => ProofStep::Trans(Box::new(prev), Box::new(step_eq)),
            });
        }

        let mut proof = acc_proof?;
        for (cname, cprop, cproof) in pending_cuts.into_iter().rev() {
            proof = ProofStep::Cut {
                name: cname,
                prop: cprop,
                proof: Box::new(cproof),
                cont: Box::new(proof),
            };
        }
        Some((cur, proof))
    }

    fn reduce_term_pass(
        &mut self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        allowed_fresh: Option<&[String]>,
        pending_cuts: &mut Vec<(String, VclProp, ProofStep)>,
        fresh_cache: &mut BTreeMap<(Vec<u8>, Vec<u8>), String>,
    ) -> Option<(VclTerm, ProofStep)> {
        // 1. Reduce non-binder children first via `Cong`
        let child_res =
            self.reduce_children(term, scope, hyps, allowed_fresh, pending_cuts, fresh_cache);
        let (mid_term, mid_proof) = match child_res {
            Some((t, p)) => (t, Some(p)),
            None => (term.clone(), None),
        };

        // 2. Try one root `StepReduce` rule
        if let Some((final_term, root_step)) = self.reduce_root_once(
            &mid_term,
            scope,
            hyps,
            allowed_fresh,
            pending_cuts,
            fresh_cache,
        ) {
            let combined = match mid_proof {
                Some(p) => ProofStep::Trans(Box::new(p), Box::new(root_step)),
                None => root_step,
            };
            Some((final_term, combined))
        } else {
            mid_proof.map(|p| (mid_term, p))
        }
    }

    #[inline(never)]
    fn reduce_children(
        &mut self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        allowed_fresh: Option<&[String]>,
        pending_cuts: &mut Vec<(String, VclProp, ProofStep)>,
        fresh_cache: &mut BTreeMap<(Vec<u8>, Vec<u8>), String>,
    ) -> Option<(VclTerm, ProofStep)> {
        let mut holes: Vec<(VarId, ProofStep)> = Vec::new();
        let sub = |child: &VclTerm,
                   this: &mut Self,
                   holes: &mut Vec<(VarId, ProofStep)>,
                   pending_cuts: &mut Vec<(String, VclProp, ProofStep)>,
                   fresh_cache: &mut BTreeMap<(Vec<u8>, Vec<u8>), String>|
         -> (VclTerm, VclTerm) {
            if let Some((nc, eq_p)) =
                this.reduce_term_pass(child, scope, hyps, allowed_fresh, pending_cuts, fresh_cache)
                && let Some(hv) = this.try_fresh_var_opt()
            {
                holes.push((hv, eq_p));
                (VclTerm::var(hv), nc)
            } else {
                (child.clone(), child.clone())
            }
        };

        let (template, reduced) = match term {
            VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => return None,
            VclTerm::Let {
                var,
                ty,
                val,
                body,
                origin,
            } => {
                // Only reduce `val`, never cross the `let` binder into `body`.
                let (tv, nv) = sub(val, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::Let {
                        var: *var,
                        ty: ty.clone(),
                        val: Box::new(tv),
                        body: body.clone(),
                        origin: origin.clone(),
                    },
                    VclTerm::Let {
                        var: *var,
                        ty: ty.clone(),
                        val: Box::new(nv),
                        body: body.clone(),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::Unary { op, expr, origin } => {
                let (te, ne) = sub(expr, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::Unary {
                        op: *op,
                        expr: Box::new(te),
                        origin: origin.clone(),
                    },
                    VclTerm::Unary {
                        op: *op,
                        expr: Box::new(ne),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::Binary {
                op,
                lhs,
                rhs,
                origin,
            } => {
                let (tl, nl) = sub(lhs, self, &mut holes, pending_cuts, fresh_cache);
                let (tr, nr) = sub(rhs, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::Binary {
                        op: *op,
                        lhs: Box::new(tl),
                        rhs: Box::new(tr),
                        origin: origin.clone(),
                    },
                    VclTerm::Binary {
                        op: *op,
                        lhs: Box::new(nl),
                        rhs: Box::new(nr),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                origin,
            } => {
                let (tc, nc) = sub(cond, self, &mut holes, pending_cuts, fresh_cache);
                let (tt, nt) = sub(then_branch, self, &mut holes, pending_cuts, fresh_cache);
                let (te, ne) = sub(else_branch, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::If {
                        cond: Box::new(tc),
                        then_branch: Box::new(tt),
                        else_branch: Box::new(te),
                        origin: origin.clone(),
                    },
                    VclTerm::If {
                        cond: Box::new(nc),
                        then_branch: Box::new(nt),
                        else_branch: Box::new(ne),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::Call {
                callee,
                args,
                origin,
            } => {
                let mut targs = Vec::with_capacity(args.len());
                let mut nargs = Vec::with_capacity(args.len());
                for a in args {
                    let (ta, na) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    targs.push(ta);
                    nargs.push(na);
                }
                (
                    VclTerm::Call {
                        callee: *callee,
                        args: targs,
                        origin: origin.clone(),
                    },
                    VclTerm::Call {
                        callee: *callee,
                        args: nargs,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::TupleLit { items, origin } => {
                let mut ti = Vec::with_capacity(items.len());
                let mut ni = Vec::with_capacity(items.len());
                for i in items {
                    let (t, n) = sub(i, self, &mut holes, pending_cuts, fresh_cache);
                    ti.push(t);
                    ni.push(n);
                }
                (
                    VclTerm::TupleLit {
                        items: ti,
                        origin: origin.clone(),
                    },
                    VclTerm::TupleLit {
                        items: ni,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::TupleProj {
                tuple,
                index,
                origin,
            } => {
                let (tt, nt) = sub(tuple, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::TupleProj {
                        tuple: Box::new(tt),
                        index: *index,
                        origin: origin.clone(),
                    },
                    VclTerm::TupleProj {
                        tuple: Box::new(nt),
                        index: *index,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::SomeLit {
                elem_ty,
                value,
                origin,
            } => {
                let (tv, nv) = sub(value, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::SomeLit {
                        elem_ty: elem_ty.clone(),
                        value: Box::new(tv),
                        origin: origin.clone(),
                    },
                    VclTerm::SomeLit {
                        elem_ty: elem_ty.clone(),
                        value: Box::new(nv),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::ListLit {
                elem_ty,
                items,
                origin,
            } => {
                let mut ti = Vec::with_capacity(items.len());
                let mut ni = Vec::with_capacity(items.len());
                for i in items {
                    let (t, n) = sub(i, self, &mut holes, pending_cuts, fresh_cache);
                    ti.push(t);
                    ni.push(n);
                }
                (
                    VclTerm::ListLit {
                        elem_ty: elem_ty.clone(),
                        items: ti,
                        origin: origin.clone(),
                    },
                    VclTerm::ListLit {
                        elem_ty: elem_ty.clone(),
                        items: ni,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::ListCons { head, tail, origin } => {
                let (th, nh) = sub(head, self, &mut holes, pending_cuts, fresh_cache);
                let (tt, nt) = sub(tail, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::ListCons {
                        head: Box::new(th),
                        tail: Box::new(tt),
                        origin: origin.clone(),
                    },
                    VclTerm::ListCons {
                        head: Box::new(nh),
                        tail: Box::new(nt),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::MapLit {
                key_ty,
                val_ty,
                entries,
                origin,
            } => {
                let mut te = Vec::with_capacity(entries.len());
                let mut ne = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let (tk, nk) = sub(k, self, &mut holes, pending_cuts, fresh_cache);
                    let (tv, nv) = sub(v, self, &mut holes, pending_cuts, fresh_cache);
                    te.push((tk, tv));
                    ne.push((nk, nv));
                }
                (
                    VclTerm::MapLit {
                        key_ty: key_ty.clone(),
                        val_ty: val_ty.clone(),
                        entries: te,
                        origin: origin.clone(),
                    },
                    VclTerm::MapLit {
                        key_ty: key_ty.clone(),
                        val_ty: val_ty.clone(),
                        entries: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::StructLit { id, fields, origin } => {
                let mut tf = Vec::with_capacity(fields.len());
                let mut nf = Vec::with_capacity(fields.len());
                for f in fields {
                    let (t, n) = sub(f, self, &mut holes, pending_cuts, fresh_cache);
                    tf.push(t);
                    nf.push(n);
                }
                (
                    VclTerm::StructLit {
                        id: *id,
                        fields: tf,
                        origin: origin.clone(),
                    },
                    VclTerm::StructLit {
                        id: *id,
                        fields: nf,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::FieldProj {
                base,
                field_idx,
                origin,
            } => {
                let (tb, nb) = sub(base, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::FieldProj {
                        base: Box::new(tb),
                        field_idx: *field_idx,
                        origin: origin.clone(),
                    },
                    VclTerm::FieldProj {
                        base: Box::new(nb),
                        field_idx: *field_idx,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::EnumLit {
                id,
                variant_idx,
                payload,
                origin,
            } => {
                let Some(p) = payload else { return None };
                let (tp, np) = sub(p, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::EnumLit {
                        id: *id,
                        variant_idx: *variant_idx,
                        payload: Some(Box::new(tp)),
                        origin: origin.clone(),
                    },
                    VclTerm::EnumLit {
                        id: *id,
                        variant_idx: *variant_idx,
                        payload: Some(Box::new(np)),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::StepContinue {
                ret_ty,
                state_ty,
                state,
                origin,
            } => {
                let (ts, ns) = sub(state, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::StepContinue {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(ts),
                        origin: origin.clone(),
                    },
                    VclTerm::StepContinue {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(ns),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::StepReturn {
                ret_ty,
                state_ty,
                value,
                origin,
            } => {
                let (tv, nv) = sub(value, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::StepReturn {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        value: Box::new(tv),
                        origin: origin.clone(),
                    },
                    VclTerm::StepReturn {
                        ret_ty: ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        value: Box::new(nv),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::Match {
                scrutinee,
                arms,
                origin,
            } => {
                // Only reduce scrutinee; never cross arm pattern binders
                let (ts, ns) = sub(scrutinee, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::Match {
                        scrutinee: Box::new(ts),
                        arms: arms.clone(),
                        origin: origin.clone(),
                    },
                    VclTerm::Match {
                        scrutinee: Box::new(ns),
                        arms: arms.clone(),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::Container { op, origin } => {
                let (top, nop) = match op {
                    VclContainerOp::ListConcat { lhs, rhs } => {
                        let (tl, nl) = sub(lhs, self, &mut holes, pending_cuts, fresh_cache);
                        let (tr, nr) = sub(rhs, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListConcat {
                                lhs: Box::new(tl),
                                rhs: Box::new(tr),
                            },
                            VclContainerOp::ListConcat {
                                lhs: Box::new(nl),
                                rhs: Box::new(nr),
                            },
                        )
                    }
                    VclContainerOp::ListLen { list } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListLen { list: Box::new(tl) },
                            VclContainerOp::ListLen { list: Box::new(nl) },
                        )
                    }
                    VclContainerOp::ListGet { list, index } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        let (ti, ni) = sub(index, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListGet {
                                list: Box::new(tl),
                                index: Box::new(ti),
                            },
                            VclContainerOp::ListGet {
                                list: Box::new(nl),
                                index: Box::new(ni),
                            },
                        )
                    }
                    VclContainerOp::ListContains { list, elem } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        let (te, ne) = sub(elem, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListContains {
                                list: Box::new(tl),
                                elem: Box::new(te),
                            },
                            VclContainerOp::ListContains {
                                list: Box::new(nl),
                                elem: Box::new(ne),
                            },
                        )
                    }
                    VclContainerOp::ListPush { list, elem } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        let (te, ne) = sub(elem, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListPush {
                                list: Box::new(tl),
                                elem: Box::new(te),
                            },
                            VclContainerOp::ListPush {
                                list: Box::new(nl),
                                elem: Box::new(ne),
                            },
                        )
                    }
                    VclContainerOp::ListSumInt { list } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::ListSumInt { list: Box::new(tl) },
                            VclContainerOp::ListSumInt { list: Box::new(nl) },
                        )
                    }
                    VclContainerOp::MapLen { map } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapLen { map: Box::new(tm) },
                            VclContainerOp::MapLen { map: Box::new(nm) },
                        )
                    }
                    VclContainerOp::MapContains { map, key } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        let (tk, nk) = sub(key, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapContains {
                                map: Box::new(tm),
                                key: Box::new(tk),
                            },
                            VclContainerOp::MapContains {
                                map: Box::new(nm),
                                key: Box::new(nk),
                            },
                        )
                    }
                    VclContainerOp::MapGet { map, key } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        let (tk, nk) = sub(key, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapGet {
                                map: Box::new(tm),
                                key: Box::new(tk),
                            },
                            VclContainerOp::MapGet {
                                map: Box::new(nm),
                                key: Box::new(nk),
                            },
                        )
                    }
                    VclContainerOp::MapSet { map, key, val } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        let (tk, nk) = sub(key, self, &mut holes, pending_cuts, fresh_cache);
                        let (tv, nv) = sub(val, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapSet {
                                map: Box::new(tm),
                                key: Box::new(tk),
                                val: Box::new(tv),
                            },
                            VclContainerOp::MapSet {
                                map: Box::new(nm),
                                key: Box::new(nk),
                                val: Box::new(nv),
                            },
                        )
                    }
                    VclContainerOp::MapRemove { map, key } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        let (tk, nk) = sub(key, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapRemove {
                                map: Box::new(tm),
                                key: Box::new(tk),
                            },
                            VclContainerOp::MapRemove {
                                map: Box::new(nm),
                                key: Box::new(nk),
                            },
                        )
                    }
                    VclContainerOp::MapKeys { map } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapKeys { map: Box::new(tm) },
                            VclContainerOp::MapKeys { map: Box::new(nm) },
                        )
                    }
                    VclContainerOp::MapValues { map } => {
                        let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::MapValues { map: Box::new(tm) },
                            VclContainerOp::MapValues { map: Box::new(nm) },
                        )
                    }
                    VclContainerOp::BytesLen { bytes } => {
                        let (tb, nb) = sub(bytes, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesLen {
                                bytes: Box::new(tb),
                            },
                            VclContainerOp::BytesLen {
                                bytes: Box::new(nb),
                            },
                        )
                    }
                    VclContainerOp::BytesIsEmpty { bytes } => {
                        let (tb, nb) = sub(bytes, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesIsEmpty {
                                bytes: Box::new(tb),
                            },
                            VclContainerOp::BytesIsEmpty {
                                bytes: Box::new(nb),
                            },
                        )
                    }
                    VclContainerOp::BytesGet { bytes, index } => {
                        let (tb, nb) = sub(bytes, self, &mut holes, pending_cuts, fresh_cache);
                        let (ti, ni) = sub(index, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesGet {
                                bytes: Box::new(tb),
                                index: Box::new(ti),
                            },
                            VclContainerOp::BytesGet {
                                bytes: Box::new(nb),
                                index: Box::new(ni),
                            },
                        )
                    }
                    VclContainerOp::BytesSlice { bytes, start, end } => {
                        let (tb, nb) = sub(bytes, self, &mut holes, pending_cuts, fresh_cache);
                        let (ts, ns) = sub(start, self, &mut holes, pending_cuts, fresh_cache);
                        let (te, ne) = sub(end, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesSlice {
                                bytes: Box::new(tb),
                                start: Box::new(ts),
                                end: Box::new(te),
                            },
                            VclContainerOp::BytesSlice {
                                bytes: Box::new(nb),
                                start: Box::new(ns),
                                end: Box::new(ne),
                            },
                        )
                    }
                    VclContainerOp::BytesToList { bytes } => {
                        let (tb, nb) = sub(bytes, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesToList {
                                bytes: Box::new(tb),
                            },
                            VclContainerOp::BytesToList {
                                bytes: Box::new(nb),
                            },
                        )
                    }
                    VclContainerOp::BytesFromList { list } => {
                        let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                        (
                            VclContainerOp::BytesFromList { list: Box::new(tl) },
                            VclContainerOp::BytesFromList { list: Box::new(nl) },
                        )
                    }
                };
                (
                    VclTerm::Container {
                        op: top,
                        origin: origin.clone(),
                    },
                    VclTerm::Container {
                        op: nop,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::FoldUntil {
                coll,
                init,
                step_def,
                env_args,
                origin,
            } => {
                let (tc, nc) = sub(coll, self, &mut holes, pending_cuts, fresh_cache);
                let (ti, ni) = sub(init, self, &mut holes, pending_cuts, fresh_cache);
                let mut te = Vec::with_capacity(env_args.len());
                let mut ne = Vec::with_capacity(env_args.len());
                for a in env_args {
                    let (t, n) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    te.push(t);
                    ne.push(n);
                }
                (
                    VclTerm::FoldUntil {
                        coll: Box::new(tc),
                        init: Box::new(ti),
                        step_def: *step_def,
                        env_args: te,
                        origin: origin.clone(),
                    },
                    VclTerm::FoldUntil {
                        coll: Box::new(nc),
                        init: Box::new(ni),
                        step_def: *step_def,
                        env_args: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::ListFold {
                coll,
                init,
                step_def,
                env_args,
                origin,
            } => {
                let (tc, nc) = sub(coll, self, &mut holes, pending_cuts, fresh_cache);
                let (ti, ni) = sub(init, self, &mut holes, pending_cuts, fresh_cache);
                let mut te = Vec::with_capacity(env_args.len());
                let mut ne = Vec::with_capacity(env_args.len());
                for a in env_args {
                    let (t, n) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    te.push(t);
                    ne.push(n);
                }
                (
                    VclTerm::ListFold {
                        coll: Box::new(tc),
                        init: Box::new(ti),
                        step_def: *step_def,
                        env_args: te,
                        origin: origin.clone(),
                    },
                    VclTerm::ListFold {
                        coll: Box::new(nc),
                        init: Box::new(ni),
                        step_def: *step_def,
                        env_args: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::ListMap {
                list,
                map_def,
                env_args,
                origin,
            } => {
                let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                let mut te = Vec::with_capacity(env_args.len());
                let mut ne = Vec::with_capacity(env_args.len());
                for a in env_args {
                    let (t, n) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    te.push(t);
                    ne.push(n);
                }
                (
                    VclTerm::ListMap {
                        list: Box::new(tl),
                        map_def: *map_def,
                        env_args: te,
                        origin: origin.clone(),
                    },
                    VclTerm::ListMap {
                        list: Box::new(nl),
                        map_def: *map_def,
                        env_args: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::ListFilter {
                list,
                pred_def,
                env_args,
                origin,
            } => {
                let (tl, nl) = sub(list, self, &mut holes, pending_cuts, fresh_cache);
                let mut te = Vec::with_capacity(env_args.len());
                let mut ne = Vec::with_capacity(env_args.len());
                for a in env_args {
                    let (t, n) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    te.push(t);
                    ne.push(n);
                }
                (
                    VclTerm::ListFilter {
                        list: Box::new(tl),
                        pred_def: *pred_def,
                        env_args: te,
                        origin: origin.clone(),
                    },
                    VclTerm::ListFilter {
                        list: Box::new(nl),
                        pred_def: *pred_def,
                        env_args: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::MapMapValues {
                map,
                map_def,
                env_args,
                origin,
            } => {
                let (tm, nm) = sub(map, self, &mut holes, pending_cuts, fresh_cache);
                let mut te = Vec::with_capacity(env_args.len());
                let mut ne = Vec::with_capacity(env_args.len());
                for a in env_args {
                    let (t, n) = sub(a, self, &mut holes, pending_cuts, fresh_cache);
                    te.push(t);
                    ne.push(n);
                }
                (
                    VclTerm::MapMapValues {
                        map: Box::new(tm),
                        map_def: *map_def,
                        env_args: te,
                        origin: origin.clone(),
                    },
                    VclTerm::MapMapValues {
                        map: Box::new(nm),
                        map_def: *map_def,
                        env_args: ne,
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::CheckedCheck {
                inner_ty,
                pred,
                expr,
                origin,
            } => {
                let (te, ne) = sub(expr, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::CheckedCheck {
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        expr: Box::new(te),
                        origin: origin.clone(),
                    },
                    VclTerm::CheckedCheck {
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        expr: Box::new(ne),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::CheckedFromProved {
                site_id,
                inner_ty,
                pred,
                expr,
                origin,
            } => {
                let (te, ne) = sub(expr, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::CheckedFromProved {
                        site_id: *site_id,
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        expr: Box::new(te),
                        origin: origin.clone(),
                    },
                    VclTerm::CheckedFromProved {
                        site_id: *site_id,
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        expr: Box::new(ne),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::CheckedValue { expr, origin } => {
                let (te, ne) = sub(expr, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::CheckedValue {
                        expr: Box::new(te),
                        origin: origin.clone(),
                    },
                    VclTerm::CheckedValue {
                        expr: Box::new(ne),
                        origin: origin.clone(),
                    },
                )
            }
            VclTerm::IntCast {
                expr,
                from_ty,
                to_ty,
                checked,
                origin,
            } => {
                let (te, ne) = sub(expr, self, &mut holes, pending_cuts, fresh_cache);
                (
                    VclTerm::IntCast {
                        expr: Box::new(te),
                        from_ty: from_ty.clone(),
                        to_ty: to_ty.clone(),
                        checked: *checked,
                        origin: origin.clone(),
                    },
                    VclTerm::IntCast {
                        expr: Box::new(ne),
                        from_ty: from_ty.clone(),
                        to_ty: to_ty.clone(),
                        checked: *checked,
                        origin: origin.clone(),
                    },
                )
            }
        };

        if holes.is_empty() {
            None
        } else {
            Some((reduced, ProofStep::Cong { template, holes }))
        }
    }

    #[inline(never)]
    fn reduce_root_once(
        &mut self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        hyps: &BTreeMap<String, VclProp>,
        allowed_fresh: Option<&[String]>,
        pending_cuts: &mut Vec<(String, VclProp, ProofStep)>,
        fresh_cache: &mut BTreeMap<(Vec<u8>, Vec<u8>), String>,
    ) -> Option<(VclTerm, ProofStep)> {
        let mk = |to: VclTerm, rule: ReduceRule| {
            let step = ProofStep::StepReduce {
                from: term.clone(),
                to: to.clone(),
                rule,
            };
            Some((to, step))
        };

        match term {
            VclTerm::Let { var, val, body, .. } => match try_subst_term(body, *var, val) {
                Ok(reduced) => mk(reduced, ReduceRule::LetBeta),
                Err(e) => {
                    self.record_subst_err(e);
                    None
                }
            },
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if is_bool_lit(cond, true) {
                    mk((**then_branch).clone(), ReduceRule::IfTrue)
                } else if is_bool_lit(cond, false) {
                    mk((**else_branch).clone(), ReduceRule::IfFalse)
                } else {
                    None
                }
            }
            VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr,
                ..
            } => {
                if is_bool_lit(expr, true) {
                    mk(VclTerm::bool_lit(false), ReduceRule::BoolNotTrue)
                } else if is_bool_lit(expr, false) {
                    mk(VclTerm::bool_lit(true), ReduceRule::BoolNotFalse)
                } else {
                    None
                }
            }
            VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs,
                rhs,
                ..
            } if terms_alpha_eq(lhs, rhs) => mk(VclTerm::bool_lit(true), ReduceRule::BoolEqRefl),
            VclTerm::TupleProj { tuple, index, .. } => match tuple.as_ref() {
                VclTerm::TupleLit { items, .. } if *index < items.len() => {
                    mk(items[*index].clone(), ReduceRule::TupleProj)
                }
                VclTerm::Lit {
                    value: VclValue::Tuple(vs),
                    ..
                } if *index < vs.len() => mk(
                    VclTerm::Lit {
                        value: vs[*index].clone(),
                        origin: None,
                    },
                    ReduceRule::TupleProj,
                ),
                _ => None,
            },
            VclTerm::FieldProj {
                base, field_idx, ..
            } => match base.as_ref() {
                VclTerm::StructLit { fields, .. } if *field_idx < fields.len() => {
                    mk(fields[*field_idx].clone(), ReduceRule::FieldProj)
                }
                VclTerm::Lit {
                    value: VclValue::Struct { fields, .. },
                    ..
                } if *field_idx < fields.len() => mk(
                    VclTerm::Lit {
                        value: fields[*field_idx].clone(),
                        origin: None,
                    },
                    ReduceRule::FieldProj,
                ),
                _ => None,
            },
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                let first_irrefutable = arms.first().is_some_and(|a| {
                    a.guard.is_none()
                        && matches!(a.pattern, VclPattern::Bind(_) | VclPattern::Wildcard)
                });
                if !first_irrefutable && !is_concrete_ctor_term(scrutinee) {
                    return None;
                }
                for arm in arms {
                    match match_pattern_symbolic(&arm.pattern, scrutinee) {
                        SymMatch::Disjoint => continue,
                        SymMatch::Unknown => return None,
                        SymMatch::Matched(bindings) => {
                            if arm.guard.is_some() {
                                return None;
                            }
                            match try_subst_term_many(&arm.body, &bindings) {
                                Ok(reduced) => return mk(reduced, ReduceRule::MatchCtor),
                                Err(e) => {
                                    self.record_subst_err(e);
                                    return None;
                                }
                            }
                        }
                    }
                }
                None
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListConcat { lhs, rhs } => {
                    if is_empty_list(lhs) {
                        mk((**rhs).clone(), ReduceRule::ListConcatNil)
                    } else if let Some((h, t)) = as_list_cons(lhs) {
                        mk(
                            VclTerm::list_cons(
                                h,
                                VclTerm::Container {
                                    op: VclContainerOp::ListConcat {
                                        lhs: Box::new(t),
                                        rhs: rhs.clone(),
                                    },
                                    origin: None,
                                },
                            ),
                            ReduceRule::ListConcatCons,
                        )
                    } else {
                        None
                    }
                }
                VclContainerOp::ListSumInt { list } => {
                    if is_empty_list(list) {
                        return mk(VclTerm::int_lit(0), ReduceRule::ListSumNil);
                    }
                    if let Some((h, t)) = as_list_cons(list) {
                        return mk(
                            VclTerm::Binary {
                                op: VclBinOp::Add,
                                lhs: Box::new(h),
                                rhs: Box::new(VclTerm::Container {
                                    op: VclContainerOp::ListSumInt { list: Box::new(t) },
                                    origin: None,
                                }),
                                origin: None,
                            },
                            ReduceRule::ListSumCons,
                        );
                    }
                    // Rule M1: `list_sum(map_values(map_set(rest, k, v))) -> v + list_sum(map_values(rest))`
                    if let VclTerm::Container {
                        op: VclContainerOp::MapValues { map },
                        ..
                    } = list.as_ref()
                        && let VclTerm::Container {
                            op:
                                VclContainerOp::MapSet {
                                    map: rest,
                                    key: k,
                                    val: v,
                                },
                            ..
                        } = map.as_ref()
                        && let Some(fresh_hyp) = self.find_or_derive_fresh(
                            rest,
                            k,
                            hyps,
                            allowed_fresh,
                            pending_cuts,
                            fresh_cache,
                        )
                    {
                        let to = VclTerm::Binary {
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
                        return mk(to, ReduceRule::MapSumInsertFresh { fresh_hyp });
                    }
                    None
                }
                VclContainerOp::MapValues { map } if is_empty_map(map) => {
                    let VclType::List(elem_ty) = self.infer_vcl_type(term, scope)? else {
                        return None;
                    };
                    mk(
                        VclTerm::ListLit {
                            elem_ty: *elem_ty,
                            items: vec![],
                            origin: None,
                        },
                        ReduceRule::MapValuesEmpty,
                    )
                }
                VclContainerOp::MapContains { map, key } => {
                    if is_empty_map(map) {
                        return mk(VclTerm::bool_lit(false), ReduceRule::MapContainsEmpty);
                    }
                    if let VclTerm::Container {
                        op:
                            VclContainerOp::MapSet {
                                map: rest, key: k0, ..
                            },
                        ..
                    } = map.as_ref()
                    {
                        return mk(
                            VclTerm::If {
                                cond: Box::new(VclTerm::Binary {
                                    op: VclBinOp::Eq,
                                    lhs: key.clone(),
                                    rhs: k0.clone(),
                                    origin: None,
                                }),
                                then_branch: Box::new(VclTerm::bool_lit(true)),
                                else_branch: Box::new(VclTerm::Container {
                                    op: VclContainerOp::MapContains {
                                        map: rest.clone(),
                                        key: key.clone(),
                                    },
                                    origin: None,
                                }),
                                origin: None,
                            },
                            ReduceRule::MapContainsInsert,
                        );
                    }
                    // Rule M3
                    if let VclTerm::MapMapValues { map: inner_m, .. } = map.as_ref() {
                        return mk(
                            VclTerm::Container {
                                op: VclContainerOp::MapContains {
                                    map: inner_m.clone(),
                                    key: key.clone(),
                                },
                                origin: None,
                            },
                            ReduceRule::MapContainsMapValues,
                        );
                    }
                    None
                }
                _ => None,
            },
            VclTerm::ListMap {
                list,
                map_def,
                env_args,
                ..
            } => {
                if is_empty_list(list) {
                    let VclType::List(elem_ty) = self.infer_vcl_type(term, scope)? else {
                        return None;
                    };
                    mk(
                        VclTerm::ListLit {
                            elem_ty: *elem_ty,
                            items: vec![],
                            origin: None,
                        },
                        ReduceRule::ListMapNil,
                    )
                } else if let Some((h, t)) = as_list_cons(list) {
                    let mut cargs = env_args.clone();
                    cargs.push(h);
                    mk(
                        VclTerm::list_cons(
                            VclTerm::Call {
                                callee: *map_def,
                                args: cargs,
                                origin: None,
                            },
                            VclTerm::ListMap {
                                list: Box::new(t),
                                map_def: *map_def,
                                env_args: env_args.clone(),
                                origin: None,
                            },
                        ),
                        ReduceRule::ListMapCons,
                    )
                } else {
                    None
                }
            }
            VclTerm::ListFilter {
                list,
                pred_def,
                env_args,
                ..
            } => {
                if is_empty_list(list) {
                    let VclType::List(elem_ty) = self.infer_vcl_type(term, scope)? else {
                        return None;
                    };
                    mk(
                        VclTerm::ListLit {
                            elem_ty: *elem_ty,
                            items: vec![],
                            origin: None,
                        },
                        ReduceRule::ListFilterNil,
                    )
                } else if let Some((h, t)) = as_list_cons(list) {
                    let mut cargs = env_args.clone();
                    cargs.push(h.clone());
                    let tail_f = VclTerm::ListFilter {
                        list: Box::new(t),
                        pred_def: *pred_def,
                        env_args: env_args.clone(),
                        origin: None,
                    };
                    mk(
                        VclTerm::If {
                            cond: Box::new(VclTerm::Call {
                                callee: *pred_def,
                                args: cargs,
                                origin: None,
                            }),
                            then_branch: Box::new(VclTerm::list_cons(h, tail_f.clone())),
                            else_branch: Box::new(tail_f),
                            origin: None,
                        },
                        ReduceRule::ListFilterCons,
                    )
                } else {
                    None
                }
            }
            VclTerm::ListFold {
                coll,
                init,
                step_def,
                env_args,
                ..
            } => {
                if is_empty_list(coll) {
                    mk((**init).clone(), ReduceRule::ListFoldNil)
                } else if let Some((h, t)) = as_list_cons(coll) {
                    let mut cargs = env_args.clone();
                    cargs.push((**init).clone());
                    cargs.push(h);
                    mk(
                        VclTerm::ListFold {
                            coll: Box::new(t),
                            init: Box::new(VclTerm::Call {
                                callee: *step_def,
                                args: cargs,
                                origin: None,
                            }),
                            step_def: *step_def,
                            env_args: env_args.clone(),
                            origin: None,
                        },
                        ReduceRule::ListFoldCons,
                    )
                } else {
                    None
                }
            }
            VclTerm::FoldUntil {
                coll,
                init,
                step_def,
                env_args,
                ..
            } => {
                let VclType::Step { ret_ty, state_ty } = self.infer_vcl_type(term, scope)? else {
                    return None;
                };
                if is_empty_list(coll) {
                    mk(
                        VclTerm::StepContinue {
                            ret_ty: *ret_ty,
                            state_ty: *state_ty,
                            state: init.clone(),
                            origin: None,
                        },
                        ReduceRule::FoldUntilNil,
                    )
                } else if let Some((h, t)) = as_list_cons(coll) {
                    let r_var = self.try_fresh_var_opt()?;
                    let s2_var = self.try_fresh_var_opt()?;
                    let mut cargs = env_args.clone();
                    cargs.push((**init).clone());
                    cargs.push(h);
                    let scrut = Box::new(VclTerm::Call {
                        callee: *step_def,
                        args: cargs,
                        origin: None,
                    });
                    mk(
                        VclTerm::Match {
                            scrutinee: scrut,
                            arms: vec![
                                VclMatchArm {
                                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(
                                        r_var,
                                    ))),
                                    guard: None,
                                    body: VclTerm::StepReturn {
                                        ret_ty: *ret_ty,
                                        state_ty: *state_ty,
                                        value: Box::new(VclTerm::var(r_var)),
                                        origin: None,
                                    },
                                },
                                VclMatchArm {
                                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                        s2_var,
                                    ))),
                                    guard: None,
                                    body: VclTerm::FoldUntil {
                                        coll: Box::new(t),
                                        init: Box::new(VclTerm::var(s2_var)),
                                        step_def: *step_def,
                                        env_args: env_args.clone(),
                                        origin: None,
                                    },
                                },
                            ],
                            origin: None,
                        },
                        ReduceRule::FoldUntilCons,
                    )
                } else {
                    None
                }
            }
            VclTerm::MapMapValues {
                map,
                map_def,
                env_args,
                ..
            } => {
                if is_empty_map(map) {
                    let VclType::Map(kty, vty) = self.infer_vcl_type(term, scope)? else {
                        return None;
                    };
                    mk(
                        VclTerm::MapLit {
                            key_ty: *kty,
                            val_ty: *vty,
                            entries: vec![],
                            origin: None,
                        },
                        ReduceRule::MapMapValuesEmpty,
                    )
                } else if let VclTerm::Container {
                    op:
                        VclContainerOp::MapSet {
                            map: rest,
                            key: k,
                            val: v,
                        },
                    ..
                } = map.as_ref()
                {
                    let mut cargs = env_args.clone();
                    cargs.push((**k).clone());
                    cargs.push((**v).clone());
                    mk(
                        VclTerm::Container {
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
                                    args: cargs,
                                    origin: None,
                                }),
                            },
                            origin: None,
                        },
                        ReduceRule::MapMapValuesInsert,
                    )
                } else {
                    None
                }
            }
            VclTerm::CheckedValue { expr, .. } => match expr.as_ref() {
                VclTerm::CheckedFromProved { expr: inner, .. } => {
                    mk((**inner).clone(), ReduceRule::CheckedValueFromProved)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn find_or_derive_fresh(
        &mut self,
        rest: &VclTerm,
        k: &VclTerm,
        hyps: &BTreeMap<String, VclProp>,
        allowed_fresh: Option<&[String]>,
        pending_cuts: &mut Vec<(String, VclProp, ProofStep)>,
        fresh_cache: &mut BTreeMap<(Vec<u8>, Vec<u8>), String>,
    ) -> Option<String> {
        let cache_key = (canonical_term_key(rest), canonical_term_key(k));
        if let Some(cached) = fresh_cache.get(&cache_key) {
            return Some(cached.clone());
        }

        // 1. Direct match in context hypotheses
        for (hname, hprop) in hyps {
            if let Some(allowed) = allowed_fresh
                && !allowed.iter().any(|a| a == hname)
            {
                continue;
            }
            if prop_proves_map_absent(hprop, rest, k) {
                fresh_cache.insert(cache_key, hname.clone());
                return Some(hname.clone());
            }
        }

        // 2. Chain through Rule M3 (`MapContainsMapValues`) if `rest` is `map_map_values(inner_m, ...)`
        if let VclTerm::MapMapValues { map: inner_m, .. } = rest
            && let Some(inner_fresh) = self.find_or_derive_fresh(
                inner_m,
                k,
                hyps,
                allowed_fresh,
                pending_cuts,
                fresh_cache,
            )
        {
            let contains_rest = VclTerm::Container {
                op: VclContainerOp::MapContains {
                    map: Box::new(rest.clone()),
                    key: Box::new(k.clone()),
                },
                origin: None,
            };
            let contains_inner = VclTerm::Container {
                op: VclContainerOp::MapContains {
                    map: inner_m.clone(),
                    key: Box::new(k.clone()),
                },
                origin: None,
            };
            let derived_prop = VclProp::Eq(contains_rest.clone(), VclTerm::bool_lit(false));
            let derived_proof = ProofStep::Trans(
                Box::new(ProofStep::StepReduce {
                    from: contains_rest,
                    to: contains_inner,
                    rule: ReduceRule::MapContainsMapValues,
                }),
                Box::new(ProofStep::Assume(inner_fresh)),
            );
            let cname = self.fresh_hyp_name("fresh_m3");
            pending_cuts.push((cname.clone(), derived_prop, derived_proof));
            fresh_cache.insert(cache_key, cname.clone());
            return Some(cname);
        }

        None
    }
}

// -----------------------------------------------------------------------------
// Helper Utilities
// -----------------------------------------------------------------------------

enum WrapFrame {
    ForallIntro(VarId, VclType),
    ImplIntro(String, VclProp),
    Cut {
        name: String,
        prop: VclProp,
        proof: ProofStep,
    },
    Rewrite {
        eq_proof: ProofStep,
        dir: RewriteDir,
        result_prop: VclProp,
    },
    TransLeft(ProofStep),
    TransRightSym(ProofStep),
    BoolTrueTrans(ProofStep),
}

fn unwind_frames(mut step: ProofStep, frames: Vec<WrapFrame>) -> ProofStep {
    for frame in frames.into_iter().rev() {
        step = match frame {
            WrapFrame::ForallIntro(var, ty) => ProofStep::ForallIntro {
                var,
                ty,
                body: Box::new(step),
            },
            WrapFrame::ImplIntro(hyp_name, antecedent) => ProofStep::ImplIntro {
                hyp_name,
                antecedent,
                body: Box::new(step),
            },
            WrapFrame::Cut { name, prop, proof } => ProofStep::Cut {
                name,
                prop,
                proof: Box::new(proof),
                cont: Box::new(step),
            },
            WrapFrame::Rewrite {
                eq_proof,
                dir,
                result_prop,
            } => ProofStep::Rewrite {
                eq_proof: Box::new(eq_proof),
                dir,
                base_proof: Box::new(step),
                result_prop,
            },
            WrapFrame::TransLeft(p_lhs) => ProofStep::Trans(Box::new(p_lhs), Box::new(step)),
            WrapFrame::TransRightSym(p_rhs) => {
                ProofStep::Trans(Box::new(step), Box::new(ProofStep::Sym(Box::new(p_rhs))))
            }
            WrapFrame::BoolTrueTrans(p_t) => ProofStep::BoolTrueIntro(Box::new(ProofStep::Trans(
                Box::new(p_t),
                Box::new(ProofStep::BoolTrueElim(Box::new(step))),
            ))),
        };
    }
    step
}

fn check_allowed_fresh<'a>(
    state: &ProofState,
    fresh_hyps: &'a [String],
    tactic_name: &str,
    pos: SpanPos,
) -> Result<Option<&'a [String]>, VpfError> {
    if fresh_hyps.is_empty() {
        Ok(None)
    } else {
        for fh in fresh_hyps {
            if !state.hyps.contains_key(fh) {
                return Err(VpfError::at(
                    format!("{tactic_name} references unknown freshness hypothesis '{fh}'"),
                    pos.line,
                    pos.column,
                ));
            }
        }
        Ok(Some(fresh_hyps))
    }
}

fn ensure_closing(rest: &[Tactic], name: &str, pos: SpanPos) -> Result<(), VpfError> {
    if !rest.is_empty() {
        Err(VpfError::at(
            format!("unexpected tactics after closing tactic '{name}'"),
            pos.line,
            pos.column,
        ))
    } else {
        Ok(())
    }
}

fn adapt_proof_to_goal(step: ProofStep, derived: &VclProp, goal: &VclProp) -> ProofStep {
    if props_alpha_eq(derived, goal) {
        return step;
    }
    match (derived, goal) {
        (
            VclProp::Eq(
                t,
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            ),
            VclProp::BoolTrue(gt),
        )
        | (
            VclProp::Eq(
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
                t,
            ),
            VclProp::BoolTrue(gt),
        ) if terms_alpha_eq(t, gt) => ProofStep::BoolTrueIntro(Box::new(step)),
        (
            VclProp::BoolTrue(t),
            VclProp::Eq(
                gt,
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            ),
        ) if terms_alpha_eq(t, gt) => ProofStep::BoolTrueElim(Box::new(step)),
        (
            VclProp::BoolTrue(t),
            VclProp::Eq(
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
                gt,
            ),
        ) if terms_alpha_eq(t, gt) => {
            ProofStep::Sym(Box::new(ProofStep::BoolTrueElim(Box::new(step))))
        }
        (VclProp::Eq(a, b), VclProp::Eq(ga, gb))
            if terms_alpha_eq(a, gb) && terms_alpha_eq(b, ga) =>
        {
            ProofStep::Sym(Box::new(step))
        }
        (
            VclProp::Eq(
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs,
                    rhs,
                    ..
                },
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            ),
            VclProp::Eq(ga, gb),
        )
        | (
            VclProp::BoolTrue(VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs,
                rhs,
                ..
            }),
            VclProp::Eq(ga, gb),
        ) => {
            if terms_alpha_eq(lhs, ga) && terms_alpha_eq(rhs, gb) {
                ProofStep::BoolEqElim(Box::new(step))
            } else if terms_alpha_eq(lhs, gb) && terms_alpha_eq(rhs, ga) {
                ProofStep::Sym(Box::new(ProofStep::BoolEqElim(Box::new(step))))
            } else {
                step
            }
        }
        (
            VclProp::Eq(a, b),
            VclProp::Eq(
                VclTerm::Binary {
                    op: VclBinOp::Eq,
                    lhs,
                    rhs,
                    ..
                },
                VclTerm::Lit {
                    value: VclValue::Bool(true),
                    ..
                },
            ),
        ) => {
            if terms_alpha_eq(a, lhs) && terms_alpha_eq(b, rhs) {
                ProofStep::BoolEqIntro(Box::new(step))
            } else if terms_alpha_eq(a, rhs) && terms_alpha_eq(b, lhs) {
                ProofStep::BoolEqIntro(Box::new(ProofStep::Sym(Box::new(step))))
            } else {
                step
            }
        }
        (
            VclProp::Eq(a, b),
            VclProp::BoolTrue(VclTerm::Binary {
                op: VclBinOp::Eq,
                lhs,
                rhs,
                ..
            }),
        ) => {
            if terms_alpha_eq(a, lhs) && terms_alpha_eq(b, rhs) {
                ProofStep::BoolTrueIntro(Box::new(ProofStep::BoolEqIntro(Box::new(step))))
            } else if terms_alpha_eq(a, rhs) && terms_alpha_eq(b, lhs) {
                ProofStep::BoolTrueIntro(Box::new(ProofStep::BoolEqIntro(Box::new(
                    ProofStep::Sym(Box::new(step)),
                ))))
            } else {
                step
            }
        }
        _ => step,
    }
}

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
    matches!(term, VclTerm::ListLit { items, .. } if items.is_empty())
        || matches!(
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
    matches!(term, VclTerm::MapLit { entries, .. } if entries.is_empty())
        || matches!(
            term,
            VclTerm::Lit {
                value: VclValue::Map { entries, .. },
                ..
            } if entries.is_empty()
        )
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

enum SymMatch {
    Matched(BTreeMap<VarId, VclTerm>),
    Disjoint,
    Unknown,
}

fn match_pattern_symbolic(pat: &VclPattern, scrut: &VclTerm) -> SymMatch {
    match pat {
        VclPattern::Wildcard => SymMatch::Matched(BTreeMap::new()),
        VclPattern::Bind(vid) => {
            let mut m = BTreeMap::new();
            m.insert(*vid, scrut.clone());
            SymMatch::Matched(m)
        }
        VclPattern::Lit(pv) => match scrut {
            VclTerm::Lit { value: sv, .. } => {
                if pv == sv {
                    SymMatch::Matched(BTreeMap::new())
                } else {
                    SymMatch::Disjoint
                }
            }
            _ => SymMatch::Unknown,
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
                _ => return SymMatch::Unknown,
            };
            if ps.len() != sub_terms.len() {
                return SymMatch::Disjoint;
            }
            let mut merged = BTreeMap::new();
            let mut any_unknown = false;
            for (p, t) in ps.iter().zip(&sub_terms) {
                match match_pattern_symbolic(p, t) {
                    SymMatch::Disjoint => return SymMatch::Disjoint,
                    SymMatch::Unknown => any_unknown = true,
                    SymMatch::Matched(b) => merged.extend(b),
                }
            }
            if any_unknown {
                SymMatch::Unknown
            } else {
                SymMatch::Matched(merged)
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
            } => SymMatch::Disjoint,
            _ => SymMatch::Unknown,
        },
        VclPattern::OptionNone => match scrut {
            VclTerm::NoneLit { .. }
            | VclTerm::Lit {
                value: VclValue::Option { value: None, .. },
                ..
            } => SymMatch::Matched(BTreeMap::new()),
            VclTerm::SomeLit { .. }
            | VclTerm::Lit {
                value: VclValue::Option { value: Some(_), .. },
                ..
            } => SymMatch::Disjoint,
            _ => SymMatch::Unknown,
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
                    return SymMatch::Disjoint;
                }
                match (payload, sp) {
                    (None, None) => SymMatch::Matched(BTreeMap::new()),
                    (Some(p), Some(s)) => match_pattern_symbolic(p, s),
                    _ => SymMatch::Disjoint,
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
                    return SymMatch::Disjoint;
                }
                match (payload, sp) {
                    (None, None) => SymMatch::Matched(BTreeMap::new()),
                    (Some(p), Some(v)) => match_pattern_symbolic(
                        p,
                        &VclTerm::Lit {
                            value: (**v).clone(),
                            origin: None,
                        },
                    ),
                    _ => SymMatch::Disjoint,
                }
            }
            _ => SymMatch::Unknown,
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
            } => SymMatch::Disjoint,
            _ => SymMatch::Unknown,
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
            } => SymMatch::Disjoint,
            _ => SymMatch::Unknown,
        },
    }
}

fn collect_outer_terms_in_prop(prop: &VclProp, out: &mut Vec<VclTerm>) {
    match prop {
        VclProp::Eq(a, b) => {
            out.push(a.clone());
            out.push(b.clone());
        }
        VclProp::BoolTrue(t) => out.push(t.clone()),
        VclProp::Not(p) => collect_outer_terms_in_prop(p, out),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_outer_terms_in_prop(a, out);
            collect_outer_terms_in_prop(b, out);
        }
        VclProp::Forall { .. } => {}
    }
}

fn replace_free_term_in_prop(prop: &VclProp, src: &VclTerm, dst: &VclTerm) -> VclProp {
    let mut bound = BTreeSet::new();
    replace_prop_inner(prop, src, dst, &mut bound)
}

fn replace_prop_inner(
    prop: &VclProp,
    src: &VclTerm,
    dst: &VclTerm,
    bound: &mut BTreeSet<VarId>,
) -> VclProp {
    match prop {
        VclProp::Eq(a, b) => VclProp::Eq(
            replace_term_inner(a, src, dst, bound),
            replace_term_inner(b, src, dst, bound),
        ),
        VclProp::BoolTrue(t) => VclProp::BoolTrue(replace_term_inner(t, src, dst, bound)),
        VclProp::Not(p) => VclProp::Not(Box::new(replace_prop_inner(p, src, dst, bound))),
        VclProp::And(a, b) => VclProp::And(
            Box::new(replace_prop_inner(a, src, dst, bound)),
            Box::new(replace_prop_inner(b, src, dst, bound)),
        ),
        VclProp::Implies(a, b) => VclProp::Implies(
            Box::new(replace_prop_inner(a, src, dst, bound)),
            Box::new(replace_prop_inner(b, src, dst, bound)),
        ),
        VclProp::Forall { var, ty, body } => {
            let mut inner = bound.clone();
            inner.insert(*var);
            VclProp::Forall {
                var: *var,
                ty: ty.clone(),
                body: Box::new(replace_prop_inner(body, src, dst, &mut inner)),
            }
        }
    }
}

fn replace_term_inner(
    term: &VclTerm,
    src: &VclTerm,
    dst: &VclTerm,
    bound: &BTreeSet<VarId>,
) -> VclTerm {
    let fv = free_vars_term(term);
    if fv.iter().all(|v| !bound.contains(v)) && terms_alpha_eq(term, src) {
        return dst.clone();
    }
    match term {
        VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => term.clone(),
        VclTerm::Let {
            var,
            ty,
            val,
            body,
            origin,
        } => {
            let nv = replace_term_inner(val, src, dst, bound);
            let mut inner = bound.clone();
            inner.insert(*var);
            let nb = replace_term_inner(body, src, dst, &inner);
            VclTerm::Let {
                var: *var,
                ty: ty.clone(),
                val: Box::new(nv),
                body: Box::new(nb),
                origin: origin.clone(),
            }
        }
        VclTerm::Unary { op, expr, origin } => VclTerm::Unary {
            op: *op,
            expr: Box::new(replace_term_inner(expr, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => VclTerm::Binary {
            op: *op,
            lhs: Box::new(replace_term_inner(lhs, src, dst, bound)),
            rhs: Box::new(replace_term_inner(rhs, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => VclTerm::If {
            cond: Box::new(replace_term_inner(cond, src, dst, bound)),
            then_branch: Box::new(replace_term_inner(then_branch, src, dst, bound)),
            else_branch: Box::new(replace_term_inner(else_branch, src, dst, bound)),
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
                .map(|a| replace_term_inner(a, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::TupleLit { items, origin } => VclTerm::TupleLit {
            items: items
                .iter()
                .map(|i| replace_term_inner(i, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::TupleProj {
            tuple,
            index,
            origin,
        } => VclTerm::TupleProj {
            tuple: Box::new(replace_term_inner(tuple, src, dst, bound)),
            index: *index,
            origin: origin.clone(),
        },
        VclTerm::SomeLit {
            elem_ty,
            value,
            origin,
        } => VclTerm::SomeLit {
            elem_ty: elem_ty.clone(),
            value: Box::new(replace_term_inner(value, src, dst, bound)),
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
                .map(|i| replace_term_inner(i, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListCons { head, tail, origin } => VclTerm::ListCons {
            head: Box::new(replace_term_inner(head, src, dst, bound)),
            tail: Box::new(replace_term_inner(tail, src, dst, bound)),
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
                        replace_term_inner(k, src, dst, bound),
                        replace_term_inner(v, src, dst, bound),
                    )
                })
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::StructLit { id, fields, origin } => VclTerm::StructLit {
            id: *id,
            fields: fields
                .iter()
                .map(|f| replace_term_inner(f, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::FieldProj {
            base,
            field_idx,
            origin,
        } => VclTerm::FieldProj {
            base: Box::new(replace_term_inner(base, src, dst, bound)),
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
                .map(|p| Box::new(replace_term_inner(p, src, dst, bound))),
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
            state: Box::new(replace_term_inner(state, src, dst, bound)),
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
            value: Box::new(replace_term_inner(value, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => VclTerm::Match {
            scrutinee: Box::new(replace_term_inner(scrutinee, src, dst, bound)),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut inner = bound.clone();
                    collect_pattern_vars(&arm.pattern, &mut inner);
                    VclMatchArm {
                        pattern: arm.pattern.clone(),
                        guard: arm
                            .guard
                            .as_ref()
                            .map(|g| replace_term_inner(g, src, dst, &inner)),
                        body: replace_term_inner(&arm.body, src, dst, &inner),
                    }
                })
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::Container { op, origin } => {
            let nop = match op {
                VclContainerOp::ListConcat { lhs, rhs } => VclContainerOp::ListConcat {
                    lhs: Box::new(replace_term_inner(lhs, src, dst, bound)),
                    rhs: Box::new(replace_term_inner(rhs, src, dst, bound)),
                },
                VclContainerOp::ListLen { list } => VclContainerOp::ListLen {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                },
                VclContainerOp::ListGet { list, index } => VclContainerOp::ListGet {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                    index: Box::new(replace_term_inner(index, src, dst, bound)),
                },
                VclContainerOp::ListContains { list, elem } => VclContainerOp::ListContains {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                    elem: Box::new(replace_term_inner(elem, src, dst, bound)),
                },
                VclContainerOp::ListPush { list, elem } => VclContainerOp::ListPush {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                    elem: Box::new(replace_term_inner(elem, src, dst, bound)),
                },
                VclContainerOp::ListSumInt { list } => VclContainerOp::ListSumInt {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                },
                VclContainerOp::MapLen { map } => VclContainerOp::MapLen {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                },
                VclContainerOp::MapContains { map, key } => VclContainerOp::MapContains {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                    key: Box::new(replace_term_inner(key, src, dst, bound)),
                },
                VclContainerOp::MapGet { map, key } => VclContainerOp::MapGet {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                    key: Box::new(replace_term_inner(key, src, dst, bound)),
                },
                VclContainerOp::MapSet { map, key, val } => VclContainerOp::MapSet {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                    key: Box::new(replace_term_inner(key, src, dst, bound)),
                    val: Box::new(replace_term_inner(val, src, dst, bound)),
                },
                VclContainerOp::MapRemove { map, key } => VclContainerOp::MapRemove {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                    key: Box::new(replace_term_inner(key, src, dst, bound)),
                },
                VclContainerOp::MapKeys { map } => VclContainerOp::MapKeys {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                },
                VclContainerOp::MapValues { map } => VclContainerOp::MapValues {
                    map: Box::new(replace_term_inner(map, src, dst, bound)),
                },
                VclContainerOp::BytesLen { bytes } => VclContainerOp::BytesLen {
                    bytes: Box::new(replace_term_inner(bytes, src, dst, bound)),
                },
                VclContainerOp::BytesIsEmpty { bytes } => VclContainerOp::BytesIsEmpty {
                    bytes: Box::new(replace_term_inner(bytes, src, dst, bound)),
                },
                VclContainerOp::BytesGet { bytes, index } => VclContainerOp::BytesGet {
                    bytes: Box::new(replace_term_inner(bytes, src, dst, bound)),
                    index: Box::new(replace_term_inner(index, src, dst, bound)),
                },
                VclContainerOp::BytesSlice { bytes, start, end } => VclContainerOp::BytesSlice {
                    bytes: Box::new(replace_term_inner(bytes, src, dst, bound)),
                    start: Box::new(replace_term_inner(start, src, dst, bound)),
                    end: Box::new(replace_term_inner(end, src, dst, bound)),
                },
                VclContainerOp::BytesToList { bytes } => VclContainerOp::BytesToList {
                    bytes: Box::new(replace_term_inner(bytes, src, dst, bound)),
                },
                VclContainerOp::BytesFromList { list } => VclContainerOp::BytesFromList {
                    list: Box::new(replace_term_inner(list, src, dst, bound)),
                },
            };
            VclTerm::Container {
                op: nop,
                origin: origin.clone(),
            }
        }
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => VclTerm::FoldUntil {
            coll: Box::new(replace_term_inner(coll, src, dst, bound)),
            init: Box::new(replace_term_inner(init, src, dst, bound)),
            step_def: *step_def,
            env_args: env_args
                .iter()
                .map(|a| replace_term_inner(a, src, dst, bound))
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
            coll: Box::new(replace_term_inner(coll, src, dst, bound)),
            init: Box::new(replace_term_inner(init, src, dst, bound)),
            step_def: *step_def,
            env_args: env_args
                .iter()
                .map(|a| replace_term_inner(a, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            origin,
        } => VclTerm::ListMap {
            list: Box::new(replace_term_inner(list, src, dst, bound)),
            map_def: *map_def,
            env_args: env_args
                .iter()
                .map(|a| replace_term_inner(a, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            origin,
        } => VclTerm::ListFilter {
            list: Box::new(replace_term_inner(list, src, dst, bound)),
            pred_def: *pred_def,
            env_args: env_args
                .iter()
                .map(|a| replace_term_inner(a, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => VclTerm::MapMapValues {
            map: Box::new(replace_term_inner(map, src, dst, bound)),
            map_def: *map_def,
            env_args: env_args
                .iter()
                .map(|a| replace_term_inner(a, src, dst, bound))
                .collect(),
            origin: origin.clone(),
        },
        VclTerm::CheckedCheck {
            inner_ty,
            pred,
            expr,
            origin,
        } => VclTerm::CheckedCheck {
            inner_ty: inner_ty.clone(),
            pred: *pred,
            expr: Box::new(replace_term_inner(expr, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::CheckedFromProved {
            site_id,
            inner_ty,
            pred,
            expr,
            origin,
        } => VclTerm::CheckedFromProved {
            site_id: *site_id,
            inner_ty: inner_ty.clone(),
            pred: *pred,
            expr: Box::new(replace_term_inner(expr, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::CheckedValue { expr, origin } => VclTerm::CheckedValue {
            expr: Box::new(replace_term_inner(expr, src, dst, bound)),
            origin: origin.clone(),
        },
        VclTerm::IntCast {
            expr,
            from_ty,
            to_ty,
            checked,
            origin,
        } => VclTerm::IntCast {
            expr: Box::new(replace_term_inner(expr, src, dst, bound)),
            from_ty: from_ty.clone(),
            to_ty: to_ty.clone(),
            checked: *checked,
            origin: origin.clone(),
        },
    }
}

fn free_vars_term(term: &VclTerm) -> BTreeSet<VarId> {
    let mut out = BTreeSet::new();
    collect_fv_term(term, &BTreeSet::new(), &mut out);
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

fn collect_fv_term(term: &VclTerm, bound: &BTreeSet<VarId>, out: &mut BTreeSet<VarId>) {
    match term {
        VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
        VclTerm::Var { id, .. } => {
            if !bound.contains(id) {
                out.insert(*id);
            }
        }
        VclTerm::Let { var, val, body, .. } => {
            collect_fv_term(val, bound, out);
            let mut inner = bound.clone();
            inner.insert(*var);
            collect_fv_term(body, &inner, out);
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
        | VclTerm::IntCast { expr, .. } => collect_fv_term(expr, bound, out),
        VclTerm::Binary { lhs, rhs, .. }
        | VclTerm::ListCons {
            head: lhs,
            tail: rhs,
            ..
        } => {
            collect_fv_term(lhs, bound, out);
            collect_fv_term(rhs, bound, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_fv_term(cond, bound, out);
            collect_fv_term(then_branch, bound, out);
            collect_fv_term(else_branch, bound, out);
        }
        VclTerm::Call { args, .. }
        | VclTerm::TupleLit { items: args, .. }
        | VclTerm::ListLit { items: args, .. }
        | VclTerm::StructLit { fields: args, .. } => {
            for a in args {
                collect_fv_term(a, bound, out);
            }
        }
        VclTerm::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_fv_term(k, bound, out);
                collect_fv_term(v, bound, out);
            }
        }
        VclTerm::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_fv_term(p, bound, out);
            }
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            collect_fv_term(scrutinee, bound, out);
            for arm in arms {
                let mut inner = bound.clone();
                collect_pattern_vars(&arm.pattern, &mut inner);
                if let Some(g) = &arm.guard {
                    collect_fv_term(g, &inner, out);
                }
                collect_fv_term(&arm.body, &inner, out);
            }
        }
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, rhs } => {
                collect_fv_term(lhs, bound, out);
                collect_fv_term(rhs, bound, out);
            }
            VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                collect_fv_term(list, bound, out);
            }
            VclContainerOp::ListGet { list, index } => {
                collect_fv_term(list, bound, out);
                collect_fv_term(index, bound, out);
            }
            VclContainerOp::ListContains { list, elem }
            | VclContainerOp::ListPush { list, elem } => {
                collect_fv_term(list, bound, out);
                collect_fv_term(elem, bound, out);
            }
            VclContainerOp::MapLen { map }
            | VclContainerOp::MapKeys { map }
            | VclContainerOp::MapValues { map }
            | VclContainerOp::BytesLen { bytes: map }
            | VclContainerOp::BytesIsEmpty { bytes: map }
            | VclContainerOp::BytesToList { bytes: map }
            | VclContainerOp::BytesFromList { list: map } => collect_fv_term(map, bound, out),
            VclContainerOp::MapContains { map, key }
            | VclContainerOp::MapGet { map, key }
            | VclContainerOp::MapRemove { map, key }
            | VclContainerOp::BytesGet {
                bytes: map,
                index: key,
            } => {
                collect_fv_term(map, bound, out);
                collect_fv_term(key, bound, out);
            }
            VclContainerOp::MapSet { map, key, val }
            | VclContainerOp::BytesSlice {
                bytes: map,
                start: key,
                end: val,
            } => {
                collect_fv_term(map, bound, out);
                collect_fv_term(key, bound, out);
                collect_fv_term(val, bound, out);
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
            collect_fv_term(coll, bound, out);
            collect_fv_term(init, bound, out);
            for a in env_args {
                collect_fv_term(a, bound, out);
            }
        }
        VclTerm::ListMap { list, env_args, .. } | VclTerm::ListFilter { list, env_args, .. } => {
            collect_fv_term(list, bound, out);
            for a in env_args {
                collect_fv_term(a, bound, out);
            }
        }
        VclTerm::MapMapValues { map, env_args, .. } => {
            collect_fv_term(map, bound, out);
            for a in env_args {
                collect_fv_term(a, bound, out);
            }
        }
    }
}

fn collect_all_vars_in_prop(prop: &VclProp, out: &mut BTreeSet<VarId>) {
    match prop {
        VclProp::Eq(a, b) => {
            collect_all_vars_in_term(a, out);
            collect_all_vars_in_term(b, out);
        }
        VclProp::BoolTrue(t) => collect_all_vars_in_term(t, out),
        VclProp::Not(p) => collect_all_vars_in_prop(p, out),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_all_vars_in_prop(a, out);
            collect_all_vars_in_prop(b, out);
        }
        VclProp::Forall { var, body, .. } => {
            out.insert(*var);
            collect_all_vars_in_prop(body, out);
        }
    }
}

fn collect_all_vars_in_term(root: &VclTerm, out: &mut BTreeSet<VarId>) {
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
                VclContainerOp::ListConcat { lhs, rhs } => {
                    stack.push(lhs);
                    stack.push(rhs);
                }
                VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                    stack.push(list);
                }
                VclContainerOp::ListGet { list, index } => {
                    stack.push(list);
                    stack.push(index);
                }
                VclContainerOp::ListContains { list, elem }
                | VclContainerOp::ListPush { list, elem } => {
                    stack.push(list);
                    stack.push(elem);
                }
                VclContainerOp::MapLen { map }
                | VclContainerOp::MapKeys { map }
                | VclContainerOp::MapValues { map }
                | VclContainerOp::BytesLen { bytes: map }
                | VclContainerOp::BytesIsEmpty { bytes: map }
                | VclContainerOp::BytesToList { bytes: map }
                | VclContainerOp::BytesFromList { list: map } => stack.push(map),
                VclContainerOp::MapContains { map, key }
                | VclContainerOp::MapGet { map, key }
                | VclContainerOp::MapRemove { map, key }
                | VclContainerOp::BytesGet {
                    bytes: map,
                    index: key,
                } => {
                    stack.push(map);
                    stack.push(key);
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

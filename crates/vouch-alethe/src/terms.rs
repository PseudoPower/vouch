use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive};
use vouch_kernel::{
    AdmittedEnv, DefId, EnumId, ProofObligation, PropertyKind, StructId, VarId, VclBinOp,
    VclContainerOp, VclMatchArm, VclPattern, VclProp, VclTerm, VclType, VclUnaryOp, props_alpha_eq,
    subst_prop_many, subst_term_many, terms_alpha_eq,
};
use vouch_sir::SirModule;

use crate::ast::{AnchorArg, SExpr};
use crate::error::AletheError;

const MAX_TRANSLATE_DEPTH: usize = 512;

/// Unified translation result for an SMT-LIB2 expression.
/// Quantifier-free Boolean expressions carry BOTH their `VclTerm` (type `Bool`)
/// and their structured `VclProp` view so equality rules (`DefUnfold`, `Cong`, `Rewrite`)
/// and propositional rules (`and`, `or`, `implies`, `equiv*`) stay in exact lockstep.
#[derive(Debug, Clone)]
pub enum TranslatedExpr {
    Value(VclTerm, VclType),
    Bool { term: VclTerm, prop: VclProp },
    PropOnly(VclProp),
}

impl TranslatedExpr {
    pub fn as_term(&self, step_id: Option<&str>) -> Result<(VclTerm, VclType), AletheError> {
        match self {
            TranslatedExpr::Value(t, ty) => Ok((t.clone(), ty.clone())),
            TranslatedExpr::Bool { term, .. } => Ok((term.clone(), VclType::Bool)),
            TranslatedExpr::PropOnly(_) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "quantified formula cannot be used where a value term is required"
                    .to_string(),
            }),
        }
    }

    pub fn as_prop(&self, step_id: Option<&str>) -> Result<VclProp, AletheError> {
        match self {
            TranslatedExpr::Bool { prop, .. } | TranslatedExpr::PropOnly(prop) => Ok(prop.clone()),
            TranslatedExpr::Value(_, ty) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("expected Bool formula, got term of type {ty}"),
            }),
        }
    }

    pub fn eq_same(&self, other: &Self) -> bool {
        match (self, other) {
            (TranslatedExpr::Value(t1, ty1), TranslatedExpr::Value(t2, ty2)) => {
                ty1 == ty2 && terms_alpha_eq(t1, t2)
            }
            (
                TranslatedExpr::Bool { term: t1, prop: p1 },
                TranslatedExpr::Bool { term: t2, prop: p2 },
            ) => terms_alpha_eq(t1, t2) && props_alpha_eq(p1, p2),
            (TranslatedExpr::PropOnly(p1), TranslatedExpr::PropOnly(p2)) => props_alpha_eq(p1, p2),
            _ => false,
        }
    }
}

#[derive(Debug, Clone)]
enum VarBinding {
    Var(VarId, VclType),
    Alias(Box<TranslatedExpr>),
}

#[derive(Debug, Clone)]
struct DefineFunMacro {
    params: Vec<(String, VclType)>,
    ret_ty: VclType,
    body: SExpr,
}

/// Stripped structure of a closed `ProofObligation`:
/// `∀ params. ant_0 ==> ... ==> ant_{m-1} ==> conclusion`.
#[derive(Debug, Clone)]
pub struct PeeledObligation {
    pub forall_params: Vec<(VarId, String, VclType)>,
    pub antecedents: Vec<VclProp>,
    pub conclusion: VclProp,
}

/// Peel top-level `Forall` quantifiers and outer `Implies` chain from `ob.goal`,
/// assigning human parameter names from `SirModule` where available (falling back to `v$<id>`).
pub fn peel_obligation(module: &SirModule, ob: &ProofObligation) -> PeeledObligation {
    let mut raw_params: Vec<(VarId, VclType)> = Vec::new();
    let mut cur = ob.goal.clone();
    while let VclProp::Forall { var, ty, body } = cur {
        raw_params.push((var, ty));
        cur = *body;
    }

    let human_names = extract_obligation_param_names(module, ob, &raw_params);
    let mut forall_params = Vec::with_capacity(raw_params.len());
    for ((vid, ty), name) in raw_params.into_iter().zip(human_names) {
        forall_params.push((vid, name, ty));
    }

    let mut antecedents = Vec::new();
    while let VclProp::Implies(ant, cons) = cur {
        antecedents.push(*ant);
        cur = *cons;
    }

    PeeledObligation {
        forall_params,
        antecedents,
        conclusion: cur,
    }
}

fn extract_obligation_param_names(
    module: &SirModule,
    ob: &ProofObligation,
    params: &[(VarId, VclType)],
) -> Vec<String> {
    let fallback = || -> Vec<String> { params.iter().map(|(v, _)| format!("v${}", v.0)).collect() };

    let contract = module
        .contracts
        .iter()
        .find(|c| c.name == ob.id.contract_name && c.version == ob.id.contract_version);

    let candidate_names: Option<Vec<String>> = match ob.id.property_kind {
        PropertyKind::ContractEnsures | PropertyKind::AdapterOk => {
            contract.map(|c| c.params.iter().map(|p| p.name.clone()).collect())
        }
        PropertyKind::CheckerSoundness => {
            if let Some(c) = contract {
                if let Some(idx_str) = ob.id.law_name.strip_prefix("ensures_")
                    && let Ok(idx) = idx_str.parse::<usize>()
                    && let Some(ens) = c.ensures.get(idx)
                {
                    let mut names: Vec<String> = c.params.iter().map(|p| p.name.clone()).collect();
                    names.push(ens.binder_name.clone());
                    Some(names)
                } else {
                    let raw_law_name = ob
                        .id
                        .law_name
                        .strip_prefix("law::")
                        .unwrap_or(&ob.id.law_name);
                    module
                        .laws
                        .iter()
                        .find(|l| l.target_contract == c.id && l.name == raw_law_name)
                        .map(|l| {
                            let mut names: Vec<String> =
                                l.params.iter().map(|p| p.name.clone()).collect();
                            names.push("result".to_string());
                            names
                        })
                }
            } else {
                None
            }
        }
        PropertyKind::ContractLaw => contract.and_then(|c| {
            module
                .laws
                .iter()
                .find(|l| l.target_contract == c.id && l.name == ob.id.law_name)
                .map(|l| l.params.iter().map(|p| p.name.clone()).collect())
        }),
        PropertyKind::UserTheorem | PropertyKind::CheckedConstruct => module
            .find_function(&ob.id.target_name)
            .map(|f| f.params.iter().map(|p| p.name.clone()).collect()),
    };

    let Some(names) = candidate_names else {
        return fallback();
    };
    if names.len() != params.len() {
        return fallback();
    }

    // Ensure uniqueness; disambiguate duplicates with canonical `v$<id>` names.
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(names.len());
    for (name, (vid, _)) in names.into_iter().zip(params) {
        if !name.is_empty() && seen.insert(name.clone()) {
            out.push(name);
        } else {
            out.push(format!("v${}", vid.0));
        }
    }
    out
}

/// Canonical propositional encoding of n-ary `(and p1 ... pn)`: right-associated `VclProp::And`.
pub fn fold_and_props(props: &[VclProp]) -> VclProp {
    match props {
        [] => VclProp::BoolTrue(VclTerm::bool_lit(true)),
        [only] => only.clone(),
        [first, rest @ ..] => VclProp::And(Box::new(first.clone()), Box::new(fold_and_props(rest))),
    }
}

/// Flatten right-associated `VclProp::And` into conjuncts.
pub fn flatten_and_props(prop: &VclProp) -> Vec<VclProp> {
    let mut out = Vec::new();
    let mut cur = prop;
    while let VclProp::And(a, b) = cur {
        out.push((**a).clone());
        cur = b;
    }
    out.push(cur.clone());
    out
}

/// Canonical propositional encoding of n-ary `(or p1 ... pn)`:
/// `Not(p1) ==> Not(p2) ==> ... ==> pn`.
pub fn fold_or_props(props: &[VclProp]) -> VclProp {
    match props {
        [] => VclProp::BoolTrue(VclTerm::bool_lit(false)),
        [only] => only.clone(),
        [first, rest @ ..] => VclProp::Implies(
            Box::new(VclProp::Not(Box::new(first.clone()))),
            Box::new(fold_or_props(rest)),
        ),
    }
}

/// Flatten right-associated `Not(p1) ==> ... ==> pn` back into disjuncts (up to `max_len` or all).
pub fn flatten_or_props(prop: &VclProp) -> Vec<VclProp> {
    let mut out = Vec::new();
    let mut cur = prop;
    while let VclProp::Implies(ant, cons) = cur {
        if let VclProp::Not(inner) = ant.as_ref() {
            out.push((**inner).clone());
            cur = cons;
        } else {
            break;
        }
    }
    out.push(cur.clone());
    out
}

/// Canonical right-associated `(and t1 ... tn)` as short-circuit `VclTerm::If`.
pub fn fold_and_terms(terms: &[VclTerm]) -> VclTerm {
    match terms {
        [] => VclTerm::bool_lit(true),
        [only] => only.clone(),
        [first, rest @ ..] => VclTerm::and_short_circuit(first.clone(), fold_and_terms(rest), None),
    }
}

/// Canonical right-associated `(or t1 ... tn)` as short-circuit `VclTerm::If`.
pub fn fold_or_terms(terms: &[VclTerm]) -> VclTerm {
    match terms {
        [] => VclTerm::bool_lit(false),
        [only] => only.clone(),
        [first, rest @ ..] => VclTerm::or_short_circuit(first.clone(), fold_or_terms(rest), None),
    }
}

/// Canonical right-associated `(=> t1 ... tn)` as `or(!t1, ...)`.
pub fn fold_implies_terms(terms: &[VclTerm]) -> VclTerm {
    match terms {
        [] => VclTerm::bool_lit(true),
        [only] => only.clone(),
        [first, rest @ ..] => VclTerm::or_short_circuit(
            VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr: Box::new(first.clone()),
                origin: None,
            },
            fold_implies_terms(rest),
            None,
        ),
    }
}

/// Canonical right-associated `(=> p1 ... pn)`.
pub fn fold_implies_props(props: &[VclProp]) -> VclProp {
    match props {
        [] => VclProp::BoolTrue(VclTerm::bool_lit(true)),
        [only] => only.clone(),
        [first, rest @ ..] => {
            VclProp::Implies(Box::new(first.clone()), Box::new(fold_implies_props(rest)))
        }
    }
}

/// Canonical SMT-LIB2 sort name for a `VclType`, shared between `terms.rs` and `smt_driver.rs`.
pub fn smt_sort_name(ty: &VclType, admitted: &AdmittedEnv) -> String {
    match ty {
        VclType::Bool => "Bool".to_string(),
        VclType::Int => "Int".to_string(),
        VclType::I64 => "I64".to_string(),
        VclType::U64 => "U64".to_string(),
        VclType::U32 => "U32".to_string(),
        VclType::U8 => "U8".to_string(),
        VclType::Bytes => "Bytes".to_string(),
        VclType::Unit => "Unit".to_string(),
        VclType::Option(inner) => format!("Option_{}", smt_sort_name(inner, admitted)),
        VclType::List(inner) => format!("List_{}", smt_sort_name(inner, admitted)),
        VclType::Map(k, v) => format!(
            "Map_{}_{}",
            smt_sort_name(k, admitted),
            smt_sort_name(v, admitted)
        ),
        VclType::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(|t| smt_sort_name(t, admitted)).collect();
            format!("Tuple_{}", parts.join("_"))
        }
        VclType::Struct(id) => admitted
            .get_struct(*id)
            .map(|s| format!("Struct_{}", s.name))
            .unwrap_or_else(|| format!("Struct_{}", id.0)),
        VclType::Enum(id) => admitted
            .get_enum(*id)
            .map(|e| format!("Enum_{}", e.name))
            .unwrap_or_else(|| format!("Enum_{}", id.0)),
        VclType::Step { ret_ty, state_ty } => format!(
            "Step_{}_{}",
            smt_sort_name(ret_ty, admitted),
            smt_sort_name(state_ty, admitted)
        ),
        VclType::Checked { pred, .. } => admitted
            .get(*pred)
            .map(|d| format!("Checked_{}", d.def.name))
            .unwrap_or_else(|| format!("Checked_{}", pred.0)),
    }
}

/// Environment for translating SMT-LIB2 / Alethe S-expressions into typed VCL terms and propositions.
pub struct TermEnv<'a> {
    admitted: &'a AdmittedEnv,
    defs_by_name: BTreeMap<String, DefId>,
    structs_by_name: BTreeMap<String, StructId>,
    enums_by_name: BTreeMap<String, EnumId>,
    enum_variants_by_name: BTreeMap<String, (EnumId, usize)>,
    sorts_by_name: BTreeMap<String, VclType>,
    scopes: Vec<BTreeMap<String, VarBinding>>,
    named_terms: BTreeMap<String, TranslatedExpr>,
    define_funs: BTreeMap<String, DefineFunMacro>,
    next_var_id: u32,
    depth: usize,
}

impl<'a> TermEnv<'a> {
    pub fn new(admitted: &'a AdmittedEnv, peeled: &PeeledObligation, ob: &ProofObligation) -> Self {
        let mut defs_by_name = BTreeMap::new();
        let mut structs_by_name = BTreeMap::new();
        let mut enums_by_name = BTreeMap::new();
        let mut enum_variants_by_name = BTreeMap::new();
        let mut sorts_by_name = BTreeMap::new();

        let mut max_var = 0u32;
        collect_vars_in_prop(&ob.goal, &mut max_var);

        for (def_id, adef) in admitted.iter() {
            defs_by_name.insert(adef.def.name.clone(), *def_id);
            for (vid, _, ty) in &adef.def.params {
                max_var = max_var.max(vid.0);
                register_sort_recursive(ty, admitted, &mut sorts_by_name);
            }
            register_sort_recursive(&adef.def.ret_ty, admitted, &mut sorts_by_name);
            if let Some(req) = &adef.def.requires {
                collect_vars_in_term(req, &mut max_var);
            }
            collect_vars_in_term(&adef.def.body, &mut max_var);
        }

        // Collect all struct and enum declarations reachable from admitted defs and obligation types.
        let mut discovered_structs = BTreeSet::new();
        let mut discovered_enums = BTreeSet::new();
        for (_, adef) in admitted.iter() {
            for (_, _, ty) in &adef.def.params {
                collect_nominal_ids(ty, &mut discovered_structs, &mut discovered_enums);
            }
            collect_nominal_ids(
                &adef.def.ret_ty,
                &mut discovered_structs,
                &mut discovered_enums,
            );
        }
        for (_, _, ty) in &peeled.forall_params {
            register_sort_recursive(ty, admitted, &mut sorts_by_name);
            collect_nominal_ids(ty, &mut discovered_structs, &mut discovered_enums);
        }
        // Also probe small IDs so even structs/enums only mentioned in bodies are found.
        for raw_id in 0..256u32 {
            if let Some(sd) = admitted.get_struct(StructId(raw_id)) {
                discovered_structs.insert(sd.id);
            }
            if let Some(ed) = admitted.get_enum(EnumId(raw_id)) {
                discovered_enums.insert(ed.id);
            }
        }

        for sid in discovered_structs {
            if let Some(sd) = admitted.get_struct(sid) {
                structs_by_name.insert(sd.name.clone(), sid);
                sorts_by_name.insert(sd.name.clone(), VclType::Struct(sid));
                sorts_by_name.insert(format!("Struct_{}", sd.name), VclType::Struct(sid));
                sorts_by_name.insert(format!("Struct_{}", sid.0), VclType::Struct(sid));
                for (_, fty) in &sd.fields {
                    register_sort_recursive(fty, admitted, &mut sorts_by_name);
                }
            }
        }
        for eid in discovered_enums {
            if let Some(ed) = admitted.get_enum(eid) {
                enums_by_name.insert(ed.name.clone(), eid);
                sorts_by_name.insert(ed.name.clone(), VclType::Enum(eid));
                sorts_by_name.insert(format!("Enum_{}", ed.name), VclType::Enum(eid));
                sorts_by_name.insert(format!("Enum_{}", eid.0), VclType::Enum(eid));
                for (vidx, (vname, payload_ty)) in ed.variants.iter().enumerate() {
                    enum_variants_by_name.insert(format!("{}::{vname}", ed.name), (eid, vidx));
                    if let Some(pty) = payload_ty {
                        register_sort_recursive(pty, admitted, &mut sorts_by_name);
                    }
                }
            }
        }

        let mut root_scope = BTreeMap::new();
        for (vid, name, ty) in &peeled.forall_params {
            max_var = max_var.max(vid.0);
            root_scope.insert(name.clone(), VarBinding::Var(*vid, ty.clone()));
            let canonical = format!("v${}", vid.0);
            if canonical != *name {
                root_scope.insert(canonical, VarBinding::Var(*vid, ty.clone()));
            }
        }

        Self {
            admitted,
            defs_by_name,
            structs_by_name,
            enums_by_name,
            enum_variants_by_name,
            sorts_by_name,
            scopes: vec![root_scope],
            named_terms: BTreeMap::new(),
            define_funs: BTreeMap::new(),
            next_var_id: max_var.saturating_add(1).max(1_000_000),
            depth: 0,
        }
    }

    pub fn admitted(&self) -> &'a AdmittedEnv {
        self.admitted
    }

    pub fn infer_type(&self, term: &VclTerm) -> Option<VclType> {
        let mut vcl_scope = BTreeMap::new();
        for scope in &self.scopes {
            for binding in scope.values() {
                if let VarBinding::Var(vid, ty) = binding {
                    vcl_scope.insert(*vid, ty.clone());
                }
            }
        }
        infer_term_type(term, &vcl_scope, self.admitted)
    }

    pub fn alloc_fresh_var(&mut self) -> Result<VarId, AletheError> {
        let id = self.next_var_id;
        self.next_var_id =
            self.next_var_id
                .checked_add(1)
                .ok_or_else(|| AletheError::InvalidStep {
                    step_id: "<allocator>".to_string(),
                    message: "exhausted fresh VarId space".to_string(),
                })?;
        Ok(VarId(id))
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    fn current_scope_mut(
        &mut self,
        step_id: Option<&str>,
    ) -> Result<&mut BTreeMap<String, VarBinding>, AletheError> {
        self.scopes
            .last_mut()
            .ok_or_else(|| AletheError::InvalidStep {
                step_id: step_id.unwrap_or("<term-env>").to_string(),
                message: "term translation scope stack is empty".to_string(),
            })
    }

    fn admitted_def(
        &self,
        def_id: DefId,
        step_id: Option<&str>,
    ) -> Result<&vouch_kernel::AdmittedDef, AletheError> {
        self.admitted
            .get(def_id)
            .ok_or_else(|| AletheError::UnknownSymbol {
                step_id: step_id.map(str::to_string),
                symbol: format!("def#{}", def_id.0),
            })
    }

    fn admitted_enum(
        &self,
        enum_id: EnumId,
        step_id: Option<&str>,
    ) -> Result<&vouch_kernel::VclEnumDecl, AletheError> {
        self.admitted
            .get_enum(enum_id)
            .ok_or_else(|| AletheError::UnknownSymbol {
                step_id: step_id.map(str::to_string),
                symbol: format!("enum#{}", enum_id.0),
            })
    }

    fn admitted_struct(
        &self,
        struct_id: StructId,
        step_id: Option<&str>,
    ) -> Result<&vouch_kernel::VclStructDecl, AletheError> {
        self.admitted
            .get_struct(struct_id)
            .ok_or_else(|| AletheError::UnknownSymbol {
                step_id: step_id.map(str::to_string),
                symbol: format!("struct#{}", struct_id.0),
            })
    }

    pub fn apply_anchor_args(
        &mut self,
        args: &[AnchorArg],
        step_id: &str,
    ) -> Result<Vec<(VarId, VclType)>, AletheError> {
        // Evaluate all `(:= var term)` RHS values in the outer scope before binding.
        let mut evaluated_assigns = Vec::new();
        let mut var_decls = Vec::new();
        for arg in args {
            match arg {
                AnchorArg::Assign { var, term } => {
                    let val = self.translate_unified(term, Some(step_id))?;
                    evaluated_assigns.push((var.clone(), val));
                }
                AnchorArg::VarDecl { var, sort } => {
                    let ty = self.parse_sort(sort, Some(step_id))?;
                    let vid = self.alloc_fresh_var()?;
                    var_decls.push((var.clone(), vid, ty));
                }
            }
        }

        let scope = self.current_scope_mut(Some(step_id))?;
        for (var, val) in evaluated_assigns {
            scope.insert(var, VarBinding::Alias(Box::new(val)));
        }
        let mut introduced = Vec::with_capacity(var_decls.len());
        for (var, vid, ty) in var_decls {
            scope.insert(var, VarBinding::Var(vid, ty.clone()));
            introduced.push((vid, ty));
        }
        Ok(introduced)
    }

    pub fn register_define_fun(
        &mut self,
        name: &str,
        params: &[(String, SExpr)],
        ret_sort: &SExpr,
        body: &SExpr,
    ) -> Result<(), AletheError> {
        let mut parsed_params = Vec::with_capacity(params.len());
        for (pname, psort) in params {
            let pty = self.parse_sort(psort, None)?;
            parsed_params.push((pname.clone(), pty));
        }
        let ret_ty = self.parse_sort(ret_sort, None)?;
        self.define_funs.insert(
            name.to_string(),
            DefineFunMacro {
                params: parsed_params,
                ret_ty,
                body: body.clone(),
            },
        );
        Ok(())
    }

    pub fn parse_sort(&self, sort: &SExpr, step_id: Option<&str>) -> Result<VclType, AletheError> {
        match sort {
            SExpr::Symbol(s) => match s.as_str() {
                "Int" => Ok(VclType::Int),
                "Bool" => Ok(VclType::Bool),
                "I64" | "i64" => Ok(VclType::I64),
                "U64" | "u64" => Ok(VclType::U64),
                "U32" | "u32" => Ok(VclType::U32),
                "U8" | "u8" => Ok(VclType::U8),
                "Bytes" => Ok(VclType::Bytes),
                "Unit" => Ok(VclType::Unit),
                other => {
                    if let Some(ty) = self.sorts_by_name.get(other) {
                        Ok(ty.clone())
                    } else if let Some(sid) = self.structs_by_name.get(other) {
                        Ok(VclType::Struct(*sid))
                    } else if let Some(eid) = self.enums_by_name.get(other) {
                        Ok(VclType::Enum(*eid))
                    } else {
                        Err(AletheError::UnknownSymbol {
                            step_id: step_id.map(str::to_string),
                            symbol: other.to_string(),
                        })
                    }
                }
            },
            SExpr::List(items) if !items.is_empty() => {
                let head = items[0]
                    .as_symbol()
                    .ok_or_else(|| AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: "parametric sort head must be a symbol".to_string(),
                    })?;
                match head {
                    "List" if items.len() == 2 => Ok(VclType::List(Box::new(
                        self.parse_sort(&items[1], step_id)?,
                    ))),
                    "Option" if items.len() == 2 => Ok(VclType::Option(Box::new(
                        self.parse_sort(&items[1], step_id)?,
                    ))),
                    "Map" if items.len() == 3 => Ok(VclType::Map(
                        Box::new(self.parse_sort(&items[1], step_id)?),
                        Box::new(self.parse_sort(&items[2], step_id)?),
                    )),
                    "Tuple" => {
                        let mut tys = Vec::with_capacity(items.len() - 1);
                        for it in &items[1..] {
                            tys.push(self.parse_sort(it, step_id)?);
                        }
                        if tys.is_empty() {
                            Ok(VclType::Unit)
                        } else {
                            Ok(VclType::Tuple(tys))
                        }
                    }
                    other => Err(AletheError::UnknownSymbol {
                        step_id: step_id.map(str::to_string),
                        symbol: other.to_string(),
                    }),
                }
            }
            _ => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "invalid sort expression".to_string(),
            }),
        }
    }

    pub fn translate_prop(
        &mut self,
        expr: &SExpr,
        step_id: Option<&str>,
    ) -> Result<VclProp, AletheError> {
        let translated = self.translate_unified(expr, step_id)?;
        translated.as_prop(step_id)
    }

    pub fn translate_term(
        &mut self,
        expr: &SExpr,
        step_id: Option<&str>,
    ) -> Result<(VclTerm, VclType), AletheError> {
        let translated = self.translate_unified(expr, step_id)?;
        translated.as_term(step_id)
    }

    pub fn translate_unified(
        &mut self,
        expr: &SExpr,
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if self.depth >= MAX_TRANSLATE_DEPTH {
            return Err(AletheError::InvalidStep {
                step_id: step_id.unwrap_or("<term>").to_string(),
                message: format!(
                    "term translation depth exceeded maximum limit ({MAX_TRANSLATE_DEPTH})"
                ),
            });
        }
        self.depth += 1;
        let res = self.translate_unified_inner(expr, None, step_id);
        self.depth -= 1;
        res
    }

    fn translate_with_hint(
        &mut self,
        expr: &SExpr,
        expected_ty: Option<&VclType>,
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if self.depth >= MAX_TRANSLATE_DEPTH {
            return Err(AletheError::InvalidStep {
                step_id: step_id.unwrap_or("<term>").to_string(),
                message: format!(
                    "term translation depth exceeded maximum limit ({MAX_TRANSLATE_DEPTH})"
                ),
            });
        }
        self.depth += 1;
        let res = self.translate_unified_inner(expr, expected_ty, step_id);
        self.depth -= 1;
        res
    }

    fn lookup_var(&self, name: &str) -> Option<VarBinding> {
        for scope in self.scopes.iter().rev() {
            if let Some(binding) = scope.get(name) {
                return Some(binding.clone());
            }
        }
        None
    }

    fn translate_unified_inner(
        &mut self,
        expr: &SExpr,
        expected_ty: Option<&VclType>,
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        match expr {
            SExpr::Numeral(n) => {
                if expected_ty == Some(&VclType::U64)
                    && !n.is_negative()
                    && let Some(u) = n.to_u64()
                {
                    return Ok(TranslatedExpr::Value(VclTerm::u64_lit(u), VclType::U64));
                }
                Ok(TranslatedExpr::Value(
                    VclTerm::int_lit(n.clone()),
                    VclType::Int,
                ))
            }
            SExpr::Rational(_, _) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "rational literals are only valid in Farkas `:args`, not VCL terms"
                    .to_string(),
            }),
            SExpr::StringLit(_) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "string literals are not valid VCL terms".to_string(),
            }),
            SExpr::Symbol(sym) => self.translate_symbol(sym, step_id),
            SExpr::List(items) => self.translate_list(items, step_id),
        }
    }

    fn translate_symbol(
        &mut self,
        sym: &str,
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        match sym {
            "true" => {
                let t = VclTerm::bool_lit(true);
                return Ok(TranslatedExpr::Bool {
                    prop: VclProp::BoolTrue(t.clone()),
                    term: t,
                });
            }
            "false" => {
                let t = VclTerm::bool_lit(false);
                return Ok(TranslatedExpr::Bool {
                    prop: VclProp::BoolTrue(t.clone()),
                    term: t,
                });
            }
            _ => {}
        }

        if let Some(binding) = self.lookup_var(sym) {
            return match binding {
                VarBinding::Var(vid, VclType::Bool) => {
                    let t = VclTerm::var(vid);
                    Ok(TranslatedExpr::Bool {
                        prop: VclProp::BoolTrue(t.clone()),
                        term: t,
                    })
                }
                VarBinding::Var(vid, ty) => Ok(TranslatedExpr::Value(VclTerm::var(vid), ty)),
                VarBinding::Alias(val) => Ok(*val),
            };
        }

        if let Some(named) = self.named_terms.get(sym) {
            return Ok(named.clone());
        }

        if let Some(macro_def) = self.define_funs.get(sym).cloned() {
            if !macro_def.params.is_empty() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "define-fun '{sym}' expects {} argument(s), got 0",
                        macro_def.params.len()
                    ),
                });
            }
            let expanded = self.translate_unified(&macro_def.body, step_id)?;
            self.check_macro_ret_ty(sym, &macro_def.ret_ty, &expanded, step_id)?;
            return Ok(expanded);
        }

        if let Some(&def_id) = self.defs_by_name.get(sym) {
            let def = &self.admitted_def(def_id, step_id)?.def;
            if !def.params.is_empty() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "function '{sym}' expects {} argument(s), got 0",
                        def.params.len()
                    ),
                });
            }
            let term = VclTerm::Call {
                callee: def_id,
                args: vec![],
                origin: None,
            };
            return Ok(wrap_term_expr(term, def.ret_ty.clone()));
        }

        if let Some(&(enum_id, variant_idx)) = self.enum_variants_by_name.get(sym) {
            let ed = self.admitted_enum(enum_id, step_id)?;
            if ed.variants[variant_idx].1.is_some() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!("enum variant '{sym}' requires a payload argument"),
                });
            }
            return Ok(TranslatedExpr::Value(
                VclTerm::EnumLit {
                    id: enum_id,
                    variant_idx,
                    payload: None,
                    origin: None,
                },
                VclType::Enum(enum_id),
            ));
        }

        Err(AletheError::UnknownSymbol {
            step_id: step_id.map(str::to_string),
            symbol: sym.to_string(),
        })
    }

    fn translate_list(
        &mut self,
        items: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if items.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "empty list `()` is not a valid term".to_string(),
            });
        }

        let Some(head) = items[0].as_symbol() else {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "term application head must be a symbol".to_string(),
            });
        };

        match head {
            "!" => self.translate_annotated(&items[1..], step_id),
            "let" => self.translate_let(&items[1..], step_id),
            "forall" => self.translate_forall(&items[1..], step_id),
            "not" => self.translate_not(&items[1..], step_id),
            "and" => self.translate_and(&items[1..], step_id),
            "or" => self.translate_or(&items[1..], step_id),
            "=>" => self.translate_implies(&items[1..], step_id),
            "=" => self.translate_eq(&items[1..], step_id),
            "distinct" => self.translate_distinct(&items[1..], step_id),
            "ite" => self.translate_ite(&items[1..], step_id),
            "+" => self.translate_nary_int_op(VclBinOp::Add, "+", &items[1..], step_id),
            "-" => self.translate_minus(&items[1..], step_id),
            "*" => self.translate_nary_int_op(VclBinOp::Mul, "*", &items[1..], step_id),
            "div" => self.translate_binary_int_op(VclBinOp::Div, "div", &items[1..], step_id),
            "mod" => self.translate_binary_int_op(VclBinOp::Mod, "mod", &items[1..], step_id),
            "<" => self.translate_cmp(VclBinOp::Lt, "<", &items[1..], step_id),
            "<=" => self.translate_cmp(VclBinOp::Le, "<=", &items[1..], step_id),
            ">" => self.translate_cmp(VclBinOp::Gt, ">", &items[1..], step_id),
            ">=" => self.translate_cmp(VclBinOp::Ge, ">=", &items[1..], step_id),
            "u64" => self.translate_u64_lit(&items[1..], step_id),
            "map_keys" | "map_values_list" | "map_values" | "list_sum" | "list_len"
            | "list_get" | "list_contains" | "list_push" | "list_concat" | "map_len"
            | "map_contains" | "map_get" | "map_set" | "map_remove" => {
                self.translate_container_op(head, &items[1..], step_id)
            }
            other if other == "checked_value" || other.starts_with("checked_value$") => {
                self.translate_checked_value(other, &items[1..], step_id)
            }
            other => self.translate_call_or_macro(other, &items[1..], step_id),
        }
    }

    fn translate_annotated(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() < 3 || args.len() % 2 != 1 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "annotated term must have form `(! <expr> :named <symbol>)`".to_string(),
            });
        }
        let inner = self.translate_unified(&args[0], step_id)?;
        let mut idx = 1usize;
        while idx < args.len() {
            let attr = args[idx]
                .as_symbol()
                .ok_or_else(|| AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: "annotation attribute must be a keyword symbol".to_string(),
                })?;
            if attr != ":named" {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!("unsupported term annotation attribute '{attr}'"),
                });
            }
            let name = args[idx + 1]
                .as_symbol()
                .ok_or_else(|| AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: "`:named` attribute value must be a symbol".to_string(),
                })?;
            if let Some(existing) = self.named_terms.get(name) {
                if !existing.eq_same(&inner) {
                    return Err(AletheError::InvalidStep {
                        step_id: step_id.unwrap_or("<term>").to_string(),
                        message: format!("conflicting redefinition of named shared term '{name}'"),
                    });
                }
            } else {
                self.named_terms.insert(name.to_string(), inner.clone());
            }
            idx += 2;
        }
        Ok(inner)
    }

    fn translate_let(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "let expects `(let ((x e) ...) body)`".to_string(),
            });
        }
        let bindings_list = args[0].as_list().ok_or_else(|| AletheError::TypeMismatch {
            step_id: step_id.map(str::to_string),
            message: "let bindings must be a list `((x e) ...)`".to_string(),
        })?;
        if bindings_list.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "let requires at least one binding".to_string(),
            });
        }

        // SMT-LIB2 parallel `let`: evaluate all RHS values in the outer scope first.
        let mut evaluated = Vec::with_capacity(bindings_list.len());
        let mut seen = BTreeSet::new();
        for b in bindings_list {
            let pair = b.as_list().ok_or_else(|| AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "let binding must be `(var expr)`".to_string(),
            })?;
            if pair.len() != 2 {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: "let binding must have form `(var expr)`".to_string(),
                });
            }
            let vname = pair[0]
                .as_symbol()
                .ok_or_else(|| AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: "let binding variable must be a symbol".to_string(),
                })?
                .to_string();
            if !seen.insert(vname.clone()) {
                return Err(AletheError::InvalidStep {
                    step_id: step_id.unwrap_or("<let>").to_string(),
                    message: format!("duplicate variable '{vname}' in parallel let"),
                });
            }
            let val = self.translate_unified(&pair[1], step_id)?;
            evaluated.push((vname, val));
        }

        let all_have_terms = evaluated
            .iter()
            .all(|(_, v)| !matches!(v, TranslatedExpr::PropOnly(_)));

        self.push_scope();
        let result = if all_have_terms {
            let mut let_vars: Vec<(VarId, VclType, VclTerm)> = Vec::with_capacity(evaluated.len());
            let mut subst = BTreeMap::new();
            for (vname, val) in evaluated {
                let (vterm, vty) = val.as_term(step_id)?;
                let fresh = self.alloc_fresh_var()?;
                self.current_scope_mut(step_id)?
                    .insert(vname, VarBinding::Var(fresh, vty.clone()));
                subst.insert(fresh, vterm.clone());
                let_vars.push((fresh, vty, vterm));
            }
            let body_res = self.translate_unified(&args[1], step_id)?;
            match body_res {
                TranslatedExpr::Value(mut tb, ty_b) => {
                    for (vid, ty, val_t) in let_vars.into_iter().rev() {
                        tb = VclTerm::Let {
                            var: vid,
                            ty,
                            val: Box::new(val_t),
                            body: Box::new(tb),
                            origin: None,
                        };
                    }
                    Ok(TranslatedExpr::Value(tb, ty_b))
                }
                TranslatedExpr::Bool {
                    term: mut tb,
                    prop: pb,
                } => {
                    for (vid, ty, val_t) in let_vars.into_iter().rev() {
                        tb = VclTerm::Let {
                            var: vid,
                            ty,
                            val: Box::new(val_t),
                            body: Box::new(tb),
                            origin: None,
                        };
                    }
                    let subst_prop = subst_prop_many(&pb, &subst);
                    Ok(TranslatedExpr::Bool {
                        term: tb,
                        prop: subst_prop,
                    })
                }
                TranslatedExpr::PropOnly(pb) => {
                    Ok(TranslatedExpr::PropOnly(subst_prop_many(&pb, &subst)))
                }
            }
        } else {
            for (vname, val) in evaluated {
                self.current_scope_mut(step_id)?
                    .insert(vname, VarBinding::Alias(Box::new(val)));
            }
            self.translate_unified(&args[1], step_id)
        };
        self.pop_scope();
        result
    }

    fn translate_forall(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "forall expects `(forall ((x Sort) ...) body)`".to_string(),
            });
        }
        let vars_list = args[0].as_list().ok_or_else(|| AletheError::TypeMismatch {
            step_id: step_id.map(str::to_string),
            message: "forall variable list must be `((x Sort) ...)`".to_string(),
        })?;
        if vars_list.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "forall requires at least one bound variable".to_string(),
            });
        }

        let mut binders = Vec::with_capacity(vars_list.len());
        self.push_scope();
        let res = (|| {
            for item in vars_list {
                let pair = item.as_list().ok_or_else(|| AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: "forall binder must be `(var Sort)`".to_string(),
                })?;
                if pair.len() != 2 {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: "forall binder must have form `(var Sort)`".to_string(),
                    });
                }
                let vname = pair[0]
                    .as_symbol()
                    .ok_or_else(|| AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: "forall variable name must be a symbol".to_string(),
                    })?
                    .to_string();
                let ty = self.parse_sort(&pair[1], step_id)?;
                let fresh = self.alloc_fresh_var()?;
                self.current_scope_mut(step_id)?
                    .insert(vname, VarBinding::Var(fresh, ty.clone()));
                binders.push((fresh, ty));
            }
            let mut body_prop = self.translate_prop(&args[1], step_id)?;
            for (vid, ty) in binders.into_iter().rev() {
                body_prop = VclProp::Forall {
                    var: vid,
                    ty,
                    body: Box::new(body_prop),
                };
            }
            Ok(TranslatedExpr::PropOnly(body_prop))
        })();
        self.pop_scope();
        res
    }

    fn translate_not(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 1 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`not` expects 1 argument, got {}", args.len()),
            });
        }
        match self.translate_unified(&args[0], step_id)? {
            TranslatedExpr::Bool { term, prop } => Ok(TranslatedExpr::Bool {
                term: VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: Box::new(term),
                    origin: None,
                },
                prop: VclProp::Not(Box::new(prop)),
            }),
            TranslatedExpr::PropOnly(prop) => {
                Ok(TranslatedExpr::PropOnly(VclProp::Not(Box::new(prop))))
            }
            TranslatedExpr::Value(_, ty) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`not` expects Bool, got {ty}"),
            }),
        }
    }

    fn translate_and(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "`and` expects at least 1 argument".to_string(),
            });
        }
        let mut props = Vec::with_capacity(args.len());
        let mut terms: Option<Vec<VclTerm>> = Some(Vec::with_capacity(args.len()));
        for a in args {
            match self.translate_unified(a, step_id)? {
                TranslatedExpr::Bool { term, prop } => {
                    props.push(prop);
                    if let Some(ts) = &mut terms {
                        ts.push(term);
                    }
                }
                TranslatedExpr::PropOnly(prop) => {
                    props.push(prop);
                    terms = None;
                }
                TranslatedExpr::Value(_, ty) => {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!("`and` expects Bool arguments, got {ty}"),
                    });
                }
            }
        }
        let prop = fold_and_props(&props);
        match terms {
            Some(ts) => Ok(TranslatedExpr::Bool {
                term: fold_and_terms(&ts),
                prop,
            }),
            None => Ok(TranslatedExpr::PropOnly(prop)),
        }
    }

    fn translate_or(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "`or` expects at least 1 argument".to_string(),
            });
        }
        let mut props = Vec::with_capacity(args.len());
        let mut terms: Option<Vec<VclTerm>> = Some(Vec::with_capacity(args.len()));
        for a in args {
            match self.translate_unified(a, step_id)? {
                TranslatedExpr::Bool { term, prop } => {
                    props.push(prop);
                    if let Some(ts) = &mut terms {
                        ts.push(term);
                    }
                }
                TranslatedExpr::PropOnly(prop) => {
                    props.push(prop);
                    terms = None;
                }
                TranslatedExpr::Value(_, ty) => {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!("`or` expects Bool arguments, got {ty}"),
                    });
                }
            }
        }
        let prop = fold_or_props(&props);
        match terms {
            Some(ts) => Ok(TranslatedExpr::Bool {
                term: fold_or_terms(&ts),
                prop,
            }),
            None => Ok(TranslatedExpr::PropOnly(prop)),
        }
    }

    fn translate_implies(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() < 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`=>` expects at least 2 arguments, got {}", args.len()),
            });
        }
        let mut props = Vec::with_capacity(args.len());
        let mut terms: Option<Vec<VclTerm>> = Some(Vec::with_capacity(args.len()));
        for a in args {
            match self.translate_unified(a, step_id)? {
                TranslatedExpr::Bool { term, prop } => {
                    props.push(prop);
                    if let Some(ts) = &mut terms {
                        ts.push(term);
                    }
                }
                TranslatedExpr::PropOnly(prop) => {
                    props.push(prop);
                    terms = None;
                }
                TranslatedExpr::Value(_, ty) => {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!("`=>` expects Bool arguments, got {ty}"),
                    });
                }
            }
        }
        let prop = fold_implies_props(&props);
        match terms {
            Some(ts) => Ok(TranslatedExpr::Bool {
                term: fold_implies_terms(&ts),
                prop,
            }),
            None => Ok(TranslatedExpr::PropOnly(prop)),
        }
    }

    fn translate_eq(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() < 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`=` expects at least 2 arguments, got {}", args.len()),
            });
        }
        if args.len() == 2 {
            return self.translate_eq_pair(&args[0], &args[1], step_id);
        }
        // SMT-LIB2 `:chainable` equality `(= a b c)` -> `(and (= a b) (= b c))`.
        let mut props = Vec::with_capacity(args.len() - 1);
        let mut terms: Option<Vec<VclTerm>> = Some(Vec::with_capacity(args.len() - 1));
        for pair in args.windows(2) {
            match self.translate_eq_pair(&pair[0], &pair[1], step_id)? {
                TranslatedExpr::Bool { term, prop } => {
                    props.push(prop);
                    if let Some(ts) = &mut terms {
                        ts.push(term);
                    }
                }
                TranslatedExpr::PropOnly(prop) => {
                    props.push(prop);
                    terms = None;
                }
                TranslatedExpr::Value(_, _) => {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: "equality translation produced a non-Boolean value".to_string(),
                    });
                }
            }
        }
        let prop = fold_and_props(&props);
        match terms {
            Some(ts) => Ok(TranslatedExpr::Bool {
                term: fold_and_terms(&ts),
                prop,
            }),
            None => Ok(TranslatedExpr::PropOnly(prop)),
        }
    }

    fn translate_eq_pair(
        &mut self,
        lhs_expr: &SExpr,
        rhs_expr: &SExpr,
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        let lhs = self.translate_unified(lhs_expr, step_id)?;
        let rhs_hint = match &lhs {
            TranslatedExpr::Value(_, ty) => Some(ty.clone()),
            TranslatedExpr::Bool { .. } => Some(VclType::Bool),
            TranslatedExpr::PropOnly(_) => None,
        };
        let rhs = self.translate_with_hint(rhs_expr, rhs_hint.as_ref(), step_id)?;

        // If LHS was an Int numeral and RHS is U64, re-translate LHS with U64 hint.
        let lhs = if matches!(lhs_expr, SExpr::Numeral(_))
            && matches!(rhs, TranslatedExpr::Value(_, VclType::U64))
        {
            self.translate_with_hint(lhs_expr, Some(&VclType::U64), step_id)?
        } else {
            lhs
        };

        match (lhs, rhs) {
            (TranslatedExpr::Value(lt, lty), TranslatedExpr::Value(rt, rty)) => {
                if lty != rty {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!("`=` operand type mismatch: {lty} vs {rty}"),
                    });
                }
                Ok(TranslatedExpr::Bool {
                    term: VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(lt.clone()),
                        rhs: Box::new(rt.clone()),
                        origin: None,
                    },
                    prop: VclProp::Eq(lt, rt),
                })
            }
            (TranslatedExpr::Bool { term: lt, .. }, TranslatedExpr::Bool { term: rt, .. }) => {
                Ok(TranslatedExpr::Bool {
                    term: VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(lt.clone()),
                        rhs: Box::new(rt.clone()),
                        origin: None,
                    },
                    prop: VclProp::Eq(lt, rt),
                })
            }
            (
                TranslatedExpr::PropOnly(lp) | TranslatedExpr::Bool { prop: lp, .. },
                TranslatedExpr::PropOnly(rp) | TranslatedExpr::Bool { prop: rp, .. },
            ) => Ok(TranslatedExpr::PropOnly(VclProp::And(
                Box::new(VclProp::Implies(Box::new(lp.clone()), Box::new(rp.clone()))),
                Box::new(VclProp::Implies(Box::new(rp), Box::new(lp))),
            ))),
            (l, r) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`=` cannot compare incompatible kinds: {l:?} vs {r:?}"),
            }),
        }
    }

    fn translate_distinct(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`distinct` expects 2 arguments, got {}", args.len()),
            });
        }
        let eq = self.translate_eq_pair(&args[0], &args[1], step_id)?;
        match eq {
            TranslatedExpr::Bool { term, prop } => Ok(TranslatedExpr::Bool {
                term: VclTerm::Unary {
                    op: VclUnaryOp::Not,
                    expr: Box::new(term),
                    origin: None,
                },
                prop: VclProp::Not(Box::new(prop)),
            }),
            TranslatedExpr::PropOnly(prop) => {
                Ok(TranslatedExpr::PropOnly(VclProp::Not(Box::new(prop))))
            }
            TranslatedExpr::Value(_, _) => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "equality translation produced a non-Boolean value".to_string(),
            }),
        }
    }

    fn translate_ite(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 3 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`ite` expects 3 arguments, got {}", args.len()),
            });
        }
        let cond = self.translate_unified(&args[0], step_id)?;
        let then_e = self.translate_unified(&args[1], step_id)?;
        let else_hint = match &then_e {
            TranslatedExpr::Value(_, ty) => Some(ty.clone()),
            TranslatedExpr::Bool { .. } => Some(VclType::Bool),
            TranslatedExpr::PropOnly(_) => None,
        };
        let else_e = self.translate_with_hint(&args[2], else_hint.as_ref(), step_id)?;

        match (cond, then_e, else_e) {
            (
                TranslatedExpr::Bool { term: ct, .. },
                TranslatedExpr::Value(tt, tty),
                TranslatedExpr::Value(et, ety),
            ) => {
                if tty != ety {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!("`ite` branch type mismatch: {tty} vs {ety}"),
                    });
                }
                Ok(TranslatedExpr::Value(
                    VclTerm::If {
                        cond: Box::new(ct),
                        then_branch: Box::new(tt),
                        else_branch: Box::new(et),
                        origin: None,
                    },
                    tty,
                ))
            }
            (
                TranslatedExpr::Bool { term: ct, .. },
                TranslatedExpr::Bool { term: tt, .. },
                TranslatedExpr::Bool { term: et, .. },
            ) => {
                let if_term = VclTerm::If {
                    cond: Box::new(ct),
                    then_branch: Box::new(tt),
                    else_branch: Box::new(et),
                    origin: None,
                };
                Ok(TranslatedExpr::Bool {
                    prop: VclProp::BoolTrue(if_term.clone()),
                    term: if_term,
                })
            }
            (
                TranslatedExpr::Bool { prop: cp, .. } | TranslatedExpr::PropOnly(cp),
                TranslatedExpr::Bool { prop: tp, .. } | TranslatedExpr::PropOnly(tp),
                TranslatedExpr::Bool { prop: ep, .. } | TranslatedExpr::PropOnly(ep),
            ) => Ok(TranslatedExpr::PropOnly(VclProp::And(
                Box::new(VclProp::Implies(Box::new(cp.clone()), Box::new(tp))),
                Box::new(VclProp::Implies(
                    Box::new(VclProp::Not(Box::new(cp))),
                    Box::new(ep),
                )),
            ))),
            _ => Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "`ite` requires Bool condition and matching branch types".to_string(),
            }),
        }
    }

    fn translate_nary_int_op(
        &mut self,
        op: VclBinOp,
        name: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{name}` expects at least 1 Int argument"),
            });
        }
        let (mut acc, ty) = self.translate_term(&args[0], step_id)?;
        if ty != VclType::Int {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{name}` expects Int arguments, got {ty}"),
            });
        }
        for a in &args[1..] {
            let (rhs, rty) = self.translate_term(a, step_id)?;
            if rty != VclType::Int {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!("`{name}` expects Int arguments, got {rty}"),
                });
            }
            acc = VclTerm::Binary {
                op,
                lhs: Box::new(acc),
                rhs: Box::new(rhs),
                origin: None,
            };
        }
        Ok(TranslatedExpr::Value(acc, VclType::Int))
    }

    fn translate_minus(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.is_empty() {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "`-` expects at least 1 Int argument".to_string(),
            });
        }
        if args.len() == 1 {
            let (t, ty) = self.translate_term(&args[0], step_id)?;
            if ty != VclType::Int {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!("unary `-` expects Int, got {ty}"),
                });
            }
            return Ok(TranslatedExpr::Value(
                VclTerm::Unary {
                    op: VclUnaryOp::Neg,
                    expr: Box::new(t),
                    origin: None,
                },
                VclType::Int,
            ));
        }
        self.translate_nary_int_op(VclBinOp::Sub, "-", args, step_id)
    }

    fn translate_binary_int_op(
        &mut self,
        op: VclBinOp,
        name: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{name}` expects 2 Int arguments, got {}", args.len()),
            });
        }
        let (lhs, lty) = self.translate_term(&args[0], step_id)?;
        let (rhs, rty) = self.translate_term(&args[1], step_id)?;
        if lty != VclType::Int || rty != VclType::Int {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{name}` expects Int arguments, got {lty} and {rty}"),
            });
        }
        Ok(TranslatedExpr::Value(
            VclTerm::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                origin: None,
            },
            VclType::Int,
        ))
    }

    fn translate_cmp(
        &mut self,
        op: VclBinOp,
        name: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 2 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{name}` expects 2 arguments, got {}", args.len()),
            });
        }
        let (lhs, lty) = self.translate_term(&args[0], step_id)?;
        let rhs_hint = if lty == VclType::U64 {
            Some(VclType::U64)
        } else {
            None
        };
        let (rhs, rty) = self
            .translate_with_hint(&args[1], rhs_hint.as_ref(), step_id)?
            .as_term(step_id)?;
        let (lhs, lty) = if matches!(args[0], SExpr::Numeral(_)) && rty == VclType::U64 {
            self.translate_with_hint(&args[0], Some(&VclType::U64), step_id)?
                .as_term(step_id)?
        } else {
            (lhs, lty)
        };
        if lty != rty || !matches!(lty, VclType::Int | VclType::U64) {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!(
                    "`{name}` expects matching Int or U64 operands, got {lty} and {rty}"
                ),
            });
        }
        let term = VclTerm::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            origin: None,
        };
        Ok(TranslatedExpr::Bool {
            prop: VclProp::BoolTrue(term.clone()),
            term,
        })
    }

    fn translate_u64_lit(
        &mut self,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 1 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: "`u64` expects 1 non-negative integer numeral".to_string(),
            });
        }
        if let SExpr::Numeral(n) = &args[0]
            && !n.is_negative()
            && let Some(u) = n.to_u64()
        {
            return Ok(TranslatedExpr::Value(VclTerm::u64_lit(u), VclType::U64));
        }
        Err(AletheError::TypeMismatch {
            step_id: step_id.map(str::to_string),
            message: "`u64` operand must be a non-negative numeral fitting in u64".to_string(),
        })
    }

    fn translate_container_op(
        &mut self,
        head: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        let mk_err = |msg: String| AletheError::TypeMismatch {
            step_id: step_id.map(str::to_string),
            message: msg,
        };
        let (op, ret_ty) = match head {
            "map_keys" => {
                if args.len() != 1 {
                    return Err(mk_err(format!(
                        "`map_keys` expects 1 arg, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(k, _) = mty else {
                    return Err(mk_err(format!("`map_keys` expects Map, got {mty}")));
                };
                (
                    VclContainerOp::MapKeys { map: Box::new(m) },
                    VclType::List(k),
                )
            }
            "map_values_list" | "map_values" => {
                if args.len() != 1 {
                    return Err(mk_err(format!(
                        "`{head}` expects 1 arg, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(_, v) = mty else {
                    return Err(mk_err(format!("`{head}` expects Map, got {mty}")));
                };
                (
                    VclContainerOp::MapValues { map: Box::new(m) },
                    VclType::List(v),
                )
            }
            "list_sum" => {
                if args.len() != 1 {
                    return Err(mk_err(format!(
                        "`list_sum` expects 1 arg, got {}",
                        args.len()
                    )));
                }
                let (l, lty) = self.translate_term(&args[0], step_id)?;
                if lty != VclType::List(Box::new(VclType::Int)) {
                    return Err(mk_err(format!("`list_sum` expects List<Int>, got {lty}")));
                }
                (
                    VclContainerOp::ListSumInt { list: Box::new(l) },
                    VclType::Int,
                )
            }
            "list_len" => {
                if args.len() != 1 {
                    return Err(mk_err(format!(
                        "`list_len` expects 1 arg, got {}",
                        args.len()
                    )));
                }
                let (l, lty) = self.translate_term(&args[0], step_id)?;
                if !matches!(lty, VclType::List(_)) {
                    return Err(mk_err(format!("`list_len` expects List, got {lty}")));
                }
                (VclContainerOp::ListLen { list: Box::new(l) }, VclType::U64)
            }
            "map_len" => {
                if args.len() != 1 {
                    return Err(mk_err(format!(
                        "`map_len` expects 1 arg, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                if !matches!(mty, VclType::Map(_, _)) {
                    return Err(mk_err(format!("`map_len` expects Map, got {mty}")));
                }
                (VclContainerOp::MapLen { map: Box::new(m) }, VclType::U64)
            }
            "list_concat" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`list_concat` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (a, aty) = self.translate_term(&args[0], step_id)?;
                let (b, bty) = self.translate_term(&args[1], step_id)?;
                if !matches!(aty, VclType::List(_)) || aty != bty {
                    return Err(mk_err(format!(
                        "`list_concat` expects matching List types, got {aty} and {bty}"
                    )));
                }
                (
                    VclContainerOp::ListConcat {
                        lhs: Box::new(a),
                        rhs: Box::new(b),
                    },
                    aty,
                )
            }
            "list_get" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`list_get` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (l, lty) = self.translate_term(&args[0], step_id)?;
                let VclType::List(elem_ty) = lty else {
                    return Err(mk_err(format!("`list_get` expects List, got {lty}")));
                };
                let (idx, ity) = self
                    .translate_with_hint(&args[1], Some(&VclType::U64), step_id)?
                    .as_term(step_id)?;
                if ity != VclType::U64 {
                    return Err(mk_err(format!("`list_get` index expects U64, got {ity}")));
                }
                (
                    VclContainerOp::ListGet {
                        list: Box::new(l),
                        index: Box::new(idx),
                    },
                    VclType::Option(elem_ty),
                )
            }
            "list_contains" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`list_contains` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (l, lty) = self.translate_term(&args[0], step_id)?;
                let VclType::List(elem_ty) = lty else {
                    return Err(mk_err(format!("`list_contains` expects List, got {lty}")));
                };
                let (e, ety) = self
                    .translate_with_hint(&args[1], Some(&elem_ty), step_id)?
                    .as_term(step_id)?;
                if ety != *elem_ty {
                    return Err(mk_err(format!(
                        "`list_contains` element type mismatch: expected {elem_ty}, got {ety}"
                    )));
                }
                (
                    VclContainerOp::ListContains {
                        list: Box::new(l),
                        elem: Box::new(e),
                    },
                    VclType::Bool,
                )
            }
            "list_push" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`list_push` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (l, lty) = self.translate_term(&args[0], step_id)?;
                let VclType::List(elem_ty) = lty.clone() else {
                    return Err(mk_err(format!("`list_push` expects List, got {lty}")));
                };
                let (e, ety) = self
                    .translate_with_hint(&args[1], Some(&elem_ty), step_id)?
                    .as_term(step_id)?;
                if ety != *elem_ty {
                    return Err(mk_err(format!(
                        "`list_push` element type mismatch: expected {elem_ty}, got {ety}"
                    )));
                }
                (
                    VclContainerOp::ListPush {
                        list: Box::new(l),
                        elem: Box::new(e),
                    },
                    lty,
                )
            }
            "map_contains" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`map_contains` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(kty, _) = mty else {
                    return Err(mk_err(format!("`map_contains` expects Map, got {mty}")));
                };
                let (k, actual_kty) = self
                    .translate_with_hint(&args[1], Some(&kty), step_id)?
                    .as_term(step_id)?;
                if actual_kty != *kty {
                    return Err(mk_err(format!(
                        "`map_contains` key type mismatch: expected {kty}, got {actual_kty}"
                    )));
                }
                (
                    VclContainerOp::MapContains {
                        map: Box::new(m),
                        key: Box::new(k),
                    },
                    VclType::Bool,
                )
            }
            "map_get" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`map_get` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(kty, vty) = mty else {
                    return Err(mk_err(format!("`map_get` expects Map, got {mty}")));
                };
                let (k, actual_kty) = self
                    .translate_with_hint(&args[1], Some(&kty), step_id)?
                    .as_term(step_id)?;
                if actual_kty != *kty {
                    return Err(mk_err(format!(
                        "`map_get` key type mismatch: expected {kty}, got {actual_kty}"
                    )));
                }
                (
                    VclContainerOp::MapGet {
                        map: Box::new(m),
                        key: Box::new(k),
                    },
                    VclType::Option(vty),
                )
            }
            "map_remove" => {
                if args.len() != 2 {
                    return Err(mk_err(format!(
                        "`map_remove` expects 2 args, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(kty, _) = mty.clone() else {
                    return Err(mk_err(format!("`map_remove` expects Map, got {mty}")));
                };
                let (k, actual_kty) = self
                    .translate_with_hint(&args[1], Some(&kty), step_id)?
                    .as_term(step_id)?;
                if actual_kty != *kty {
                    return Err(mk_err(format!(
                        "`map_remove` key type mismatch: expected {kty}, got {actual_kty}"
                    )));
                }
                (
                    VclContainerOp::MapRemove {
                        map: Box::new(m),
                        key: Box::new(k),
                    },
                    mty,
                )
            }
            "map_set" => {
                if args.len() != 3 {
                    return Err(mk_err(format!(
                        "`map_set` expects 3 args, got {}",
                        args.len()
                    )));
                }
                let (m, mty) = self.translate_term(&args[0], step_id)?;
                let VclType::Map(kty, vty) = mty.clone() else {
                    return Err(mk_err(format!("`map_set` expects Map, got {mty}")));
                };
                let (k, actual_kty) = self
                    .translate_with_hint(&args[1], Some(&kty), step_id)?
                    .as_term(step_id)?;
                let (v, actual_vty) = self
                    .translate_with_hint(&args[2], Some(&vty), step_id)?
                    .as_term(step_id)?;
                if actual_kty != *kty {
                    return Err(mk_err(format!(
                        "`map_set` key type mismatch: expected {kty}, got {actual_kty}"
                    )));
                }
                if actual_vty != *vty {
                    return Err(mk_err(format!(
                        "`map_set` value type mismatch: expected {vty}, got {actual_vty}"
                    )));
                }
                (
                    VclContainerOp::MapSet {
                        map: Box::new(m),
                        key: Box::new(k),
                        val: Box::new(v),
                    },
                    mty,
                )
            }
            other => {
                return Err(mk_err(format!("unsupported container operator '{other}'")));
            }
        };

        let term = VclTerm::Container { op, origin: None };
        Ok(wrap_term_expr(term, ret_ty))
    }

    fn translate_checked_value(
        &mut self,
        head: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if args.len() != 1 {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{head}` expects 1 argument, got {}", args.len()),
            });
        }
        let (inner_term, inner_ty) = self.translate_term(&args[0], step_id)?;
        let VclType::Checked { inner, .. } = &inner_ty else {
            return Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!("`{head}` expects Checked<T, P>, got {inner_ty}"),
            });
        };
        if let Some(expected_sort) = head.strip_prefix("checked_value$") {
            let actual_sort = smt_sort_name(&inner_ty, self.admitted);
            if expected_sort != actual_sort {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "`{head}` expects sort '{expected_sort}', got '{actual_sort}'"
                    ),
                });
            }
        }
        let term = VclTerm::CheckedValue {
            expr: Box::new(inner_term),
            origin: None,
        };
        Ok(wrap_term_expr(term, (**inner).clone()))
    }

    fn translate_call_or_macro(
        &mut self,
        head: &str,
        args: &[SExpr],
        step_id: Option<&str>,
    ) -> Result<TranslatedExpr, AletheError> {
        if let Some(macro_def) = self.define_funs.get(head).cloned() {
            if args.len() != macro_def.params.len() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "define-fun '{head}' expects {} arg(s), got {}",
                        macro_def.params.len(),
                        args.len()
                    ),
                });
            }
            let mut eval_args = Vec::with_capacity(args.len());
            for (arg_expr, (pname, pty)) in args.iter().zip(&macro_def.params) {
                let val = self.translate_with_hint(arg_expr, Some(pty), step_id)?;
                let (_, actual_ty) = val.as_term(step_id)?;
                if &actual_ty != pty {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!(
                            "define-fun '{head}' param '{pname}' expects {pty}, got {actual_ty}"
                        ),
                    });
                }
                eval_args.push((pname.clone(), val));
            }
            self.push_scope();
            for (pname, val) in eval_args {
                self.current_scope_mut(step_id)?
                    .insert(pname, VarBinding::Alias(Box::new(val)));
            }
            let expanded = self.translate_unified(&macro_def.body, step_id);
            self.pop_scope();
            let expanded = expanded?;
            self.check_macro_ret_ty(head, &macro_def.ret_ty, &expanded, step_id)?;
            return Ok(expanded);
        }

        if let Some(&def_id) = self.defs_by_name.get(head) {
            let def = self.admitted_def(def_id, step_id)?.def.clone();
            if args.len() != def.params.len() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "function '{head}' expects {} argument(s), got {}",
                        def.params.len(),
                        args.len()
                    ),
                });
            }
            let mut vcl_args = Vec::with_capacity(args.len());
            for (arg_expr, (_, pname, expected_ty)) in args.iter().zip(&def.params) {
                let (arg_term, actual_ty) = self
                    .translate_with_hint(arg_expr, Some(expected_ty), step_id)?
                    .as_term(step_id)?;
                if &actual_ty != expected_ty {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!(
                            "function '{head}' argument '{pname}' expects {expected_ty}, got {actual_ty}"
                        ),
                    });
                }
                vcl_args.push(arg_term);
            }
            let term = VclTerm::Call {
                callee: def_id,
                args: vcl_args,
                origin: None,
            };
            return Ok(wrap_term_expr(term, def.ret_ty.clone()));
        }

        if let Some(&sid) = self.structs_by_name.get(head) {
            let fields_decl = self.admitted_struct(sid, step_id)?.fields.clone();
            if args.len() != fields_decl.len() {
                return Err(AletheError::TypeMismatch {
                    step_id: step_id.map(str::to_string),
                    message: format!(
                        "struct '{head}' expects {} field(s), got {}",
                        fields_decl.len(),
                        args.len()
                    ),
                });
            }
            let mut fields = Vec::with_capacity(args.len());
            for (arg_expr, (fname, fty)) in args.iter().zip(&fields_decl) {
                let (ft, actual_ty) = self
                    .translate_with_hint(arg_expr, Some(fty), step_id)?
                    .as_term(step_id)?;
                if &actual_ty != fty {
                    return Err(AletheError::TypeMismatch {
                        step_id: step_id.map(str::to_string),
                        message: format!(
                            "struct '{head}' field '{fname}' expects {fty}, got {actual_ty}"
                        ),
                    });
                }
                fields.push(ft);
            }
            return Ok(TranslatedExpr::Value(
                VclTerm::StructLit {
                    id: sid,
                    fields,
                    origin: None,
                },
                VclType::Struct(sid),
            ));
        }

        if let Some(&(eid, vidx)) = self.enum_variants_by_name.get(head) {
            let ed = self.admitted_enum(eid, step_id)?;
            let payload_ty = ed.variants[vidx].1.clone();
            match payload_ty {
                None => {
                    if !args.is_empty() {
                        return Err(AletheError::TypeMismatch {
                            step_id: step_id.map(str::to_string),
                            message: format!("enum variant '{head}' takes no payload"),
                        });
                    }
                    return Ok(TranslatedExpr::Value(
                        VclTerm::EnumLit {
                            id: eid,
                            variant_idx: vidx,
                            payload: None,
                            origin: None,
                        },
                        VclType::Enum(eid),
                    ));
                }
                Some(pty) => {
                    if args.len() != 1 {
                        return Err(AletheError::TypeMismatch {
                            step_id: step_id.map(str::to_string),
                            message: format!(
                                "enum variant '{head}' expects 1 payload argument, got {}",
                                args.len()
                            ),
                        });
                    }
                    let (pt, actual_ty) = self
                        .translate_with_hint(&args[0], Some(&pty), step_id)?
                        .as_term(step_id)?;
                    if actual_ty != pty {
                        return Err(AletheError::TypeMismatch {
                            step_id: step_id.map(str::to_string),
                            message: format!(
                                "enum variant '{head}' payload expects {pty}, got {actual_ty}"
                            ),
                        });
                    }
                    return Ok(TranslatedExpr::Value(
                        VclTerm::EnumLit {
                            id: eid,
                            variant_idx: vidx,
                            payload: Some(Box::new(pt)),
                            origin: None,
                        },
                        VclType::Enum(eid),
                    ));
                }
            }
        }

        Err(AletheError::UnknownSymbol {
            step_id: step_id.map(str::to_string),
            symbol: head.to_string(),
        })
    }

    fn check_macro_ret_ty(
        &self,
        name: &str,
        expected: &VclType,
        val: &TranslatedExpr,
        step_id: Option<&str>,
    ) -> Result<(), AletheError> {
        let actual_ok = match val {
            TranslatedExpr::Value(_, ty) => ty == expected,
            TranslatedExpr::Bool { .. } | TranslatedExpr::PropOnly(_) => *expected == VclType::Bool,
        };
        if actual_ok {
            Ok(())
        } else {
            Err(AletheError::TypeMismatch {
                step_id: step_id.map(str::to_string),
                message: format!(
                    "define-fun '{name}' body does not match declared return sort {expected}"
                ),
            })
        }
    }

    /// Check if `lhs == rhs` (or `rhs == lhs`) is a precondition-free unfolding of an admitted `VclDef`.
    /// Returns `(callee, args, reversed)` if matched.
    pub fn match_admitted_def_unfold(
        &self,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> Option<(DefId, Vec<VclTerm>, bool)> {
        if let Some((callee, args)) = self.check_def_unfold_dir(lhs, rhs) {
            return Some((callee, args, false));
        }
        if let Some((callee, args)) = self.check_def_unfold_dir(rhs, lhs) {
            return Some((callee, args, true));
        }
        None
    }

    fn check_def_unfold_dir(
        &self,
        call: &VclTerm,
        body: &VclTerm,
    ) -> Option<(DefId, Vec<VclTerm>)> {
        let VclTerm::Call { callee, args, .. } = call else {
            return None;
        };
        let adef = self.admitted.get(*callee)?;
        if adef.def.requires.is_some() || args.len() != adef.def.params.len() {
            return None;
        }
        let mut subst = BTreeMap::new();
        for ((vid, _, _), arg) in adef.def.params.iter().zip(args) {
            subst.insert(*vid, arg.clone());
        }
        let unfolded = subst_term_many(&adef.def.body, &subst);
        if terms_alpha_eq(body, &unfolded) {
            Some((*callee, args.clone()))
        } else {
            None
        }
    }
}

fn wrap_term_expr(term: VclTerm, ty: VclType) -> TranslatedExpr {
    if ty == VclType::Bool {
        TranslatedExpr::Bool {
            prop: VclProp::BoolTrue(term.clone()),
            term,
        }
    } else {
        TranslatedExpr::Value(term, ty)
    }
}

fn register_sort_recursive(
    ty: &VclType,
    admitted: &AdmittedEnv,
    out: &mut BTreeMap<String, VclType>,
) {
    let name = smt_sort_name(ty, admitted);
    out.insert(name, ty.clone());
    match ty {
        VclType::Option(inner) | VclType::List(inner) => {
            register_sort_recursive(inner, admitted, out);
        }
        VclType::Map(k, v) => {
            register_sort_recursive(k, admitted, out);
            register_sort_recursive(v, admitted, out);
        }
        VclType::Tuple(ts) => {
            for t in ts {
                register_sort_recursive(t, admitted, out);
            }
        }
        VclType::Step { ret_ty, state_ty } => {
            register_sort_recursive(ret_ty, admitted, out);
            register_sort_recursive(state_ty, admitted, out);
        }
        VclType::Checked { inner, pred } => {
            let pred_tag = admitted
                .get(*pred)
                .map(|d| d.def.name.clone())
                .unwrap_or_else(|| pred.0.to_string());
            out.insert(
                format!("Checked_{}_{}", smt_sort_name(inner, admitted), pred_tag),
                ty.clone(),
            );
            register_sort_recursive(inner, admitted, out);
        }
        _ => {}
    }
}

fn collect_nominal_ids(
    ty: &VclType,
    structs: &mut BTreeSet<StructId>,
    enums: &mut BTreeSet<EnumId>,
) {
    match ty {
        VclType::Struct(id) => {
            structs.insert(*id);
        }
        VclType::Enum(id) => {
            enums.insert(*id);
        }
        VclType::Option(t) | VclType::List(t) | VclType::Checked { inner: t, .. } => {
            collect_nominal_ids(t, structs, enums);
        }
        VclType::Map(k, v) => {
            collect_nominal_ids(k, structs, enums);
            collect_nominal_ids(v, structs, enums);
        }
        VclType::Tuple(ts) => {
            for t in ts {
                collect_nominal_ids(t, structs, enums);
            }
        }
        VclType::Step { ret_ty, state_ty } => {
            collect_nominal_ids(ret_ty, structs, enums);
            collect_nominal_ids(state_ty, structs, enums);
        }
        _ => {}
    }
}

fn collect_vars_in_prop(prop: &VclProp, max_var: &mut u32) {
    match prop {
        VclProp::Eq(a, b) => {
            collect_vars_in_term(a, max_var);
            collect_vars_in_term(b, max_var);
        }
        VclProp::BoolTrue(t) => collect_vars_in_term(t, max_var),
        VclProp::Not(p) => collect_vars_in_prop(p, max_var),
        VclProp::And(a, b) | VclProp::Implies(a, b) => {
            collect_vars_in_prop(a, max_var);
            collect_vars_in_prop(b, max_var);
        }
        VclProp::Forall { var, body, .. } => {
            *max_var = (*max_var).max(var.0);
            collect_vars_in_prop(body, max_var);
        }
    }
}

fn collect_vars_in_pattern(pat: &VclPattern, max_var: &mut u32) {
    match pat {
        VclPattern::Bind(v) => *max_var = (*max_var).max(v.0),
        VclPattern::Tuple(ps) => {
            for p in ps {
                collect_vars_in_pattern(p, max_var);
            }
        }
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            collect_vars_in_pattern(p, max_var);
        }
        VclPattern::EnumVariant {
            payload: Some(p), ..
        } => collect_vars_in_pattern(p, max_var),
        _ => {}
    }
}

fn collect_vars_in_term(term: &VclTerm, max_var: &mut u32) {
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        match t {
            VclTerm::Lit { .. } | VclTerm::NoneLit { .. } => {}
            VclTerm::Var { id, .. } => *max_var = (*max_var).max(id.0),
            VclTerm::Let { var, val, body, .. } => {
                *max_var = (*max_var).max(var.0);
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
            | VclTerm::CheckedFromProved { expr, .. }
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
            VclTerm::EnumLit {
                payload: Some(p), ..
            } => stack.push(p),
            VclTerm::EnumLit { payload: None, .. } => {}
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                stack.push(scrutinee);
                for VclMatchArm {
                    pattern,
                    guard,
                    body,
                } in arms
                {
                    collect_vars_in_pattern(pattern, max_var);
                    if let Some(g) = guard {
                        stack.push(g);
                    }
                    stack.push(body);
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
                | VclContainerOp::BytesFromList { list: a } => stack.push(a),
                VclContainerOp::ListConcat { lhs: a, rhs: b }
                | VclContainerOp::ListGet { list: a, index: b }
                | VclContainerOp::ListContains { list: a, elem: b }
                | VclContainerOp::ListPush { list: a, elem: b }
                | VclContainerOp::MapContains { map: a, key: b }
                | VclContainerOp::MapGet { map: a, key: b }
                | VclContainerOp::MapRemove { map: a, key: b }
                | VclContainerOp::BytesGet { bytes: a, index: b } => {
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
            | VclTerm::ListFilter { list, env_args, .. }
            | VclTerm::MapMapValues {
                map: list,
                env_args,
                ..
            } => {
                stack.push(list);
                for a in env_args {
                    stack.push(a);
                }
            }
        }
    }
}

/// Infer the `VclType` of a `VclTerm` under `scope` and `admitted` (used by `smt_driver` and reconstructor).
pub fn infer_term_type(
    term: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    admitted: &AdmittedEnv,
) -> Option<VclType> {
    match term {
        VclTerm::Lit { value, .. } => Some(value.ty()),
        VclTerm::Var { id, .. } => scope.get(id).cloned(),
        VclTerm::Let { var, ty, body, .. } => {
            let mut inner = scope.clone();
            inner.insert(*var, ty.clone());
            infer_term_type(body, &inner, admitted)
        }
        VclTerm::Unary { op, .. } => match op {
            VclUnaryOp::Neg => Some(VclType::Int),
            VclUnaryOp::Not => Some(VclType::Bool),
        },
        VclTerm::Binary { op, lhs, .. } => match op {
            VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul | VclBinOp::Div | VclBinOp::Mod => {
                infer_term_type(lhs, scope, admitted)
            }
            VclBinOp::Eq
            | VclBinOp::Ne
            | VclBinOp::Lt
            | VclBinOp::Le
            | VclBinOp::Gt
            | VclBinOp::Ge => Some(VclType::Bool),
        },
        VclTerm::If { then_branch, .. } => infer_term_type(then_branch, scope, admitted),
        VclTerm::Call { callee, .. } => admitted.get(*callee).map(|d| d.def.ret_ty.clone()),
        VclTerm::TupleLit { items, .. } => {
            let mut tys = Vec::with_capacity(items.len());
            for i in items {
                tys.push(infer_term_type(i, scope, admitted)?);
            }
            if tys.is_empty() {
                Some(VclType::Unit)
            } else {
                Some(VclType::Tuple(tys))
            }
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            let VclType::Tuple(ts) = infer_term_type(tuple, scope, admitted)? else {
                return None;
            };
            ts.get(*index).cloned()
        }
        VclTerm::SomeLit { elem_ty, .. } | VclTerm::NoneLit { elem_ty, .. } => {
            Some(VclType::Option(Box::new(elem_ty.clone())))
        }
        VclTerm::ListLit { elem_ty, .. } => Some(VclType::List(Box::new(elem_ty.clone()))),
        VclTerm::ListCons { tail, .. } => infer_term_type(tail, scope, admitted),
        VclTerm::MapLit { key_ty, val_ty, .. } => Some(VclType::Map(
            Box::new(key_ty.clone()),
            Box::new(val_ty.clone()),
        )),
        VclTerm::StructLit { id, .. } => Some(VclType::Struct(*id)),
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            let VclType::Struct(sid) = infer_term_type(base, scope, admitted)? else {
                return None;
            };
            admitted
                .get_struct(sid)?
                .fields
                .get(*field_idx)
                .map(|(_, ty)| ty.clone())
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
        VclTerm::Match { arms, .. } => arms.first().and_then(|a| {
            let mut inner = scope.clone();
            // Best-effort inference; match arms are checked by kernel.
            infer_term_type(&a.body, &inner, admitted).or_else(|| {
                inner.clear();
                None
            })
        }),
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, .. } | VclContainerOp::ListPush { list: lhs, .. } => {
                infer_term_type(lhs, scope, admitted)
            }
            VclContainerOp::ListLen { .. } | VclContainerOp::MapLen { .. } => Some(VclType::U64),
            VclContainerOp::ListSumInt { .. } => Some(VclType::Int),
            VclContainerOp::ListContains { .. } | VclContainerOp::MapContains { .. } => {
                Some(VclType::Bool)
            }
            VclContainerOp::ListGet { list, .. } => {
                let VclType::List(e) = infer_term_type(list, scope, admitted)? else {
                    return None;
                };
                Some(VclType::Option(e))
            }
            VclContainerOp::MapGet { map, .. } => {
                let VclType::Map(_, v) = infer_term_type(map, scope, admitted)? else {
                    return None;
                };
                Some(VclType::Option(v))
            }
            VclContainerOp::MapSet { map, .. } | VclContainerOp::MapRemove { map, .. } => {
                infer_term_type(map, scope, admitted)
            }
            VclContainerOp::MapKeys { map } => {
                let VclType::Map(k, _) = infer_term_type(map, scope, admitted)? else {
                    return None;
                };
                Some(VclType::List(k))
            }
            VclContainerOp::MapValues { map } => {
                let VclType::Map(_, v) = infer_term_type(map, scope, admitted)? else {
                    return None;
                };
                Some(VclType::List(v))
            }
            VclContainerOp::BytesLen { .. } => Some(VclType::Int),
            VclContainerOp::BytesIsEmpty { .. } => Some(VclType::Bool),
            VclContainerOp::BytesGet { .. } => Some(VclType::Option(Box::new(VclType::U8))),
            VclContainerOp::BytesSlice { .. } => Some(VclType::Option(Box::new(VclType::Bytes))),
            VclContainerOp::BytesToList { .. } => Some(VclType::List(Box::new(VclType::U8))),
            VclContainerOp::BytesFromList { .. } => Some(VclType::Bytes),
        },
        VclTerm::FoldUntil { step_def, .. } | VclTerm::ListFold { step_def, .. } => {
            admitted.get(*step_def).map(|d| d.def.ret_ty.clone())
        }
        VclTerm::ListMap { map_def, .. } => admitted
            .get(*map_def)
            .map(|d| VclType::List(Box::new(d.def.ret_ty.clone()))),
        VclTerm::ListFilter { list, .. } => infer_term_type(list, scope, admitted),
        VclTerm::MapMapValues { map, map_def, .. } => {
            let VclType::Map(k, _) = infer_term_type(map, scope, admitted)? else {
                return None;
            };
            let v2 = admitted.get(*map_def)?.def.ret_ty.clone();
            Some(VclType::Map(k, Box::new(v2)))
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
            let VclType::Checked { inner, .. } = infer_term_type(expr, scope, admitted)? else {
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

/// Parse an exact rational `(num, den)` (`den > 0`, reduced by `gcd`) from an Alethe Farkas `:args` item.
pub fn parse_rational_arg(expr: &SExpr, step_id: &str) -> Result<(BigInt, BigInt), AletheError> {
    let err = |msg: String| AletheError::InvalidFarkasCertificate {
        step_id: step_id.to_string(),
        message: msg,
    };

    let (num, den) = match expr {
        SExpr::Numeral(n) => (n.clone(), BigInt::from(1)),
        SExpr::Rational(p, q) => (p.clone(), q.clone()),
        SExpr::List(items) if items.len() == 2 && items[0].as_symbol() == Some("-") => {
            let (p, q) = parse_rational_arg(&items[1], step_id)?;
            (-p, q)
        }
        SExpr::List(items) if items.len() == 3 && items[0].as_symbol() == Some("/") => {
            let (p1, q1) = parse_rational_arg(&items[1], step_id)?;
            let (p2, q2) = parse_rational_arg(&items[2], step_id)?;
            if p2 == BigInt::from(0) {
                return Err(err("division by zero in Farkas coefficient".to_string()));
            }
            (p1 * q2, q1 * p2)
        }
        _ => {
            return Err(err(format!(
                "Farkas coefficient must be an integer or rational, got {expr:?}"
            )));
        }
    };

    if den == BigInt::from(0) {
        return Err(err("zero denominator in Farkas coefficient".to_string()));
    }
    let (mut p, mut q) = if den.is_negative() {
        (-num, -den)
    } else {
        (num, den)
    };
    let g = bigint_gcd(&p.abs(), &q);
    if g > BigInt::from(1) {
        p /= &g;
        q /= &g;
    }
    Ok((p, q))
}

pub fn bigint_gcd(a: &BigInt, b: &BigInt) -> BigInt {
    let mut x = a.abs();
    let mut y = b.abs();
    let zero = BigInt::from(0);
    while y != zero {
        let r = &x % &y;
        x = y;
        y = r;
    }
    x
}

pub fn bigint_lcm(a: &BigInt, b: &BigInt) -> BigInt {
    let zero = BigInt::from(0);
    if *a == zero || *b == zero {
        return zero;
    }
    let g = bigint_gcd(a, b);
    (a / g).abs() * b.abs()
}

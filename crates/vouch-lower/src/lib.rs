use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use vouch_front::ast::{
    BinOp, Determinism, EnumId as FrontEnumId, FnFlavor, ParamMode, QuantifierKind,
    StructId as FrontStructId, UnaryOp, ValType,
};
use vouch_front::sema::{
    CallTarget, FnId, FnRole, LocalId, TypedContainerOp, TypedExprKind, TypedMatchArm, TypedParam,
    TypedPattern, TypedStmt,
};
use vouch_front::span::{SourceMap, Span};
use vouch_kernel::{
    DefId, EnumId, ObligationId, ProofObligation, PropertyKind, SourceOrigin, StructId, VarId,
    VclBinOp, VclContainerOp, VclDef, VclEnumDecl, VclEnv, VclGoal, VclMatchArm, VclPattern,
    VclProp, VclStructDecl, VclTerm, VclType, VclUnaryOp, VclValue,
};
use vouch_sir::{
    DecisionCase, NormalizedLawKind, SirContract, SirExpr, SirFunction, SirLaw, SirModule,
    SirParam, SirViaClause, SlotPattern,
};

/// Fault injection hooks used exclusively by T08 / T15 regression tests to verify that
/// SIR↔VCL dual-evaluation catches lowering bugs and blocks certificate issuance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LowerFault {
    #[default]
    None,
    /// Corrupt `for`-loop early `return` lowering so `Return(r)` turns into `Continue(state)`.
    DropLoopEarlyReturn,
    /// Corrupt `Map::map_values` key parameter binding so `id` freezes to constant `1u64`.
    FreezeMapValuesKeyToOne,
    /// Corrupt `via` lowering (`T15`): omit automatic `s_new == s_old` checks in `f$adapter_ok`.
    DropViaFramePreserve,
    /// Corrupt `inout` lowering (`T15`): bind entry `s_old` instead of mutated `s_new` in `f`'s return tuple.
    DropInOutFinalBinding,
}

#[derive(Debug, Clone)]
pub enum LowerError {
    PlainFunctionNotAdmissible { fn_name: String, span: Span },
    AbstractContractInTerm { callee: String, span: Span },
    UnsupportedImperativeControlFlow { reason: String, span: Span },
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LowerError::PlainFunctionNotAdmissible { fn_name, .. } => write!(
                f,
                "function '{fn_name}' is plain `fn`; mark `total fn` (or `pure fn`) for VCL kernel admission"
            ),
            LowerError::AbstractContractInTerm { callee, .. } => {
                write!(
                    f,
                    "abstract contract '{callee}' cannot be lowered to a VCL function call"
                )
            }
            LowerError::UnsupportedImperativeControlFlow { reason, .. } => {
                write!(f, "unsupported control flow in VCL lowerer: {reason}")
            }
        }
    }
}

impl LowerError {
    pub fn span(&self) -> Span {
        match self {
            LowerError::PlainFunctionNotAdmissible { span, .. }
            | LowerError::AbstractContractInTerm { span, .. }
            | LowerError::UnsupportedImperativeControlFlow { span, .. } => *span,
        }
    }
}

pub struct LoweredEnv {
    pub env: VclEnv,
    pub target_def: DefId,
    pub via_adapter_ok_def: Option<DefId>,
    pub via_obs_def: Option<DefId>,
    pub via_dec_eval_def: Option<DefId>,
}

/// Backwards-compatible alias for S0 callers.
pub type LoweredTarget = LoweredEnv;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnsupportedObligation {
    pub contract_name: String,
    pub contract_version: Option<String>,
    pub law_name: String,
    pub target_name: String,
    pub reason: String,
}

pub struct LoweredTargetWithObligations {
    pub lowered: LoweredEnv,
    pub obligations: Vec<ProofObligation>,
    pub unsupported_obligations: Vec<UnsupportedObligation>,
}

pub fn fn_has_inout(f: &SirFunction) -> bool {
    f.params.iter().any(|p| p.mode == ParamMode::InOut)
}

pub fn fn_inout_params(f: &SirFunction) -> Vec<&SirParam> {
    f.params
        .iter()
        .filter(|p| p.mode == ParamMode::InOut)
        .collect()
}

pub fn lowered_fn_ret_type(f: &SirFunction) -> VclType {
    let base = lower_val_type(&f.ret_ty);
    let inouts = fn_inout_params(f);
    if inouts.is_empty() {
        base
    } else {
        let mut items = Vec::with_capacity(1 + inouts.len());
        items.push(base);
        for p in inouts {
            items.push(lower_val_type(&p.ty));
        }
        VclType::Tuple(items)
    }
}

pub fn lower_val_type(ty: &ValType) -> VclType {
    match ty {
        ValType::Bool => VclType::Bool,
        ValType::Int => VclType::Int,
        ValType::U64 => VclType::U64,
        ValType::Tuple(ts) => {
            if ts.is_empty() {
                VclType::Unit
            } else {
                VclType::Tuple(ts.iter().map(lower_val_type).collect())
            }
        }
        ValType::Option(t) => VclType::Option(Box::new(lower_val_type(t))),
        ValType::List(t) => VclType::List(Box::new(lower_val_type(t))),
        ValType::Map(k, v) => {
            VclType::Map(Box::new(lower_val_type(k)), Box::new(lower_val_type(v)))
        }
        ValType::Struct(FrontStructId(id), _) => VclType::Struct(StructId(*id)),
        ValType::Enum(FrontEnumId(id), _) => VclType::Enum(EnumId(*id)),
    }
}

pub fn lower_function_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
) -> Result<LoweredEnv, LowerError> {
    lower_function_env_with_fault(module, sm, target_fn_id, LowerFault::None)
}

pub fn lower_function_env_with_fault(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
    fault: LowerFault,
) -> Result<LoweredEnv, LowerError> {
    let mut reachable = BTreeSet::new();
    let mut queue = vec![target_fn_id];
    while let Some(fid) = queue.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            for r in &func.requires {
                collect_fn_callees(&r.expr, &mut queue);
            }
            collect_fn_callees(&func.body, &mut queue);
            if fid == target_fn_id
                && let Some(via) = &func.via
            {
                for arm in &via.arms {
                    if let Some(g) = &arm.guard {
                        collect_fn_callees(g, &mut queue);
                    }
                    collect_fn_callees(&arm.body, &mut queue);
                }
            }
        }
    }

    let max_fn_id = module.functions.iter().map(|f| f.id.0).max().unwrap_or(0);
    let max_param_local = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .max()
        .unwrap_or(0);

    let structs: Vec<VclStructDecl> = module
        .structs
        .iter()
        .map(|s| VclStructDecl {
            id: StructId(s.id.0),
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|(n, t)| (n.clone(), lower_val_type(t)))
                .collect(),
        })
        .collect();

    let enums: Vec<VclEnumDecl> = module
        .enums
        .iter()
        .map(|e| VclEnumDecl {
            id: EnumId(e.id.0),
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|(n, t)| (n.clone(), t.as_ref().map(lower_val_type)))
                .collect(),
        })
        .collect();

    let mut used_defs: BTreeSet<DefId> = module.functions.iter().map(|f| DefId(f.id.0)).collect();
    let mut used_vars: BTreeSet<VarId> = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| VarId(p.id.0)))
        .collect();
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault,
        contract_call_subst: None,
        used_defs: std::mem::take(&mut used_defs),
        next_def_id: max_fn_id.checked_add(1000).unwrap_or(1000),
        used_vars: std::mem::take(&mut used_vars),
        next_var_id: max_param_local
            .max(100_000)
            .checked_add(1)
            .unwrap_or(100_001),
        next_synth_local_id: 0x8000_0000,
        lifted_defs: Vec::new(),
    };

    let mut user_defs = Vec::with_capacity(reachable.len());
    for fid in reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    let target_fn = module
        .function(target_fn_id)
        .expect("target FnId must exist in SirModule");

    let mut via_defs = Vec::new();
    let (via_adapter_ok_def, via_obs_def, via_dec_eval_def) = if let Some(via) = &target_fn.via {
        let lowered_via = ctx.lower_via_defs(target_fn, via)?;
        let adapter_id = lowered_via.adapter_ok.id;
        let obs_id = lowered_via.obs.id;
        let dec_eval_id = lowered_via.dec_eval.id;
        via_defs.push(lowered_via.adapter_ok);
        via_defs.push(lowered_via.obs);
        via_defs.push(lowered_via.dec_eval);
        (Some(adapter_id), Some(obs_id), Some(dec_eval_id))
    } else {
        (None, None, None)
    };

    let mut all_defs = ctx.lifted_defs;
    all_defs.extend(user_defs);
    all_defs.extend(via_defs);

    Ok(LoweredEnv {
        env: VclEnv {
            structs,
            enums,
            defs: all_defs,
        },
        target_def: DefId(target_fn_id.0),
        via_adapter_ok_def,
        via_obs_def,
        via_dec_eval_def,
    })
}

/// Independently lower `target_fn_id`, its reachable dependencies, any additional helper
/// functions referenced only by contract/law preconditions or bodies, and every eligible
/// deterministic single-point `SirLaw` into closed `ProofObligation` goals.
pub fn lower_function_env_with_obligations(
    module: &SirModule,
    sm: &SourceMap,
    target_fn_id: FnId,
) -> Result<LoweredTargetWithObligations, LowerError> {
    let mut target_reachable = BTreeSet::new();
    let mut queue = vec![target_fn_id];
    while let Some(fid) = queue.pop() {
        if !target_reachable.insert(fid) {
            continue;
        }
        if let Some(func) = module.function(fid) {
            for r in &func.requires {
                collect_fn_callees(&r.expr, &mut queue);
            }
            collect_fn_callees(&func.body, &mut queue);
            if fid == target_fn_id
                && let Some(via) = &func.via
            {
                for arm in &via.arms {
                    if let Some(g) = &arm.guard {
                        collect_fn_callees(g, &mut queue);
                    }
                    collect_fn_callees(&arm.body, &mut queue);
                }
            }
        }
    }

    let max_fn_id = module.functions.iter().map(|f| f.id.0).max().unwrap_or(0);
    let max_param_local = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| p.id.0))
        .max()
        .unwrap_or(0);

    let structs: Vec<VclStructDecl> = module
        .structs
        .iter()
        .map(|s| VclStructDecl {
            id: StructId(s.id.0),
            name: s.name.clone(),
            fields: s
                .fields
                .iter()
                .map(|(n, t)| (n.clone(), lower_val_type(t)))
                .collect(),
        })
        .collect();

    let enums: Vec<VclEnumDecl> = module
        .enums
        .iter()
        .map(|e| VclEnumDecl {
            id: EnumId(e.id.0),
            name: e.name.clone(),
            variants: e
                .variants
                .iter()
                .map(|(n, t)| (n.clone(), t.as_ref().map(lower_val_type)))
                .collect(),
        })
        .collect();

    let used_defs: BTreeSet<DefId> = module.functions.iter().map(|f| DefId(f.id.0)).collect();
    let used_vars: BTreeSet<VarId> = module
        .functions
        .iter()
        .flat_map(|f| f.params.iter().map(|p| VarId(p.id.0)))
        .collect();
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault: LowerFault::None,
        contract_call_subst: None,
        used_defs,
        next_def_id: max_fn_id.checked_add(1000).unwrap_or(1000),
        used_vars,
        next_var_id: max_param_local
            .max(100_000)
            .checked_add(1)
            .unwrap_or(100_001),
        next_synth_local_id: 0x8000_0000,
        lifted_defs: Vec::new(),
    };

    // Lower `target_fn` and its reachable callees FIRST to preserve exact lifted-def indices.
    let mut user_defs = Vec::with_capacity(target_reachable.len());
    for &fid in &target_reachable {
        let func = module
            .function(fid)
            .expect("reachable FnId must exist in SirModule");
        user_defs.push(ctx.lower_single_fn(func)?);
    }

    let target_fn = module
        .function(target_fn_id)
        .expect("target FnId must exist in SirModule");

    let mut via_defs = Vec::new();
    let (via_adapter_ok_def, via_obs_def, via_dec_eval_def) = if let Some(via) = &target_fn.via {
        let lowered_via = ctx.lower_via_defs(target_fn, via)?;
        let adapter_id = lowered_via.adapter_ok.id;
        let obs_id = lowered_via.obs.id;
        let dec_eval_id = lowered_via.dec_eval.id;
        via_defs.push(lowered_via.adapter_ok);
        via_defs.push(lowered_via.obs);
        via_defs.push(lowered_via.dec_eval);
        (Some(adapter_id), Some(obs_id), Some(dec_eval_id))
    } else {
        (None, None, None)
    };

    // Independently enumerate and lower eligible ContractLaw obligations AFTER `target_fn`.
    let mut lowered_fn_ids = target_reachable;
    let mut extra_user_defs: Vec<VclDef> = Vec::new();
    let mut obligations: Vec<ProofObligation> = Vec::new();
    let mut unsupported_obligations: Vec<UnsupportedObligation> = Vec::new();

    if let FnRole::Candidate(cid) | FnRole::SpecBody(cid) = target_fn.role
        && let Some(contract) = module.contract(cid)
    {
        for law in module.laws.iter().filter(|l| l.target_contract == cid) {
            let push_unsupported = |out: &mut Vec<UnsupportedObligation>, reason: String| {
                out.push(UnsupportedObligation {
                    contract_name: contract.name.clone(),
                    contract_version: contract.version.clone(),
                    law_name: law.name.clone(),
                    target_name: target_fn.name.clone(),
                    reason,
                });
            };

            if contract.determinism != Determinism::Deterministic {
                push_unsupported(
                    &mut unsupported_obligations,
                    "@nondet contract laws are not supported for first-batch universal VCL obligations"
                        .to_string(),
                );
                continue;
            }
            if target_fn.via.is_some() {
                push_unsupported(
                    &mut unsupported_obligations,
                    "candidates using `implements ... via` state adaptation are not supported for first-batch universal VCL obligations"
                        .to_string(),
                );
                continue;
            }
            if fn_has_inout(target_fn) {
                push_unsupported(
                    &mut unsupported_obligations,
                    "candidates with `inout` parameters are not supported for first-batch universal VCL obligations"
                        .to_string(),
                );
                continue;
            }
            let same_sig = target_fn.params.len() == contract.params.len()
                && target_fn
                    .params
                    .iter()
                    .zip(&contract.params)
                    .all(|(a, b)| a.ty == b.ty)
                && target_fn.ret_ty == contract.ret_ty;
            if !same_sig {
                push_unsupported(
                    &mut unsupported_obligations,
                    "candidate signature differs from target contract signature".to_string(),
                );
                continue;
            }
            if law.target_version.is_some() && law.target_version != contract.version {
                push_unsupported(
                    &mut unsupported_obligations,
                    format!(
                        "law target version {:?} does not match contract version {:?}",
                        law.target_version, contract.version
                    ),
                );
                continue;
            }

            let slot_bindings = match &law.kind {
                NormalizedLawKind::Pointwise { slot_bindings, .. } => {
                    if slot_bindings.len() != contract.params.len()
                        || law.call_events.iter().any(|ev| ev.in_repeated_context)
                    {
                        push_unsupported(
                            &mut unsupported_obligations,
                            "law call pattern does not match single-point contract slots"
                                .to_string(),
                        );
                        continue;
                    }
                    slot_bindings
                }
                NormalizedLawKind::SingleCallUninverted => {
                    push_unsupported(
                        &mut unsupported_obligations,
                        "non-bijective single-call law pattern is not supported for first-batch universal VCL obligations"
                            .to_string(),
                    );
                    continue;
                }
                NormalizedLawKind::CrossInput => {
                    push_unsupported(
                        &mut unsupported_obligations,
                        "cross-input / multi-call law is not supported for first-batch universal VCL obligations"
                            .to_string(),
                    );
                    continue;
                }
            };

            // Transactionally lower extra Law-only helper definitions + obligation goal.
            let lifted_checkpoint = ctx.lifted_defs.len();
            let extra_defs_checkpoint = extra_user_defs.len();
            let fn_ids_checkpoint = lowered_fn_ids.clone();

            let lower_result: Result<ProofObligation, LowerError> = (|| {
                let mut law_queue = Vec::new();
                for r in &contract.requires {
                    collect_fn_callees(&r.expr, &mut law_queue);
                }
                for r in &law.requires {
                    collect_fn_callees(&r.expr, &mut law_queue);
                }
                collect_fn_callees(&law.raw_body, &mut law_queue);
                for slot in slot_bindings {
                    if let SlotPattern::ClosedConst(e) = slot {
                        collect_fn_callees(e, &mut law_queue);
                    }
                }

                let mut new_reachable = BTreeSet::new();
                while let Some(fid) = law_queue.pop() {
                    if lowered_fn_ids.contains(&fid) || !new_reachable.insert(fid) {
                        continue;
                    }
                    if let Some(func) = module.function(fid) {
                        for r in &func.requires {
                            collect_fn_callees(&r.expr, &mut law_queue);
                        }
                        collect_fn_callees(&func.body, &mut law_queue);
                    }
                }

                for fid in new_reachable {
                    let func = module
                        .function(fid)
                        .expect("law-reachable FnId must exist in SirModule");
                    extra_user_defs.push(ctx.lower_single_fn(func)?);
                    lowered_fn_ids.insert(fid);
                }

                ctx.lower_pointwise_law_obligation(contract, law, target_fn, slot_bindings)
            })();

            match lower_result {
                Ok(ob) => obligations.push(ob),
                Err(err) => {
                    ctx.lifted_defs.truncate(lifted_checkpoint);
                    extra_user_defs.truncate(extra_defs_checkpoint);
                    lowered_fn_ids = fn_ids_checkpoint;
                    ctx.contract_call_subst = None;
                    push_unsupported(
                        &mut unsupported_obligations,
                        format!("law could not be lowered to VCL obligation: {err}"),
                    );
                }
            }
        }
    }

    let mut all_defs = ctx.lifted_defs;
    all_defs.extend(user_defs);
    all_defs.extend(extra_user_defs);
    all_defs.extend(via_defs);

    Ok(LoweredTargetWithObligations {
        lowered: LoweredEnv {
            env: VclEnv {
                structs,
                enums,
                defs: all_defs,
            },
            target_def: DefId(target_fn_id.0),
            via_adapter_ok_def,
            via_obs_def,
            via_dec_eval_def,
        },
        obligations,
        unsupported_obligations,
    })
}

/// Construct a closed VCL `EvalEq` goal for a `DecisionCase` against `target_fn`
/// without ever injecting `decision.expect` into `lhs`.
pub fn lower_decision_goal(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
) -> Result<VclGoal, LowerError> {
    let via_dec_eval_def = if target_fn.via.is_some() {
        let dec_eval_name = format!("{}$dec_eval", target_fn.name);
        let id = env
            .defs
            .iter()
            .find(|d| d.name == dec_eval_name)
            .map(|d| d.id)
            .ok_or_else(|| LowerError::UnsupportedImperativeControlFlow {
                reason: format!(
                    "missing lowered `via` evaluation wrapper '{dec_eval_name}' in VCL environment"
                ),
                span: target_fn.span,
            })?;
        Some(id)
    } else {
        None
    };

    lower_decision_goal_inner(module, sm, target_fn, decision, env, via_dec_eval_def)
}

/// Companion helper to [`lower_decision_goal`] that reads `via_dec_eval_def` directly from [`LoweredEnv`].
pub fn lower_decision_goal_for_env(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    lowered: &mut LoweredEnv,
) -> Result<VclGoal, LowerError> {
    if target_fn.via.is_some() && lowered.via_dec_eval_def.is_none() {
        return Err(LowerError::UnsupportedImperativeControlFlow {
            reason: format!(
                "missing `via_dec_eval_def` for `via` candidate '{}'",
                target_fn.name
            ),
            span: target_fn.span,
        });
    }
    lower_decision_goal_inner(
        module,
        sm,
        target_fn,
        decision,
        &mut lowered.env,
        lowered.via_dec_eval_def,
    )
}

fn lower_decision_goal_inner(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    decision: &DecisionCase,
    env: &mut VclEnv,
    via_dec_eval_def: Option<DefId>,
) -> Result<VclGoal, LowerError> {
    let max_def = env.defs.iter().map(|d| d.id.0).max().unwrap_or(1000);
    let used_defs: BTreeSet<DefId> = env.defs.iter().map(|d| d.id).collect();
    let mut ctx = LowerBuilder {
        module,
        sm,
        fault: LowerFault::None,
        contract_call_subst: None,
        used_defs,
        next_def_id: max_def.checked_add(100).unwrap_or(1000),
        used_vars: BTreeSet::new(),
        next_var_id: 500_000,
        next_synth_local_id: 0x8000_0000,
        lifted_defs: Vec::new(),
    };
    let empty_map = BTreeMap::new();
    let empty_muts = BTreeSet::new();
    let mut args = Vec::with_capacity(decision.inputs.len());
    for inp in &decision.inputs {
        let mut m = empty_map.clone();
        let (lets, term) = ctx.lower_expr_effects(inp, &mut m, &empty_muts, None)?;
        args.push(wrap_lets(lets, term));
    }
    let mut m = empty_map.clone();
    let (exp_lets, exp_term) =
        ctx.lower_expr_effects(&decision.expect, &mut m, &empty_muts, None)?;
    let expect_vcl = wrap_lets(exp_lets, exp_term);
    env.defs.extend(ctx.lifted_defs);

    if let Some(dec_eval_def) = via_dec_eval_def {
        let lhs = VclTerm::Call {
            callee: dec_eval_def,
            args,
            origin: span_to_origin(sm, decision.span),
        };
        let rhs = VclTerm::TupleLit {
            items: vec![VclTerm::bool_lit(true), expect_vcl],
            origin: span_to_origin(sm, decision.expect.span),
        };
        Ok(VclGoal {
            goal_id: format!("{}::{}", target_fn.name, decision.name),
            target_def: dec_eval_def,
            expected_target_version: target_fn.version.clone(),
            expected_target_digest: None,
            lhs,
            rhs,
        })
    } else {
        let lhs = VclTerm::Call {
            callee: DefId(target_fn.id.0),
            args,
            origin: span_to_origin(sm, decision.span),
        };
        Ok(VclGoal {
            goal_id: format!("{}::{}", target_fn.name, decision.name),
            target_def: DefId(target_fn.id.0),
            expected_target_version: target_fn.version.clone(),
            expected_target_digest: None,
            lhs,
            rhs: expect_vcl,
        })
    }
}

pub fn make_closed_value_goal(
    goal_id: impl Into<String>,
    target_fn: &SirFunction,
    inputs: &[VclValue],
    expected: VclValue,
) -> VclGoal {
    let args = inputs
        .iter()
        .cloned()
        .map(|v| VclTerm::Lit {
            value: v,
            origin: None,
        })
        .collect();
    VclGoal {
        goal_id: goal_id.into(),
        target_def: DefId(target_fn.id.0),
        expected_target_version: target_fn.version.clone(),
        expected_target_digest: None,
        lhs: VclTerm::Call {
            callee: DefId(target_fn.id.0),
            args,
            origin: None,
        },
        rhs: VclTerm::Lit {
            value: expected,
            origin: None,
        },
    }
}

/// Construct a closed point-level dual-evaluation goal targeting `f$dec_eval` (`via` candidate).
pub fn make_closed_via_goal(
    goal_id: String,
    target_def: DefId,
    target_version: Option<String>,
    contract_args: &[VclValue],
    expected_adapter_ok: bool,
    expected_obs: VclValue,
) -> VclGoal {
    let args = contract_args
        .iter()
        .cloned()
        .map(|v| VclTerm::Lit {
            value: v,
            origin: None,
        })
        .collect();
    VclGoal {
        goal_id,
        target_def,
        expected_target_version: target_version,
        expected_target_digest: None,
        lhs: VclTerm::Call {
            callee: target_def,
            args,
            origin: None,
        },
        rhs: VclTerm::TupleLit {
            items: vec![
                VclTerm::Lit {
                    value: VclValue::Bool(expected_adapter_ok),
                    origin: None,
                },
                VclTerm::Lit {
                    value: expected_obs,
                    origin: None,
                },
            ],
            origin: None,
        },
    }
}

#[derive(Clone)]
struct PendingLet {
    var: VarId,
    ty: VclType,
    val: VclTerm,
    origin: Option<SourceOrigin>,
}

fn wrap_lets(lets: Vec<PendingLet>, mut body: VclTerm) -> VclTerm {
    for b in lets.into_iter().rev() {
        body = VclTerm::Let {
            var: b.var,
            ty: b.ty,
            val: Box::new(b.val),
            body: Box::new(body),
            origin: b.origin,
        };
    }
    body
}

#[derive(Clone)]
struct FnReturnCtx {
    /// The lowered VCL return type of the enclosing function:
    /// `R` for non-`inout` functions, or `(R, S_1, ..., S_k)` for `inout` functions.
    vcl_ret_ty: VclType,
    /// `LocalId`s of `inout` parameters packed into the return tuple (empty if non-`inout`).
    /// Under `LowerFault::DropInOutFinalBinding`, holds synthetic entry-parameter `LocalId`s.
    inout_pack_locals: Vec<LocalId>,
}

#[derive(Clone, Copy)]
enum BlockMode<'a> {
    FnTail,
    Value,
    ValueExport(&'a [LocalId]),
}

struct LoweredViaDefs {
    adapter_ok: VclDef,
    obs: VclDef,
    dec_eval: VclDef,
}

struct LoweredFor {
    iter_lets: Vec<PendingLet>,
    fold_term: VclTerm,
    state_vars: Vec<LocalId>,
}

struct LowerBuilder<'a> {
    module: &'a SirModule,
    sm: &'a SourceMap,
    fault: LowerFault,
    contract_call_subst: Option<(vouch_sir::SirContractId, DefId)>,
    used_defs: BTreeSet<DefId>,
    next_def_id: u32,
    used_vars: BTreeSet<VarId>,
    next_var_id: u32,
    next_synth_local_id: u32,
    lifted_defs: Vec<VclDef>,
}

impl<'a> LowerBuilder<'a> {
    fn alloc_def(&mut self) -> DefId {
        let start = self.next_def_id;
        let mut cand = start;
        loop {
            let id = DefId(cand);
            if self.used_defs.insert(id) {
                self.next_def_id = cand.wrapping_add(1);
                return id;
            }
            cand = cand.wrapping_add(1);
            assert!(cand != start, "VCL lowerer exhausted DefId space");
        }
    }

    fn alloc_var(&mut self) -> VarId {
        let start = self.next_var_id;
        let mut cand = start;
        loop {
            let id = VarId(cand);
            if self.used_vars.insert(id) {
                self.next_var_id = cand.wrapping_add(1);
                return id;
            }
            cand = cand.wrapping_add(1);
            assert!(cand != start, "VCL lowerer exhausted VarId space");
        }
    }

    fn alloc_synth_local(&mut self) -> LocalId {
        let id = LocalId(self.next_synth_local_id);
        self.next_synth_local_id = self.next_synth_local_id.wrapping_add(1);
        id
    }

    fn lower_single_fn(&mut self, func: &SirFunction) -> Result<VclDef, LowerError> {
        if func.flavor == FnFlavor::Plain {
            return Err(LowerError::PlainFunctionNotAdmissible {
                fn_name: func.name.clone(),
                span: func.span,
            });
        }

        let mut var_map = BTreeMap::new();
        let mut params = Vec::with_capacity(func.params.len());
        let mut mut_locals = BTreeSet::new();
        let mut inout_pack_locals = Vec::new();

        for p in &func.params {
            let vid = VarId(p.id.0);
            let vty = lower_val_type(&p.ty);
            var_map.insert(p.id, (vid, vty.clone()));
            params.push((vid, p.name.clone(), vty.clone()));
            if p.mode == ParamMode::InOut {
                mut_locals.insert(p.id);
                if self.fault == LowerFault::DropInOutFinalBinding {
                    let entry_lid = self.alloc_synth_local();
                    var_map.insert(entry_lid, (vid, vty));
                    inout_pack_locals.push(entry_lid);
                } else {
                    inout_pack_locals.push(p.id);
                }
            }
        }

        let fn_ret_ty = lowered_fn_ret_type(func);
        let ret_ctx = FnReturnCtx {
            vcl_ret_ty: fn_ret_ty.clone(),
            inout_pack_locals,
        };

        let requires = self.lower_requires_clauses(&func.requires, &var_map)?;
        let body = self.lower_expr_fn_tail(&func.body, &var_map, &mut_locals, &ret_ctx)?;

        Ok(VclDef {
            id: DefId(func.id.0),
            name: func.name.clone(),
            version: func.version.clone(),
            params,
            ret_ty: fn_ret_ty,
            requires,
            body,
            origin: span_to_origin(self.sm, func.span),
        })
    }

    fn lower_requires_clauses(
        &mut self,
        clauses: &[vouch_sir::SirClause],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    ) -> Result<Option<VclTerm>, LowerError> {
        if clauses.is_empty() {
            return Ok(None);
        }
        let empty_muts = BTreeSet::new();
        let mut iter = clauses.iter();
        let first = iter.next().unwrap();
        let mut m = var_map.clone();
        let (lets, first_term) = self.lower_expr_effects(&first.expr, &mut m, &empty_muts, None)?;
        let mut acc = wrap_lets(lets, first_term);
        for clause in iter {
            let mut cm = var_map.clone();
            let (clets, rhs) = self.lower_expr_effects(&clause.expr, &mut cm, &empty_muts, None)?;
            acc = VclTerm::and_short_circuit(
                acc,
                wrap_lets(clets, rhs),
                span_to_origin(self.sm, clause.span),
            );
        }
        Ok(Some(acc))
    }

    fn lower_pointwise_law_obligation(
        &mut self,
        contract: &SirContract,
        law: &SirLaw,
        target_fn: &SirFunction,
        slot_bindings: &[SlotPattern],
    ) -> Result<ProofObligation, LowerError> {
        let mut law_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut law_param_vids: Vec<(VarId, VclType)> = Vec::with_capacity(law.params.len());
        for p in &law.params {
            let vid = self.alloc_var();
            let vty = lower_val_type(&p.ty);
            law_var_map.insert(p.id, (vid, vty.clone()));
            law_param_vids.push((vid, vty));
        }

        let empty_muts = BTreeSet::new();
        let mut contract_var_map: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        let mut const_slot_lets: BTreeMap<LocalId, Vec<PendingLet>> = BTreeMap::new();
        for (c_param, slot) in contract.params.iter().zip(slot_bindings) {
            match slot {
                SlotPattern::BindParam(lp_id) => {
                    let bound = law_var_map.get(lp_id).cloned().ok_or_else(|| {
                        LowerError::UnsupportedImperativeControlFlow {
                            reason: format!(
                                "law '{}' slot binding LocalId({}) not found in law parameters",
                                law.name, lp_id.0
                            ),
                            span: law.span,
                        }
                    })?;
                    contract_var_map.insert(c_param.id, bound);
                }
                SlotPattern::ClosedConst(const_expr) => {
                    let mut empty_map = BTreeMap::new();
                    let (mut lets, cterm) =
                        self.lower_expr_effects(const_expr, &mut empty_map, &empty_muts, None)?;
                    let c_vid = self.alloc_var();
                    let c_ty = lower_val_type(&c_param.ty);
                    lets.push(PendingLet {
                        var: c_vid,
                        ty: c_ty.clone(),
                        val: cterm,
                        origin: span_to_origin(self.sm, const_expr.span),
                    });
                    contract_var_map.insert(c_param.id, (c_vid, c_ty));
                    const_slot_lets.insert(c_param.id, lets);
                }
            }
        }

        let mut antecedents: Vec<VclProp> = Vec::new();
        // 1. Contract preconditions (in declaration order)
        for c_req in &contract.requires {
            let mut free = BTreeSet::new();
            collect_free_in_expr(&c_req.expr, &BTreeSet::new(), &[], &mut free);
            let mut prefix_lets = Vec::new();
            for c_param in &contract.params {
                if free.contains(&c_param.id)
                    && let Some(clets) = const_slot_lets.get(&c_param.id)
                {
                    prefix_lets.extend(clets.iter().cloned());
                }
            }
            let mut cmap = contract_var_map.clone();
            let (lets, term) =
                self.lower_expr_effects(&c_req.expr, &mut cmap, &empty_muts, None)?;
            prefix_lets.extend(lets);
            antecedents.push(bool_term_to_prop(wrap_lets(prefix_lets, term)));
        }

        // 2. Law preconditions & body (with abstract contract calls bound to `target_fn`)
        let prev_subst = self
            .contract_call_subst
            .replace((contract.id, DefId(target_fn.id.0)));
        let law_res: Result<(Vec<VclProp>, VclProp), LowerError> = (|| {
            let mut law_ants = Vec::with_capacity(law.requires.len());
            for l_req in &law.requires {
                let mut lmap = law_var_map.clone();
                let (lets, term) =
                    self.lower_expr_effects(&l_req.expr, &mut lmap, &empty_muts, None)?;
                law_ants.push(bool_term_to_prop(wrap_lets(lets, term)));
            }
            let mut bmap = law_var_map.clone();
            let (blets, bterm) =
                self.lower_expr_effects(&law.raw_body, &mut bmap, &empty_muts, None)?;
            Ok((law_ants, bool_term_to_prop(wrap_lets(blets, bterm))))
        })();
        self.contract_call_subst = prev_subst;
        let (law_ants, body_prop) = law_res?;
        antecedents.extend(law_ants);

        let mut goal = body_prop;
        for ant in antecedents.into_iter().rev() {
            goal = VclProp::Implies(Box::new(ant), Box::new(goal));
        }
        for (vid, vty) in law_param_vids.into_iter().rev() {
            goal = VclProp::Forall {
                var: vid,
                ty: vty,
                body: Box::new(goal),
            };
        }

        Ok(ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::ContractLaw,
                target_name: target_fn.name.clone(),
                target_version: target_fn.version.clone(),
                contract_name: contract.name.clone(),
                contract_version: contract.version.clone(),
                law_name: law.name.clone(),
            },
            target_def: DefId(target_fn.id.0),
            goal,
        })
    }

    fn lower_via_defs(
        &mut self,
        func: &SirFunction,
        via: &SirViaClause,
    ) -> Result<LoweredViaDefs, LowerError> {
        let via_origin = span_to_origin(self.sm, via.span);
        let z_ty = lowered_fn_ret_type(func);
        let raw_ret_ty = lower_val_type(&func.ret_ty);
        let has_inout = fn_has_inout(func);
        let contract = self
            .module
            .contract(via.contract_id)
            .expect("via target contract must exist in SirModule");
        let contract_ret_ty = lower_val_type(&contract.ret_ty);

        // 1. Emit `f$adapter_ok(p_0, ..., p_{n-1}, z: z_ty) -> Bool`
        let adapter_ok = {
            let (params, base_var_map, z_lets, ret_var) = self.build_via_helper_preamble(
                func,
                via,
                &z_ty,
                &raw_ret_ty,
                has_inout,
                &via_origin,
            );
            let empty_muts = BTreeSet::new();
            let mut varms = Vec::with_capacity(via.arms.len());
            for arm in &via.arms {
                let arm_origin = span_to_origin(self.sm, arm.span);
                let mut arm_map = base_var_map.clone();
                let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                let mut conds = Vec::new();

                if self.fault != LowerFault::DropViaFramePreserve {
                    for s_id in &arm.auto_preserve_inouts {
                        let (post_vid, _) = base_var_map[s_id];
                        let old_lid = via
                            .old_param_locals
                            .iter()
                            .find(|(pid, _)| pid == s_id)
                            .map(|(_, oid)| *oid)
                            .expect("auto_preserve inout must have old_param_local");
                        let (old_vid, _) = base_var_map[&old_lid];
                        conds.push(VclTerm::Binary {
                            op: VclBinOp::Eq,
                            lhs: Box::new(VclTerm::Var {
                                id: post_vid,
                                origin: arm_origin.clone(),
                            }),
                            rhs: Box::new(VclTerm::Var {
                                id: old_vid,
                                origin: arm_origin.clone(),
                            }),
                            origin: arm_origin.clone(),
                        });
                    }
                }

                if let Some(g) = &arm.guard {
                    let mut gmap = arm_map.clone();
                    let (g_lets, g_term) =
                        self.lower_expr_effects(g, &mut gmap, &empty_muts, None)?;
                    conds.push(wrap_lets(g_lets, g_term));
                }

                let arm_body = conjoin_terms(conds, arm_origin);
                varms.push(VclMatchArm {
                    pattern: vpat,
                    guard: None,
                    body: arm_body,
                });
            }

            let match_term = VclTerm::Match {
                scrutinee: Box::new(VclTerm::var(ret_var)),
                arms: varms,
                origin: via_origin.clone(),
            };
            VclDef {
                id: self.alloc_def(),
                name: format!("{}$adapter_ok", func.name),
                version: func.version.clone(),
                params,
                ret_ty: VclType::Bool,
                requires: None,
                body: wrap_lets(z_lets, match_term),
                origin: via_origin.clone(),
            }
        };

        // 2. Emit `f$obs(p_0, ..., p_{n-1}, z: z_ty) -> ContractRet`
        let obs = {
            let (params, base_var_map, z_lets, ret_var) = self.build_via_helper_preamble(
                func,
                via,
                &z_ty,
                &raw_ret_ty,
                has_inout,
                &via_origin,
            );
            let empty_muts = BTreeSet::new();
            let mut varms = Vec::with_capacity(via.arms.len());
            for arm in &via.arms {
                let mut arm_map = base_var_map.clone();
                let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                let (b_lets, b_term) =
                    self.lower_expr_effects(&arm.body, &mut arm_map, &empty_muts, None)?;
                varms.push(VclMatchArm {
                    pattern: vpat,
                    guard: None,
                    body: wrap_lets(b_lets, b_term),
                });
            }
            let match_term = VclTerm::Match {
                scrutinee: Box::new(VclTerm::var(ret_var)),
                arms: varms,
                origin: via_origin.clone(),
            };
            VclDef {
                id: self.alloc_def(),
                name: format!("{}$obs", func.name),
                version: func.version.clone(),
                params,
                ret_ty: contract_ret_ty.clone(),
                requires: None,
                body: wrap_lets(z_lets, match_term),
                origin: via_origin.clone(),
            }
        };

        // 3. Emit `f$dec_eval(c_0, ..., c_{m-1}) -> (Bool, ContractRet)` in contract parameter order.
        let dec_eval = {
            let mut c_params = Vec::with_capacity(via.contract_param_map.len());
            let mut c_param_vids = Vec::with_capacity(via.contract_param_map.len());
            for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
                let vid = self.alloc_var();
                let p = &func.params[p_idx];
                let cname = contract
                    .params
                    .get(c_idx)
                    .map(|cp| cp.name.clone())
                    .unwrap_or_else(|| p.name.clone());
                c_params.push((vid, cname, lower_val_type(&p.ty)));
                c_param_vids.push(vid);
            }

            // Invert `contract_param_map` (`c_idx -> p_idx`) to build candidate argument order.
            let mut cand_arg_vids = vec![VarId(0); func.params.len()];
            for (c_idx, &p_idx) in via.contract_param_map.iter().enumerate() {
                cand_arg_vids[p_idx] = c_param_vids[c_idx];
            }

            let mut req_var_map = BTreeMap::new();
            for (p_idx, p) in func.params.iter().enumerate() {
                req_var_map.insert(p.id, (cand_arg_vids[p_idx], lower_val_type(&p.ty)));
            }
            let dec_requires = self.lower_requires_clauses(&func.requires, &req_var_map)?;

            let cand_args: Vec<VclTerm> = cand_arg_vids
                .iter()
                .map(|&vid| VclTerm::Var {
                    id: vid,
                    origin: via_origin.clone(),
                })
                .collect();

            let z_vid = self.alloc_var();
            let mut adapter_args = cand_args.clone();
            adapter_args.push(VclTerm::Var {
                id: z_vid,
                origin: via_origin.clone(),
            });
            let mut obs_args = cand_args.clone();
            obs_args.push(VclTerm::Var {
                id: z_vid,
                origin: via_origin.clone(),
            });

            let call_f = VclTerm::Call {
                callee: DefId(func.id.0),
                args: cand_args,
                origin: via_origin.clone(),
            };
            let call_adapter = VclTerm::Call {
                callee: adapter_ok.id,
                args: adapter_args,
                origin: via_origin.clone(),
            };
            let call_obs = VclTerm::Call {
                callee: obs.id,
                args: obs_args,
                origin: via_origin.clone(),
            };

            let body = VclTerm::Let {
                var: z_vid,
                ty: z_ty,
                val: Box::new(call_f),
                body: Box::new(VclTerm::TupleLit {
                    items: vec![call_adapter, call_obs],
                    origin: via_origin.clone(),
                }),
                origin: via_origin.clone(),
            };

            VclDef {
                id: self.alloc_def(),
                name: format!("{}$dec_eval", func.name),
                version: func.version.clone(),
                params: c_params,
                ret_ty: VclType::Tuple(vec![VclType::Bool, contract_ret_ty]),
                requires: dec_requires,
                body,
                origin: via_origin,
            }
        };

        Ok(LoweredViaDefs {
            adapter_ok,
            obs,
            dec_eval,
        })
    }

    #[allow(clippy::type_complexity)]
    fn build_via_helper_preamble(
        &mut self,
        func: &SirFunction,
        via: &SirViaClause,
        z_ty: &VclType,
        raw_ret_ty: &VclType,
        has_inout: bool,
        origin: &Option<SourceOrigin>,
    ) -> (
        Vec<(VarId, String, VclType)>,
        BTreeMap<LocalId, (VarId, VclType)>,
        Vec<PendingLet>,
        VarId,
    ) {
        let mut params = Vec::with_capacity(func.params.len() + 1);
        let mut entry_vids: BTreeMap<LocalId, (VarId, VclType)> = BTreeMap::new();
        for p in &func.params {
            let pvid = self.alloc_var();
            let pty = lower_val_type(&p.ty);
            let pname = if p.mode == ParamMode::InOut {
                format!("{}_old", p.name)
            } else {
                p.name.clone()
            };
            params.push((pvid, pname, pty.clone()));
            entry_vids.insert(p.id, (pvid, pty));
        }
        let z_vid = self.alloc_var();
        params.push((z_vid, "z".to_string(), z_ty.clone()));

        let mut base_var_map = BTreeMap::new();
        let mut z_lets = Vec::new();

        let ret_var = if has_inout {
            let rv = self.alloc_var();
            z_lets.push(PendingLet {
                var: rv,
                ty: raw_ret_ty.clone(),
                val: VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::Var {
                        id: z_vid,
                        origin: origin.clone(),
                    }),
                    index: 0,
                    origin: origin.clone(),
                },
                origin: origin.clone(),
            });
            rv
        } else {
            z_vid
        };
        base_var_map.insert(via.ret_binder_id, (ret_var, raw_ret_ty.clone()));

        let mut inout_idx = 0usize;
        for p in &func.params {
            let (entry_vid, vty) = entry_vids[&p.id].clone();
            if p.mode == ParamMode::InOut {
                let post_vid = self.alloc_var();
                z_lets.push(PendingLet {
                    var: post_vid,
                    ty: vty.clone(),
                    val: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::Var {
                            id: z_vid,
                            origin: origin.clone(),
                        }),
                        index: 1 + inout_idx,
                        origin: origin.clone(),
                    },
                    origin: origin.clone(),
                });
                base_var_map.insert(p.id, (post_vid, vty));
                inout_idx += 1;
            } else {
                base_var_map.insert(p.id, (entry_vid, vty));
            }
        }

        for &(s_id, old_id) in &via.old_param_locals {
            let (entry_vid, vty) = entry_vids[&s_id].clone();
            base_var_map.insert(old_id, (entry_vid, vty));
        }

        (params, base_var_map, z_lets, ret_var)
    }

    fn lower_pattern(
        &mut self,
        pat: &TypedPattern,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
    ) -> VclPattern {
        match pat {
            TypedPattern::Wildcard(_) => VclPattern::Wildcard,
            TypedPattern::Bind { id, ty, .. } => {
                let vid = self.alloc_var();
                var_map.insert(*id, (vid, lower_val_type(ty)));
                VclPattern::Bind(vid)
            }
            TypedPattern::BoolLit(b, _) => VclPattern::Lit(VclValue::Bool(*b)),
            TypedPattern::IntLit(n, _) => VclPattern::Lit(VclValue::Int(n.clone())),
            TypedPattern::U64Lit(u, _) => VclPattern::Lit(VclValue::U64(*u)),
            TypedPattern::Tuple(ps, _) => {
                if ps.is_empty() {
                    VclPattern::Lit(VclValue::Unit)
                } else {
                    VclPattern::Tuple(ps.iter().map(|p| self.lower_pattern(p, var_map)).collect())
                }
            }
            TypedPattern::OptionSome(p, _) => {
                VclPattern::OptionSome(Box::new(self.lower_pattern(p, var_map)))
            }
            TypedPattern::OptionNone(_) => VclPattern::OptionNone,
            TypedPattern::EnumVariant {
                enum_id,
                variant_idx,
                payload,
                ..
            } => VclPattern::EnumVariant {
                enum_id: EnumId(enum_id.0),
                variant_idx: *variant_idx,
                payload: payload
                    .as_ref()
                    .map(|p| Box::new(self.lower_pattern(p, var_map))),
            },
        }
    }

    /// Lift a non-escaping closure `(params...) -> body` into a top-level first-order `VclDef`,
    /// sorting captured locals deterministically by `LocalId`.
    fn lift_closure(
        &mut self,
        label: &str,
        closure_params: &[TypedParam],
        body: &SirExpr,
        outer_var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        origin_span: Span,
    ) -> Result<(DefId, Vec<VclTerm>), LowerError> {
        let mut bound = BTreeSet::new();
        for p in closure_params {
            bound.insert(p.id);
        }
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &bound, &[], &mut free_locals);

        let mut env_args = Vec::with_capacity(free_locals.len());
        let mut vcl_params = Vec::with_capacity(free_locals.len() + closure_params.len());
        let mut inner_var_map = BTreeMap::new();

        // Free locals are iterated in sorted `LocalId` order (`BTreeSet<LocalId>`).
        for lid in free_locals {
            let (outer_vid, vty) = outer_var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: span_to_origin(self.sm, origin_span),
            });
            let cap_vid = self.alloc_var();
            inner_var_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        for (idx, p) in closure_params.iter().enumerate() {
            let pvid = self.alloc_var();
            let pty = lower_val_type(&p.ty);
            if self.fault == LowerFault::FreezeMapValuesKeyToOne
                && label == "map_values"
                && idx == 0
                && pty == VclType::U64
            {
                // Fault injection for T08: map `id` to a dummy constant `1u64` let-binding instead of `pvid`!
                let frozen_vid = self.alloc_var();
                inner_var_map.insert(p.id, (frozen_vid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            } else {
                inner_var_map.insert(p.id, (pvid, pty.clone()));
                vcl_params.push((pvid, p.name.clone(), pty));
            }
        }

        let ret_ty = lower_val_type(body.ty.as_ref().expect("typed closure body has value type"));
        let empty_muts = BTreeSet::new();
        let mut body_map = inner_var_map.clone();
        let (b_lets, b_term) = self.lower_expr_effects(body, &mut body_map, &empty_muts, None)?;
        let mut lowered_body = wrap_lets(b_lets, b_term);

        if self.fault == LowerFault::FreezeMapValuesKeyToOne
            && label == "map_values"
            && !closure_params.is_empty()
            && lower_val_type(&closure_params[0].ty) == VclType::U64
        {
            let (frozen_vid, _) = inner_var_map[&closure_params[0].id];
            lowered_body = VclTerm::Let {
                var: frozen_vid,
                ty: VclType::U64,
                val: Box::new(VclTerm::u64_lit(1)),
                body: Box::new(lowered_body),
                origin: None,
            };
        }

        let def_id = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: def_id,
            name: format!("lifted${label}${}", def_id.0),
            version: None,
            params: vcl_params,
            ret_ty,
            requires: None,
            body: lowered_body,
            origin: span_to_origin(self.sm, origin_span),
        });

        Ok((def_id, env_args))
    }

    /// Lower an expression in function-tail position, always returning a `VclTerm`
    /// of type `ret_ctx.vcl_ret_ty` (packing `inout` final bindings into the return tuple).
    fn lower_expr_fn_tail(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::Block { stmts, tail } => self.lower_block(
                stmts,
                tail.as_deref(),
                expr.span,
                var_map,
                mut_locals,
                Some(ret_ctx),
                BlockMode::FnTail,
            ),
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let Some(eb) = else_branch else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`if` without `else` in function tail position".to_string(),
                        span: expr.span,
                    });
                };
                let mut cond_map = var_map.clone();
                let (cond_lets, vcond) =
                    self.lower_expr_effects(cond, &mut cond_map, mut_locals, Some(ret_ctx))?;
                let vt = self.lower_expr_fn_tail(then_branch, &cond_map, mut_locals, ret_ctx)?;
                let ve = self.lower_expr_fn_tail(eb, &cond_map, mut_locals, ret_ctx)?;
                Ok(wrap_lets(
                    cond_lets,
                    VclTerm::If {
                        cond: Box::new(vcond),
                        then_branch: Box::new(vt),
                        else_branch: Box::new(ve),
                        origin,
                    },
                ))
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let mut s_map = var_map.clone();
                let (s_lets, vscrut) =
                    self.lower_expr_effects(scrutinee, &mut s_map, mut_locals, Some(ret_ctx))?;
                let mut varms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let mut arm_map = s_map.clone();
                    let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                    let vguard = match &arm.guard {
                        Some(g) => {
                            let mut g_map = arm_map.clone();
                            let (g_lets, g_term) =
                                self.lower_expr_effects(g, &mut g_map, mut_locals, Some(ret_ctx))?;
                            Some(wrap_lets(g_lets, g_term))
                        }
                        None => None,
                    };
                    let vbody =
                        self.lower_expr_fn_tail(&arm.body, &arm_map, mut_locals, ret_ctx)?;
                    varms.push(VclMatchArm {
                        pattern: vpat,
                        guard: vguard,
                        body: vbody,
                    });
                }
                Ok(wrap_lets(
                    s_lets,
                    VclTerm::Match {
                        scrutinee: Box::new(vscrut),
                        arms: varms,
                        origin,
                    },
                ))
            }
            TypedExprKind::Return { value } => {
                let mut local_map = var_map.clone();
                let (lets, val_term) =
                    self.lower_expr_effects(value, &mut local_map, mut_locals, Some(ret_ctx))?;
                Ok(wrap_lets(
                    lets,
                    pack_return_value(val_term, &local_map, Some(ret_ctx), origin),
                ))
            }
            _ => {
                let mut local_map = var_map.clone();
                let (lets, val_term) =
                    self.lower_expr_effects(expr, &mut local_map, mut_locals, Some(ret_ctx))?;
                Ok(wrap_lets(
                    lets,
                    pack_return_value(val_term, &local_map, Some(ret_ctx), origin),
                ))
            }
        }
    }

    /// Lower an expression in value position, threading any `inout` call mutations into
    /// `var_map` and returning pending `Let` bindings that must wrap uses of the returned term.
    fn lower_expr_effects(
        &mut self,
        expr: &SirExpr,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::IntLit(n) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::Int(n.clone()),
                    origin,
                },
            )),
            TypedExprKind::U64Lit(u) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::U64(*u),
                    origin,
                },
            )),
            TypedExprKind::BoolLit(b) => Ok((
                Vec::new(),
                VclTerm::Lit {
                    value: VclValue::Bool(*b),
                    origin,
                },
            )),
            TypedExprKind::Local { id, .. } => {
                let (vid, _) = var_map[id];
                Ok((Vec::new(), VclTerm::Var { id: vid, origin }))
            }
            TypedExprKind::TupleLit(items) => {
                if items.is_empty() {
                    return Ok((
                        Vec::new(),
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin,
                        },
                    ));
                }
                let mut lets = Vec::new();
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    let (il, it) = self.lower_expr_effects(i, var_map, mut_locals, ret_ctx)?;
                    lets.extend(il);
                    vitems.push(it);
                }
                Ok((
                    lets,
                    VclTerm::TupleLit {
                        items: vitems,
                        origin,
                    },
                ))
            }
            TypedExprKind::TupleProj { tuple, index } => {
                let (lets, t) = self.lower_expr_effects(tuple, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::TupleProj {
                        tuple: Box::new(t),
                        index: *index,
                        origin,
                    },
                ))
            }
            TypedExprKind::OptionSome { elem_ty, value } => {
                let (lets, v) = self.lower_expr_effects(value, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::SomeLit {
                        elem_ty: lower_val_type(elem_ty),
                        value: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::OptionNone { elem_ty } => Ok((
                Vec::new(),
                VclTerm::NoneLit {
                    elem_ty: lower_val_type(elem_ty),
                    origin,
                },
            )),
            TypedExprKind::ListLit { elem_ty, items } => {
                let mut lets = Vec::new();
                let mut vitems = Vec::with_capacity(items.len());
                for i in items {
                    let (il, it) = self.lower_expr_effects(i, var_map, mut_locals, ret_ctx)?;
                    lets.extend(il);
                    vitems.push(it);
                }
                Ok((
                    lets,
                    VclTerm::ListLit {
                        elem_ty: lower_val_type(elem_ty),
                        items: vitems,
                        origin,
                    },
                ))
            }
            TypedExprKind::MapLit {
                key_ty,
                val_ty,
                entries,
            } => {
                let mut lets = Vec::new();
                let mut ventries = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let (kl, kt) = self.lower_expr_effects(k, var_map, mut_locals, ret_ctx)?;
                    lets.extend(kl);
                    let (vl, vt) = self.lower_expr_effects(v, var_map, mut_locals, ret_ctx)?;
                    lets.extend(vl);
                    ventries.push((kt, vt));
                }
                Ok((
                    lets,
                    VclTerm::MapLit {
                        key_ty: lower_val_type(key_ty),
                        val_ty: lower_val_type(val_ty),
                        entries: ventries,
                        origin,
                    },
                ))
            }
            TypedExprKind::StructLit { id, fields } => {
                let mut lets = Vec::new();
                let mut vfields = Vec::with_capacity(fields.len());
                for f in fields {
                    let (fl, ft) = self.lower_expr_effects(f, var_map, mut_locals, ret_ctx)?;
                    lets.extend(fl);
                    vfields.push(ft);
                }
                Ok((
                    lets,
                    VclTerm::StructLit {
                        id: StructId(id.0),
                        fields: vfields,
                        origin,
                    },
                ))
            }
            TypedExprKind::FieldProj {
                base, field_idx, ..
            } => {
                let (lets, b) = self.lower_expr_effects(base, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::FieldProj {
                        base: Box::new(b),
                        field_idx: *field_idx,
                        origin,
                    },
                ))
            }
            TypedExprKind::EnumLit {
                id,
                variant_idx,
                payload,
            } => {
                let mut lets = Vec::new();
                let vpayload = match payload {
                    Some(p) => {
                        let (pl, pt) = self.lower_expr_effects(p, var_map, mut_locals, ret_ctx)?;
                        lets.extend(pl);
                        Some(Box::new(pt))
                    }
                    None => None,
                };
                Ok((
                    lets,
                    VclTerm::EnumLit {
                        id: EnumId(id.0),
                        variant_idx: *variant_idx,
                        payload: vpayload,
                        origin,
                    },
                ))
            }
            TypedExprKind::Unary { op, expr: inner } => {
                let vop = match op {
                    UnaryOp::Neg => VclUnaryOp::Neg,
                    UnaryOp::Not => VclUnaryOp::Not,
                };
                let (lets, v) = self.lower_expr_effects(inner, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Unary {
                        op: vop,
                        expr: Box::new(v),
                        origin,
                    },
                ))
            }
            TypedExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::And | BinOp::Or => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let mut rhs_muts = BTreeSet::new();
                    collect_assigned_locals_expr(rhs, mut_locals, &mut rhs_muts);
                    if rhs_muts.is_empty() {
                        let mut rmap = var_map.clone();
                        let (r_lets, r) =
                            self.lower_expr_effects(rhs, &mut rmap, mut_locals, ret_ctx)?;
                        let r_wrapped = wrap_lets(r_lets, r);
                        let term = if *op == BinOp::And {
                            VclTerm::and_short_circuit(l, r_wrapped, origin)
                        } else {
                            VclTerm::or_short_circuit(l, r_wrapped, origin)
                        };
                        Ok((lets, term))
                    } else {
                        let state_vars: Vec<LocalId> = rhs_muts.into_iter().collect();
                        let mut rmap = var_map.clone();
                        let (r_lets, r) =
                            self.lower_expr_effects(rhs, &mut rmap, mut_locals, ret_ctx)?;
                        let r_packed = wrap_lets(
                            r_lets,
                            pack_value_and_vars(r, &state_vars, &rmap, origin.clone()),
                        );
                        let short_lit = VclTerm::bool_lit(*op == BinOp::Or);
                        let short_packed =
                            pack_value_and_vars(short_lit, &state_vars, var_map, origin.clone());
                        let if_term = if *op == BinOp::And {
                            VclTerm::If {
                                cond: Box::new(l),
                                then_branch: Box::new(r_packed),
                                else_branch: Box::new(short_packed),
                                origin: origin.clone(),
                            }
                        } else {
                            VclTerm::If {
                                cond: Box::new(l),
                                then_branch: Box::new(short_packed),
                                else_branch: Box::new(r_packed),
                                origin: origin.clone(),
                            }
                        };
                        let res_term = self.bind_exported_tuple(
                            if_term,
                            VclType::Bool,
                            &state_vars,
                            var_map,
                            &mut lets,
                            origin,
                        );
                        Ok((lets, res_term))
                    }
                }
                BinOp::Concat => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let (r_lets, r) = self.lower_expr_effects(rhs, var_map, mut_locals, ret_ctx)?;
                    lets.extend(r_lets);
                    Ok((
                        lets,
                        VclTerm::Container {
                            op: VclContainerOp::ListConcat {
                                lhs: Box::new(l),
                                rhs: Box::new(r),
                            },
                            origin,
                        },
                    ))
                }
                _ => {
                    let (mut lets, l) =
                        self.lower_expr_effects(lhs, var_map, mut_locals, ret_ctx)?;
                    let (r_lets, r) = self.lower_expr_effects(rhs, var_map, mut_locals, ret_ctx)?;
                    lets.extend(r_lets);
                    let vop = match op {
                        BinOp::Add => VclBinOp::Add,
                        BinOp::Sub => VclBinOp::Sub,
                        BinOp::Mul => VclBinOp::Mul,
                        BinOp::Div => VclBinOp::Div,
                        BinOp::Mod => VclBinOp::Mod,
                        BinOp::Eq => VclBinOp::Eq,
                        BinOp::Ne => VclBinOp::Ne,
                        BinOp::Lt => VclBinOp::Lt,
                        BinOp::Le => VclBinOp::Le,
                        BinOp::Gt => VclBinOp::Gt,
                        BinOp::Ge => VclBinOp::Ge,
                        BinOp::And | BinOp::Or | BinOp::Concat => unreachable!(),
                    };
                    Ok((
                        lets,
                        VclTerm::Binary {
                            op: vop,
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                            origin,
                        },
                    ))
                }
            },
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (mut lets, vcond) =
                    self.lower_expr_effects(cond, var_map, mut_locals, ret_ctx)?;
                let Some(eb) = else_branch else {
                    if expr.ty.is_some() {
                        return Err(LowerError::UnsupportedImperativeControlFlow {
                            reason: "`if` without `else` in value position".to_string(),
                            span: expr.span,
                        });
                    }
                    let mut mutated = BTreeSet::new();
                    collect_assigned_locals_expr(then_branch, mut_locals, &mut mutated);
                    if mutated.is_empty() {
                        let mut tmap = var_map.clone();
                        let (tl, vt) =
                            self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                        return Ok((
                            lets,
                            VclTerm::If {
                                cond: Box::new(vcond),
                                then_branch: Box::new(wrap_lets(tl, vt)),
                                else_branch: Box::new(VclTerm::Lit {
                                    value: VclValue::Unit,
                                    origin: origin.clone(),
                                }),
                                origin,
                            },
                        ));
                    }
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let vt_packed = wrap_lets(
                        tl,
                        pack_value_and_vars(vt, &state_vars, &tmap, origin.clone()),
                    );
                    let ve_packed = pack_value_and_vars(
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        },
                        &state_vars,
                        var_map,
                        origin.clone(),
                    );
                    let if_term = VclTerm::If {
                        cond: Box::new(vcond),
                        then_branch: Box::new(vt_packed),
                        else_branch: Box::new(ve_packed),
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        if_term,
                        VclType::Unit,
                        &state_vars,
                        var_map,
                        &mut lets,
                        origin,
                    );
                    return Ok((lets, res_term));
                };
                let mut mutated = BTreeSet::new();
                collect_assigned_locals_expr(then_branch, mut_locals, &mut mutated);
                collect_assigned_locals_expr(eb, mut_locals, &mut mutated);

                if mutated.is_empty() || expr.diverges {
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let mut emap = var_map.clone();
                    let (el, ve) = self.lower_expr_effects(eb, &mut emap, mut_locals, ret_ctx)?;
                    Ok((
                        lets,
                        VclTerm::If {
                            cond: Box::new(vcond),
                            then_branch: Box::new(wrap_lets(tl, vt)),
                            else_branch: Box::new(wrap_lets(el, ve)),
                            origin,
                        },
                    ))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let mut tmap = var_map.clone();
                    let (tl, vt) =
                        self.lower_expr_effects(then_branch, &mut tmap, mut_locals, ret_ctx)?;
                    let vt_packed = wrap_lets(
                        tl,
                        pack_value_and_vars(vt, &state_vars, &tmap, origin.clone()),
                    );
                    let mut emap = var_map.clone();
                    let (el, ve) = self.lower_expr_effects(eb, &mut emap, mut_locals, ret_ctx)?;
                    let ve_packed = wrap_lets(
                        el,
                        pack_value_and_vars(ve, &state_vars, &emap, origin.clone()),
                    );
                    let if_term = VclTerm::If {
                        cond: Box::new(vcond),
                        then_branch: Box::new(vt_packed),
                        else_branch: Box::new(ve_packed),
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        if_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        origin,
                    );
                    Ok((lets, res_term))
                }
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let (mut lets, vscrut) =
                    self.lower_expr_effects(scrutinee, var_map, mut_locals, ret_ctx)?;
                let mut mutated = BTreeSet::new();
                for arm in arms {
                    collect_assigned_locals_expr(&arm.body, mut_locals, &mut mutated);
                }

                if mutated.is_empty() || expr.diverges {
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = var_map.clone();
                        let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                        let vguard = match &arm.guard {
                            Some(g) => {
                                let mut gmap = arm_map.clone();
                                let (gl, gt) =
                                    self.lower_expr_effects(g, &mut gmap, mut_locals, ret_ctx)?;
                                Some(wrap_lets(gl, gt))
                            }
                            None => None,
                        };
                        let (bl, bt) =
                            self.lower_expr_effects(&arm.body, &mut arm_map, mut_locals, ret_ctx)?;
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body: wrap_lets(bl, bt),
                        });
                    }
                    Ok((
                        lets,
                        VclTerm::Match {
                            scrutinee: Box::new(vscrut),
                            arms: varms,
                            origin,
                        },
                    ))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let mut varms = Vec::with_capacity(arms.len());
                    for arm in arms {
                        let mut arm_map = var_map.clone();
                        let vpat = self.lower_pattern(&arm.pattern, &mut arm_map);
                        let vguard = match &arm.guard {
                            Some(g) => {
                                let mut gmap = arm_map.clone();
                                let (gl, gt) =
                                    self.lower_expr_effects(g, &mut gmap, mut_locals, ret_ctx)?;
                                Some(wrap_lets(gl, gt))
                            }
                            None => None,
                        };
                        let (bl, bt) =
                            self.lower_expr_effects(&arm.body, &mut arm_map, mut_locals, ret_ctx)?;
                        let body = wrap_lets(
                            bl,
                            pack_value_and_vars(bt, &state_vars, &arm_map, origin.clone()),
                        );
                        varms.push(VclMatchArm {
                            pattern: vpat,
                            guard: vguard,
                            body,
                        });
                    }
                    let match_term = VclTerm::Match {
                        scrutinee: Box::new(vscrut),
                        arms: varms,
                        origin: origin.clone(),
                    };
                    let res_term = self.bind_exported_tuple(
                        match_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        origin,
                    );
                    Ok((lets, res_term))
                }
            }
            TypedExprKind::Call {
                target,
                callee_name,
                args,
                ..
            } => match target {
                CallTarget::Function(fid) => {
                    let callee_fn = self
                        .module
                        .function(*fid)
                        .expect("called FnId must exist in SirModule");
                    let mut lets = Vec::new();
                    let mut vargs = Vec::with_capacity(args.len());
                    let mut inout_targets: Vec<(LocalId, VclType)> = Vec::new();
                    for a in args {
                        if a.is_inout {
                            let TypedExprKind::Local { id, .. } = &a.expr.kind else {
                                return Err(LowerError::UnsupportedImperativeControlFlow {
                                    reason: "`inout` argument must be a local variable".to_string(),
                                    span: a.span,
                                });
                            };
                            let (vid, vty) = var_map[id].clone();
                            vargs.push(VclTerm::Var {
                                id: vid,
                                origin: span_to_origin(self.sm, a.expr.span),
                            });
                            inout_targets.push((*id, vty));
                        } else {
                            let (al, at) =
                                self.lower_expr_effects(&a.expr, var_map, mut_locals, ret_ctx)?;
                            lets.extend(al);
                            vargs.push(at);
                        }
                    }

                    let call_term = VclTerm::Call {
                        callee: DefId(fid.0),
                        args: vargs,
                        origin: origin.clone(),
                    };
                    if fn_has_inout(callee_fn) {
                        let call_res_ty = lowered_fn_ret_type(callee_fn);
                        let call_res_vid = self.alloc_var();
                        lets.push(PendingLet {
                            var: call_res_vid,
                            ty: call_res_ty,
                            val: call_term,
                            origin: origin.clone(),
                        });
                        for (idx, (lid, vty)) in inout_targets.into_iter().enumerate() {
                            let out_vid = self.alloc_var();
                            lets.push(PendingLet {
                                var: out_vid,
                                ty: vty.clone(),
                                val: VclTerm::TupleProj {
                                    tuple: Box::new(VclTerm::var(call_res_vid)),
                                    index: 1 + idx,
                                    origin: origin.clone(),
                                },
                                origin: origin.clone(),
                            });
                            var_map.insert(lid, (out_vid, vty));
                        }
                        Ok((
                            lets,
                            VclTerm::TupleProj {
                                tuple: Box::new(VclTerm::var(call_res_vid)),
                                index: 0,
                                origin,
                            },
                        ))
                    } else {
                        Ok((lets, call_term))
                    }
                }
                CallTarget::Contract(cid) => {
                    if let Some((subst_cid, target_def_id)) = self.contract_call_subst
                        && *cid == subst_cid
                    {
                        let mut lets = Vec::new();
                        let mut vargs = Vec::with_capacity(args.len());
                        for a in args {
                            let (al, at) =
                                self.lower_expr_effects(&a.expr, var_map, mut_locals, ret_ctx)?;
                            lets.extend(al);
                            vargs.push(at);
                        }
                        Ok((
                            lets,
                            VclTerm::Call {
                                callee: target_def_id,
                                args: vargs,
                                origin,
                            },
                        ))
                    } else {
                        Err(LowerError::AbstractContractInTerm {
                            callee: callee_name.clone(),
                            span: expr.span,
                        })
                    }
                }
            },
            TypedExprKind::ContainerOp(cop) => {
                self.lower_container_op(cop, expr.span, var_map, mut_locals, ret_ctx)
            }
            TypedExprKind::Quantifier {
                kind,
                pattern,
                elem_ty,
                coll,
                body,
            } => self.lower_quantifier(
                *kind, pattern, elem_ty, coll, body, expr.span, var_map, mut_locals, ret_ctx,
            ),
            TypedExprKind::Return { value } => {
                let (lets, val_term) =
                    self.lower_expr_effects(value, var_map, mut_locals, ret_ctx)?;
                Ok((lets, pack_return_value(val_term, var_map, ret_ctx, origin)))
            }
            TypedExprKind::Block { stmts, tail } => {
                if expr.diverges
                    && let Some(rc) = ret_ctx
                {
                    let term = self.lower_block(
                        stmts,
                        tail.as_deref(),
                        expr.span,
                        var_map,
                        mut_locals,
                        Some(rc),
                        BlockMode::FnTail,
                    )?;
                    return Ok((Vec::new(), term));
                }
                let mut mutated = BTreeSet::new();
                collect_assigned_locals_stmts(stmts, mut_locals, &mut mutated);
                if let Some(t) = tail {
                    collect_assigned_locals_expr(t, mut_locals, &mut mutated);
                }
                if mutated.is_empty() {
                    let term = self.lower_block(
                        stmts,
                        tail.as_deref(),
                        expr.span,
                        var_map,
                        mut_locals,
                        ret_ctx,
                        BlockMode::Value,
                    )?;
                    Ok((Vec::new(), term))
                } else {
                    let state_vars: Vec<LocalId> = mutated.into_iter().collect();
                    let val_ty = expr
                        .ty
                        .as_ref()
                        .map(lower_val_type)
                        .unwrap_or(VclType::Unit);
                    let block_term = self.lower_block(
                        stmts,
                        tail.as_deref(),
                        expr.span,
                        var_map,
                        mut_locals,
                        ret_ctx,
                        BlockMode::ValueExport(&state_vars),
                    )?;
                    let mut lets = Vec::new();
                    let res_term = self.bind_exported_tuple(
                        block_term,
                        val_ty,
                        &state_vars,
                        var_map,
                        &mut lets,
                        origin,
                    );
                    Ok((lets, res_term))
                }
            }
        }
    }

    fn bind_exported_tuple(
        &mut self,
        tuple_term: VclTerm,
        val_ty: VclType,
        state_vars: &[LocalId],
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        lets: &mut Vec<PendingLet>,
        origin: Option<SourceOrigin>,
    ) -> VclTerm {
        let mut tuple_tys = Vec::with_capacity(1 + state_vars.len());
        tuple_tys.push(val_ty);
        for lid in state_vars {
            tuple_tys.push(var_map[lid].1.clone());
        }
        let res_vid = self.alloc_var();
        lets.push(PendingLet {
            var: res_vid,
            ty: VclType::Tuple(tuple_tys),
            val: tuple_term,
            origin: origin.clone(),
        });
        for (idx, &lid) in state_vars.iter().enumerate() {
            let vty = var_map[&lid].1.clone();
            let out_vid = self.alloc_var();
            lets.push(PendingLet {
                var: out_vid,
                ty: vty.clone(),
                val: VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res_vid)),
                    index: 1 + idx,
                    origin: origin.clone(),
                },
                origin: origin.clone(),
            });
            var_map.insert(lid, (out_vid, vty));
        }
        VclTerm::TupleProj {
            tuple: Box::new(VclTerm::var(res_vid)),
            index: 0,
            origin,
        }
    }

    fn lower_container_op(
        &mut self,
        cop: &TypedContainerOp,
        span: Span,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        let origin = span_to_origin(self.sm, span);
        match cop {
            TypedContainerOp::ListLen(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListLen { list: Box::new(l) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListIsEmpty(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let len_term = VclTerm::Container {
                    op: VclContainerOp::ListLen { list: Box::new(l) },
                    origin: origin.clone(),
                };
                Ok((
                    lets,
                    VclTerm::Binary {
                        op: VclBinOp::Eq,
                        lhs: Box::new(len_term),
                        rhs: Box::new(VclTerm::int_lit(0)),
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListGet { list, index } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (il, i) = self.lower_expr_effects(index, var_map, mut_locals, ret_ctx)?;
                lets.extend(il);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListGet {
                            list: Box::new(l),
                            index: Box::new(i),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListContains { list, elem } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (el, e) = self.lower_expr_effects(elem, var_map, mut_locals, ret_ctx)?;
                lets.extend(el);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListContains {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListPush { list, elem } => {
                let (mut lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (el, e) = self.lower_expr_effects(elem, var_map, mut_locals, ret_ctx)?;
                lets.extend(el);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListPush {
                            list: Box::new(l),
                            elem: Box::new(e),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListSumInt(list) => {
                let (lets, l) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::ListSumInt { list: Box::new(l) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListMap { list, param, body } => {
                let (lets, vlist) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (map_def, env_args) =
                    self.lift_closure("map", std::slice::from_ref(param), body, var_map, span)?;
                Ok((
                    lets,
                    VclTerm::ListMap {
                        list: Box::new(vlist),
                        map_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListFilter { list, param, body } => {
                let (lets, vlist) = self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (pred_def, env_args) =
                    self.lift_closure("filter", std::slice::from_ref(param), body, var_map, span)?;
                Ok((
                    lets,
                    VclTerm::ListFilter {
                        list: Box::new(vlist),
                        pred_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                let (mut lets, vlist) =
                    self.lower_expr_effects(list, var_map, mut_locals, ret_ctx)?;
                let (il, vinit) = self.lower_expr_effects(init, var_map, mut_locals, ret_ctx)?;
                lets.extend(il);
                let (step_def, env_args) = self.lift_closure(
                    "fold",
                    &[acc_param.clone(), elem_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok((
                    lets,
                    VclTerm::ListFold {
                        coll: Box::new(vlist),
                        init: Box::new(vinit),
                        step_def,
                        env_args,
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapLen(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapLen { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapContains { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapGet { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapGet {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                let (vl, v) = self.lower_expr_effects(val, var_map, mut_locals, ret_ctx)?;
                lets.extend(vl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(m),
                            key: Box::new(k),
                            val: Box::new(v),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapRemove { map, key } => {
                let (mut lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (kl, k) = self.lower_expr_effects(key, var_map, mut_locals, ret_ctx)?;
                lets.extend(kl);
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapRemove {
                            map: Box::new(m),
                            key: Box::new(k),
                        },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapKeys(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapKeys { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapValues(map) => {
                let (lets, m) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                Ok((
                    lets,
                    VclTerm::Container {
                        op: VclContainerOp::MapValues { map: Box::new(m) },
                        origin,
                    },
                ))
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                let (lets, vmap) = self.lower_expr_effects(map, var_map, mut_locals, ret_ctx)?;
                let (map_def, env_args) = self.lift_closure(
                    "map_values",
                    &[key_param.clone(), val_param.clone()],
                    body,
                    var_map,
                    span,
                )?;
                Ok((
                    lets,
                    VclTerm::MapMapValues {
                        map: Box::new(vmap),
                        map_def,
                        env_args,
                        origin,
                    },
                ))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_quantifier(
        &mut self,
        kind: QuantifierKind,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        coll: &SirExpr,
        body: &SirExpr,
        span: Span,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
    ) -> Result<(Vec<PendingLet>, VclTerm), LowerError> {
        let origin = span_to_origin(self.sm, span);
        let (lets, vcoll) = self.lower_expr_effects(coll, var_map, mut_locals, ret_ctx)?;

        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_locals = BTreeSet::new();
        collect_free_in_expr(body, &pat_bound, &[], &mut free_locals);

        let mut env_args = Vec::with_capacity(free_locals.len());
        let mut vcl_params = Vec::with_capacity(free_locals.len() + 2);
        let mut inner_map = BTreeMap::new();

        for lid in free_locals {
            let (outer_vid, vty) = var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: origin.clone(),
            });
            let cap_vid = self.alloc_var();
            inner_map.insert(lid, (cap_vid, vty.clone()));
            vcl_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let acc_vid = self.alloc_var();
        let elem_vid = self.alloc_var();
        let vcl_elem_ty = lower_val_type(elem_ty);
        vcl_params.push((acc_vid, "acc".to_string(), VclType::Bool));
        vcl_params.push((elem_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut inner_map);
        let empty_muts = BTreeSet::new();
        let (p_lets, p_term) = self.lower_expr_effects(body, &mut inner_map, &empty_muts, None)?;
        let vpred = wrap_lets(p_lets, p_term);
        let unpacked_pred = VclTerm::Match {
            scrutinee: Box::new(VclTerm::var(elem_vid)),
            arms: vec![VclMatchArm {
                pattern: vpat,
                guard: None,
                body: vpred,
            }],
            origin: origin.clone(),
        };

        let (init_bool, step_body) = match kind {
            QuantifierKind::Forall => (
                true,
                VclTerm::and_short_circuit(VclTerm::var(acc_vid), unpacked_pred, origin.clone()),
            ),
            QuantifierKind::Exists => (
                false,
                VclTerm::or_short_circuit(VclTerm::var(acc_vid), unpacked_pred, origin.clone()),
            ),
        };

        let step_def = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: step_def,
            name: format!("lifted$quant${}", step_def.0),
            version: None,
            params: vcl_params,
            ret_ty: VclType::Bool,
            requires: None,
            body: step_body,
            origin: origin.clone(),
        });

        Ok((
            lets,
            VclTerm::ListFold {
                coll: Box::new(vcoll),
                init: Box::new(VclTerm::bool_lit(init_bool)),
                step_def,
                env_args,
                origin,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_block(
        &mut self,
        stmts: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: Option<&FnReturnCtx>,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        let Some((first, rest)) = stmts.split_first() else {
            let origin = span_to_origin(self.sm, block_span);
            return match mode {
                BlockMode::FnTail => {
                    let rc = ret_ctx.expect("FnTail requires FnReturnCtx");
                    match tail {
                        Some(t) => self.lower_expr_fn_tail(t, var_map, mut_locals, rc),
                        None => Ok(pack_return_value(
                            VclTerm::Lit {
                                value: VclValue::Unit,
                                origin: origin.clone(),
                            },
                            var_map,
                            Some(rc),
                            origin,
                        )),
                    }
                }
                BlockMode::Value => match tail {
                    Some(t) => {
                        let mut m = var_map.clone();
                        let (lets, term) =
                            self.lower_expr_effects(t, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(lets, term))
                    }
                    None => Ok(VclTerm::Lit {
                        value: VclValue::Unit,
                        origin,
                    }),
                },
                BlockMode::ValueExport(export_vars) => match tail {
                    Some(t) => {
                        let mut m = var_map.clone();
                        let (lets, term) =
                            self.lower_expr_effects(t, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(
                            lets,
                            pack_value_and_vars(term, export_vars, &m, origin),
                        ))
                    }
                    None => Ok(pack_value_and_vars(
                        VclTerm::Lit {
                            value: VclValue::Unit,
                            origin: origin.clone(),
                        },
                        export_vars,
                        var_map,
                        origin,
                    )),
                },
            };
        };

        match first {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                span,
                ..
            } => {
                if value.diverges {
                    return if let Some(rc) = ret_ctx {
                        self.lower_expr_fn_tail(value, var_map, mut_locals, rc)
                    } else {
                        let mut m = var_map.clone();
                        let (lets, t) =
                            self.lower_expr_effects(value, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(lets, t))
                    };
                }
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, ret_ctx)?;
                let vid = self.alloc_var();
                let vty = lower_val_type(ty);
                inner_map.insert(*id, (vid, vty.clone()));
                let mut inner_muts = mut_locals.clone();
                if *mutable {
                    inner_muts.insert(*id);
                }
                let body_term = self.lower_block(
                    rest,
                    tail,
                    block_span,
                    &inner_map,
                    &inner_muts,
                    ret_ctx,
                    mode,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(body_term),
                        origin: span_to_origin(self.sm, *span),
                    },
                ))
            }
            TypedStmt::Assign {
                id, value, span, ..
            } => {
                if value.diverges {
                    return if let Some(rc) = ret_ctx {
                        self.lower_expr_fn_tail(value, var_map, mut_locals, rc)
                    } else {
                        let mut m = var_map.clone();
                        let (lets, t) =
                            self.lower_expr_effects(value, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(lets, t))
                    };
                }
                let (_, vty) = var_map[id].clone();
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, ret_ctx)?;
                let vid = self.alloc_var();
                inner_map.insert(*id, (vid, vty.clone()));
                let body_term = self.lower_block(
                    rest, tail, block_span, &inner_map, mut_locals, ret_ctx, mode,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(body_term),
                        origin: span_to_origin(self.sm, *span),
                    },
                ))
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                span,
            } => {
                let Some(rc) = ret_ctx else {
                    return Err(LowerError::UnsupportedImperativeControlFlow {
                        reason: "`for` loop is only supported inside a function body".to_string(),
                        span: *span,
                    });
                };
                self.lower_for_stmt(
                    pattern, elem_ty, iter, body, *span, rest, tail, block_span, var_map,
                    mut_locals, rc, mode,
                )
            }
            TypedStmt::Expr { expr: e, span } => {
                if e.diverges {
                    return if let Some(rc) = ret_ctx {
                        self.lower_expr_fn_tail(e, var_map, mut_locals, rc)
                    } else {
                        let mut m = var_map.clone();
                        let (lets, t) = self.lower_expr_effects(e, &mut m, mut_locals, ret_ctx)?;
                        Ok(wrap_lets(lets, t))
                    };
                }
                if let TypedExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } = &e.kind
                    && then_branch.diverges
                    && else_branch.is_none()
                    && let Some(rc) = ret_ctx
                {
                    let mut cond_map = var_map.clone();
                    let (c_lets, c_term) =
                        self.lower_expr_effects(cond, &mut cond_map, mut_locals, Some(rc))?;
                    let t_term = self.lower_expr_fn_tail(then_branch, &cond_map, mut_locals, rc)?;
                    let cont_term = self.lower_block(
                        rest,
                        tail,
                        block_span,
                        &cond_map,
                        mut_locals,
                        Some(rc),
                        mode,
                    )?;
                    return Ok(wrap_lets(
                        c_lets,
                        VclTerm::If {
                            cond: Box::new(c_term),
                            then_branch: Box::new(t_term),
                            else_branch: Box::new(cont_term),
                            origin: span_to_origin(self.sm, *span),
                        },
                    ));
                }

                // Handle statement `if`, `match`, or `block` that mutates outer `let mut`/`inout` locals or early-returns!
                if matches!(
                    e.kind,
                    TypedExprKind::If { .. }
                        | TypedExprKind::Match { .. }
                        | TypedExprKind::Block { .. }
                ) && let Some(rc) = ret_ctx
                    && matches!(mode, BlockMode::FnTail)
                {
                    return self.lower_branching_stmt_via_step(
                        e, *span, rest, tail, block_span, var_map, mut_locals, rc, mode,
                    );
                }

                let mut local_map = var_map.clone();
                let (e_lets, e_term) =
                    self.lower_expr_effects(e, &mut local_map, mut_locals, ret_ctx)?;
                let cont = self.lower_block(
                    rest, tail, block_span, &local_map, mut_locals, ret_ctx, mode,
                )?;
                if let Some(ty) = &e.ty {
                    let dummy = self.alloc_var();
                    Ok(wrap_lets(
                        e_lets,
                        VclTerm::Let {
                            var: dummy,
                            ty: lower_val_type(ty),
                            val: Box::new(e_term),
                            body: Box::new(cont),
                            origin: span_to_origin(self.sm, *span),
                        },
                    ))
                } else {
                    Ok(wrap_lets(e_lets, cont))
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_to_fold_until(
        &mut self,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        iter: &SirExpr,
        loop_body: &[TypedStmt],
        loop_span: Span,
        var_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
    ) -> Result<LoweredFor, LowerError> {
        let origin = span_to_origin(self.sm, loop_span);
        let (iter_lets, viter) =
            self.lower_expr_effects(iter, var_map, mut_locals, Some(ret_ctx))?;

        // Determine outer mutable variables assigned inside `loop_body`, sorted by `LocalId`.
        let mut assigned_set = BTreeSet::new();
        collect_assigned_locals_stmts(loop_body, mut_locals, &mut assigned_set);
        let state_vars: Vec<LocalId> = assigned_set.into_iter().collect();
        let state_ty = make_state_type(&state_vars, var_map);
        let init_term = pack_state_term(&state_vars, var_map, origin.clone());

        // Determine read-only captured outer variables (excluding `pattern` bindings and `state_vars`),
        // including any `inout` parameters implicitly read by `return` statements inside `loop_body`.
        let mut pat_bound = BTreeSet::new();
        collect_pattern_locals(pattern, &mut pat_bound);
        let mut free_in_loop = BTreeSet::new();
        collect_free_in_stmts(
            loop_body,
            &pat_bound,
            &ret_ctx.inout_pack_locals,
            &mut free_in_loop,
        );
        for sv in &state_vars {
            free_in_loop.remove(sv);
        }

        let mut env_args = Vec::with_capacity(free_in_loop.len());
        let mut step_params = Vec::with_capacity(free_in_loop.len() + 2);
        let mut step_var_map = BTreeMap::new();

        for lid in free_in_loop {
            let (outer_vid, vty) = var_map[&lid].clone();
            env_args.push(VclTerm::Var {
                id: outer_vid,
                origin: origin.clone(),
            });
            let cap_vid = self.alloc_var();
            step_var_map.insert(lid, (cap_vid, vty.clone()));
            step_params.push((cap_vid, format!("cap${}", lid.0), vty));
        }

        let state_param_vid = self.alloc_var();
        let elem_param_vid = self.alloc_var();
        let vcl_elem_ty = lower_val_type(elem_ty);
        step_params.push((state_param_vid, "state".to_string(), state_ty.clone()));
        step_params.push((elem_param_vid, "elem".to_string(), vcl_elem_ty));

        let vpat = self.lower_pattern(pattern, &mut step_var_map);
        let inner_muts: BTreeSet<LocalId> = state_vars.iter().copied().collect();

        // Unpack `state_param_vid` into `step_var_map` for `state_vars`, then lower `loop_body` in Step mode.
        let step_body_inner = self.with_unpacked_state(
            state_param_vid,
            &state_vars,
            var_map,
            &mut step_var_map,
            origin.clone(),
            |this, smap| {
                this.lower_stmts_in_step_mode(
                    loop_body,
                    smap,
                    &inner_muts,
                    &state_vars,
                    &state_ty,
                    ret_ctx,
                    loop_span,
                )
            },
        )?;

        let step_body = VclTerm::Match {
            scrutinee: Box::new(VclTerm::var(elem_param_vid)),
            arms: vec![VclMatchArm {
                pattern: vpat,
                guard: None,
                body: step_body_inner,
            }],
            origin: origin.clone(),
        };

        let step_def_id = self.alloc_def();
        self.lifted_defs.push(VclDef {
            id: step_def_id,
            name: format!("lifted$for_step${}", step_def_id.0),
            version: None,
            params: step_params,
            ret_ty: VclType::Step {
                ret_ty: Box::new(ret_ctx.vcl_ret_ty.clone()),
                state_ty: Box::new(state_ty),
            },
            requires: None,
            body: step_body,
            origin: origin.clone(),
        });

        let fold_term = VclTerm::FoldUntil {
            coll: Box::new(viter),
            init: Box::new(init_term),
            step_def: step_def_id,
            env_args,
            origin,
        };

        Ok(LoweredFor {
            iter_lets,
            fold_term,
            state_vars,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_stmt(
        &mut self,
        pattern: &TypedPattern,
        elem_ty: &ValType,
        iter: &SirExpr,
        loop_body: &[TypedStmt],
        loop_span: Span,
        rest: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, loop_span);
        let mut local_map = var_map.clone();
        let lowered = self.lower_for_to_fold_until(
            pattern,
            elem_ty,
            iter,
            loop_body,
            loop_span,
            &mut local_map,
            mut_locals,
            ret_ctx,
        )?;

        let ret_var = self.alloc_var();
        let out_state_var = self.alloc_var();
        let mut cont_map = local_map.clone();
        let cont_term = self.with_unpacked_state(
            out_state_var,
            &lowered.state_vars,
            &local_map,
            &mut cont_map,
            origin.clone(),
            |this, cmap| {
                this.lower_block(
                    rest,
                    tail,
                    block_span,
                    cmap,
                    mut_locals,
                    Some(ret_ctx),
                    mode,
                )
            },
        )?;

        Ok(wrap_lets(
            lowered.iter_lets,
            VclTerm::Match {
                scrutinee: Box::new(lowered.fold_term),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_var))),
                        guard: None,
                        body: VclTerm::var(ret_var),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                            out_state_var,
                        ))),
                        guard: None,
                        body: cont_term,
                    },
                ],
                origin,
            },
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_branching_stmt_via_step(
        &mut self,
        stmt_expr: &SirExpr,
        stmt_span: Span,
        rest: &[TypedStmt],
        tail: Option<&SirExpr>,
        block_span: Span,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        ret_ctx: &FnReturnCtx,
        mode: BlockMode<'_>,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, stmt_span);
        let single = [TypedStmt::Expr {
            expr: stmt_expr.clone(),
            span: stmt_span,
        }];
        let mut assigned_set = BTreeSet::new();
        collect_assigned_locals_stmts(&single, mut_locals, &mut assigned_set);
        let state_vars: Vec<LocalId> = assigned_set.into_iter().collect();
        let state_ty = make_state_type(&state_vars, var_map);

        let step_term = self.lower_stmts_in_step_mode(
            &single,
            var_map,
            mut_locals,
            &state_vars,
            &state_ty,
            ret_ctx,
            stmt_span,
        )?;

        let ret_var = self.alloc_var();
        let next_state_var = self.alloc_var();
        let mut cont_map = var_map.clone();
        let cont_term = self.with_unpacked_state(
            next_state_var,
            &state_vars,
            var_map,
            &mut cont_map,
            origin.clone(),
            |this, cmap| {
                this.lower_block(
                    rest,
                    tail,
                    block_span,
                    cmap,
                    mut_locals,
                    Some(ret_ctx),
                    mode,
                )
            },
        )?;

        Ok(VclTerm::Match {
            scrutinee: Box::new(step_term),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_var))),
                    guard: None,
                    body: VclTerm::var(ret_var),
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(next_state_var))),
                    guard: None,
                    body: cont_term,
                },
            ],
            origin,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_stmts_in_step_mode(
        &mut self,
        stmts: &[TypedStmt],
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        state_vars: &[LocalId],
        state_ty: &VclType,
        ret_ctx: &FnReturnCtx,
        span: Span,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, span);
        let Some((first, rest)) = stmts.split_first() else {
            let packed = pack_state_term(state_vars, var_map, origin.clone());
            return Ok(VclTerm::StepContinue {
                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                state_ty: state_ty.clone(),
                state: Box::new(packed),
                origin,
            });
        };

        match first {
            TypedStmt::Let {
                id,
                mutable,
                ty,
                value,
                span: sspan,
                ..
            } => {
                if value.diverges {
                    return self.lower_expr_in_step_mode(
                        value, var_map, mut_locals, state_vars, state_ty, ret_ctx,
                    );
                }
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, Some(ret_ctx))?;
                let vid = self.alloc_var();
                let vty = lower_val_type(ty);
                inner_map.insert(*id, (vid, vty.clone()));
                let mut inner_muts = mut_locals.clone();
                if *mutable {
                    inner_muts.insert(*id);
                }
                let cont = self.lower_stmts_in_step_mode(
                    rest,
                    &inner_map,
                    &inner_muts,
                    state_vars,
                    state_ty,
                    ret_ctx,
                    span,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(self.sm, *sspan),
                    },
                ))
            }
            TypedStmt::Assign {
                id,
                value,
                span: sspan,
                ..
            } => {
                if value.diverges {
                    return self.lower_expr_in_step_mode(
                        value, var_map, mut_locals, state_vars, state_ty, ret_ctx,
                    );
                }
                let (_, vty) = var_map[id].clone();
                let mut inner_map = var_map.clone();
                let (val_lets, val_term) =
                    self.lower_expr_effects(value, &mut inner_map, mut_locals, Some(ret_ctx))?;
                let vid = self.alloc_var();
                inner_map.insert(*id, (vid, vty.clone()));
                let cont = self.lower_stmts_in_step_mode(
                    rest, &inner_map, mut_locals, state_vars, state_ty, ret_ctx, span,
                )?;
                Ok(wrap_lets(
                    val_lets,
                    VclTerm::Let {
                        var: vid,
                        ty: vty,
                        val: Box::new(val_term),
                        body: Box::new(cont),
                        origin: span_to_origin(self.sm, *sspan),
                    },
                ))
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body: inner_body,
                span: fspan,
            } => {
                let f_origin = span_to_origin(self.sm, *fspan);
                let mut local_map = var_map.clone();
                let lowered = self.lower_for_to_fold_until(
                    pattern,
                    elem_ty,
                    iter,
                    inner_body,
                    *fspan,
                    &mut local_map,
                    mut_locals,
                    ret_ctx,
                )?;

                let r_vid = self.alloc_var();
                let out_s_vid = self.alloc_var();
                let mut cont_map = local_map.clone();
                let cont = self.with_unpacked_state(
                    out_s_vid,
                    &lowered.state_vars,
                    &local_map,
                    &mut cont_map,
                    f_origin.clone(),
                    |this, cmap| {
                        this.lower_stmts_in_step_mode(
                            rest, cmap, mut_locals, state_vars, state_ty, ret_ctx, span,
                        )
                    },
                )?;
                Ok(wrap_lets(
                    lowered.iter_lets,
                    VclTerm::Match {
                        scrutinee: Box::new(lowered.fold_term),
                        arms: vec![
                            VclMatchArm {
                                pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_vid))),
                                guard: None,
                                body: VclTerm::StepReturn {
                                    ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                    state_ty: state_ty.clone(),
                                    value: Box::new(VclTerm::var(r_vid)),
                                    origin: f_origin.clone(),
                                },
                            },
                            VclMatchArm {
                                pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(
                                    out_s_vid,
                                ))),
                                guard: None,
                                body: cont,
                            },
                        ],
                        origin: f_origin,
                    },
                ))
            }
            TypedStmt::Expr {
                expr: e,
                span: espan,
            } => {
                // Include any inner `let mut` locals mutated by `e` if `rest` will execute afterwards.
                let mut extra_vars = Vec::new();
                if !rest.is_empty() {
                    let mut e_assigned = BTreeSet::new();
                    collect_assigned_locals_expr(e, mut_locals, &mut e_assigned);
                    for lid in e_assigned {
                        if !state_vars.contains(&lid) {
                            extra_vars.push(lid);
                        }
                    }
                }
                let (sub_state_vars, sub_state_ty) = if extra_vars.is_empty() {
                    (state_vars.to_vec(), state_ty.clone())
                } else {
                    let mut merged = state_vars.to_vec();
                    merged.extend(extra_vars);
                    let merged_ty = make_state_type(&merged, var_map);
                    (merged, merged_ty)
                };

                let step_one = self.lower_expr_in_step_mode(
                    e,
                    var_map,
                    mut_locals,
                    &sub_state_vars,
                    &sub_state_ty,
                    ret_ctx,
                )?;
                if rest.is_empty() {
                    return Ok(step_one);
                }
                let r_vid = self.alloc_var();
                let s_vid = self.alloc_var();
                let mut cont_map = var_map.clone();
                let e_origin = span_to_origin(self.sm, *espan);
                let cont = self.with_unpacked_state(
                    s_vid,
                    &sub_state_vars,
                    var_map,
                    &mut cont_map,
                    e_origin.clone(),
                    |this, cmap| {
                        this.lower_stmts_in_step_mode(
                            rest, cmap, mut_locals, state_vars, state_ty, ret_ctx, span,
                        )
                    },
                )?;
                Ok(VclTerm::Match {
                    scrutinee: Box::new(step_one),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_vid))),
                            guard: None,
                            body: VclTerm::StepReturn {
                                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                state_ty: state_ty.clone(),
                                value: Box::new(VclTerm::var(r_vid)),
                                origin: e_origin.clone(),
                            },
                        },
                        VclMatchArm {
                            pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(s_vid))),
                            guard: None,
                            body: cont,
                        },
                    ],
                    origin: e_origin,
                })
            }
        }
    }

    fn lower_expr_in_step_mode(
        &mut self,
        expr: &SirExpr,
        var_map: &BTreeMap<LocalId, (VarId, VclType)>,
        mut_locals: &BTreeSet<LocalId>,
        state_vars: &[LocalId],
        state_ty: &VclType,
        ret_ctx: &FnReturnCtx,
    ) -> Result<VclTerm, LowerError> {
        let origin = span_to_origin(self.sm, expr.span);
        match &expr.kind {
            TypedExprKind::Return { value } => {
                if self.fault == LowerFault::DropLoopEarlyReturn {
                    let packed = pack_state_term(state_vars, var_map, origin.clone());
                    return Ok(VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin,
                    });
                }
                let mut local_map = var_map.clone();
                let (lets, rv) =
                    self.lower_expr_effects(value, &mut local_map, mut_locals, Some(ret_ctx))?;
                let packed_ret = pack_return_value(rv, &local_map, Some(ret_ctx), origin.clone());
                Ok(wrap_lets(
                    lets,
                    VclTerm::StepReturn {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        value: Box::new(packed_ret),
                        origin,
                    },
                ))
            }
            TypedExprKind::Block { stmts, tail } => {
                let mut all_stmts = stmts.clone();
                if let Some(t) = tail {
                    all_stmts.push(TypedStmt::Expr {
                        expr: (**t).clone(),
                        span: t.span,
                    });
                }
                self.lower_stmts_in_step_mode(
                    &all_stmts, var_map, mut_locals, state_vars, state_ty, ret_ctx, expr.span,
                )
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut cond_map = var_map.clone();
                let (c_lets, vc) =
                    self.lower_expr_effects(cond, &mut cond_map, mut_locals, Some(ret_ctx))?;
                let vt = self.lower_expr_in_step_mode(
                    then_branch,
                    &cond_map,
                    mut_locals,
                    state_vars,
                    state_ty,
                    ret_ctx,
                )?;
                let ve = if let Some(eb) = else_branch {
                    self.lower_expr_in_step_mode(
                        eb, &cond_map, mut_locals, state_vars, state_ty, ret_ctx,
                    )?
                } else {
                    let packed = pack_state_term(state_vars, &cond_map, origin.clone());
                    VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin: origin.clone(),
                    }
                };
                Ok(wrap_lets(
                    c_lets,
                    VclTerm::If {
                        cond: Box::new(vc),
                        then_branch: Box::new(vt),
                        else_branch: Box::new(ve),
                        origin,
                    },
                ))
            }
            TypedExprKind::Match { scrutinee, arms } => {
                let mut s_map = var_map.clone();
                let (s_lets, vs) =
                    self.lower_expr_effects(scrutinee, &mut s_map, mut_locals, Some(ret_ctx))?;
                let mut varms = Vec::with_capacity(arms.len());
                for TypedMatchArm {
                    pattern,
                    guard,
                    body,
                    ..
                } in arms
                {
                    let mut arm_map = s_map.clone();
                    let vpat = self.lower_pattern(pattern, &mut arm_map);
                    let vguard = match guard {
                        Some(g) => {
                            let mut g_map = arm_map.clone();
                            let (g_lets, g_term) =
                                self.lower_expr_effects(g, &mut g_map, mut_locals, Some(ret_ctx))?;
                            Some(wrap_lets(g_lets, g_term))
                        }
                        None => None,
                    };
                    let vbody = self.lower_expr_in_step_mode(
                        body, &arm_map, mut_locals, state_vars, state_ty, ret_ctx,
                    )?;
                    varms.push(VclMatchArm {
                        pattern: vpat,
                        guard: vguard,
                        body: vbody,
                    });
                }
                Ok(wrap_lets(
                    s_lets,
                    VclTerm::Match {
                        scrutinee: Box::new(vs),
                        arms: varms,
                        origin,
                    },
                ))
            }
            _ => {
                // Evaluate expression (threading any `inout` call mutations into `local_map`), then continue.
                let mut local_map = var_map.clone();
                if let Some(ty) = &expr.ty {
                    let (lets, v) =
                        self.lower_expr_effects(expr, &mut local_map, mut_locals, Some(ret_ctx))?;
                    let dummy = self.alloc_var();
                    let packed = pack_state_term(state_vars, &local_map, origin.clone());
                    Ok(wrap_lets(
                        lets,
                        VclTerm::Let {
                            var: dummy,
                            ty: lower_val_type(ty),
                            val: Box::new(v),
                            body: Box::new(VclTerm::StepContinue {
                                ret_ty: ret_ctx.vcl_ret_ty.clone(),
                                state_ty: state_ty.clone(),
                                state: Box::new(packed),
                                origin: origin.clone(),
                            }),
                            origin,
                        },
                    ))
                } else {
                    let packed = pack_state_term(state_vars, &local_map, origin.clone());
                    Ok(VclTerm::StepContinue {
                        ret_ty: ret_ctx.vcl_ret_ty.clone(),
                        state_ty: state_ty.clone(),
                        state: Box::new(packed),
                        origin,
                    })
                }
            }
        }
    }

    fn with_unpacked_state<F>(
        &mut self,
        state_vid: VarId,
        state_vars: &[LocalId],
        type_source: &BTreeMap<LocalId, (VarId, VclType)>,
        target_map: &mut BTreeMap<LocalId, (VarId, VclType)>,
        origin: Option<SourceOrigin>,
        build_body: F,
    ) -> Result<VclTerm, LowerError>
    where
        F: FnOnce(
            &mut Self,
            &mut BTreeMap<LocalId, (VarId, VclType)>,
        ) -> Result<VclTerm, LowerError>,
    {
        match state_vars.len() {
            0 => build_body(self, target_map),
            1 => {
                let lid = state_vars[0];
                let (_, vty) = type_source[&lid].clone();
                target_map.insert(lid, (state_vid, vty));
                build_body(self, target_map)
            }
            _ => {
                let mut bindings = Vec::with_capacity(state_vars.len());
                for (idx, &lid) in state_vars.iter().enumerate() {
                    let (_, vty) = type_source[&lid].clone();
                    let fvid = self.alloc_var();
                    target_map.insert(lid, (fvid, vty.clone()));
                    bindings.push((fvid, vty, idx));
                }
                let mut acc = build_body(self, target_map)?;
                for (fvid, vty, idx) in bindings.into_iter().rev() {
                    acc = VclTerm::Let {
                        var: fvid,
                        ty: vty,
                        val: Box::new(VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::var(state_vid)),
                            index: idx,
                            origin: origin.clone(),
                        }),
                        body: Box::new(acc),
                        origin: origin.clone(),
                    };
                }
                Ok(acc)
            }
        }
    }
}

fn conjoin_terms(conds: Vec<VclTerm>, origin: Option<SourceOrigin>) -> VclTerm {
    let mut iter = conds.into_iter().rev();
    let Some(mut acc) = iter.next() else {
        return VclTerm::Lit {
            value: VclValue::Bool(true),
            origin,
        };
    };
    for c in iter {
        acc = VclTerm::and_short_circuit(c, acc, origin.clone());
    }
    acc
}

fn pack_return_value(
    ret_term: VclTerm,
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    ret_ctx: Option<&FnReturnCtx>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    let Some(rc) = ret_ctx else {
        return ret_term;
    };
    if rc.inout_pack_locals.is_empty() {
        return ret_term;
    }
    pack_value_and_vars(ret_term, &rc.inout_pack_locals, var_map, origin)
}

fn pack_value_and_vars(
    val_term: VclTerm,
    vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    let mut items = Vec::with_capacity(1 + vars.len());
    items.push(val_term);
    for lid in vars {
        let (vid, _) = var_map[lid];
        items.push(VclTerm::Var {
            id: vid,
            origin: origin.clone(),
        });
    }
    VclTerm::TupleLit { items, origin }
}

fn make_state_type(
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
) -> VclType {
    match state_vars.len() {
        0 => VclType::Unit,
        1 => var_map[&state_vars[0]].1.clone(),
        _ => VclType::Tuple(
            state_vars
                .iter()
                .map(|lid| var_map[lid].1.clone())
                .collect(),
        ),
    }
}

fn pack_state_term(
    state_vars: &[LocalId],
    var_map: &BTreeMap<LocalId, (VarId, VclType)>,
    origin: Option<SourceOrigin>,
) -> VclTerm {
    match state_vars.len() {
        0 => VclTerm::Lit {
            value: VclValue::Unit,
            origin,
        },
        1 => VclTerm::Var {
            id: var_map[&state_vars[0]].0,
            origin,
        },
        _ => VclTerm::TupleLit {
            items: state_vars
                .iter()
                .map(|lid| VclTerm::Var {
                    id: var_map[lid].0,
                    origin: origin.clone(),
                })
                .collect(),
            origin,
        },
    }
}

fn collect_pattern_locals(pat: &TypedPattern, out: &mut BTreeSet<LocalId>) {
    match pat {
        TypedPattern::Wildcard(_)
        | TypedPattern::BoolLit(_, _)
        | TypedPattern::IntLit(_, _)
        | TypedPattern::U64Lit(_, _)
        | TypedPattern::OptionNone(_) => {}
        TypedPattern::Bind { id, .. } => {
            out.insert(*id);
        }
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_locals(p, out);
            }
        }
        TypedPattern::OptionSome(p, _) => collect_pattern_locals(p, out),
        TypedPattern::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_pattern_locals(p, out);
            }
        }
    }
}

fn collect_assigned_locals_stmts(
    stmts: &[TypedStmt],
    candidate_muts: &BTreeSet<LocalId>,
    out: &mut BTreeSet<LocalId>,
) {
    for s in stmts {
        match s {
            TypedStmt::Let { value, .. } => {
                collect_assigned_locals_expr(value, candidate_muts, out)
            }
            TypedStmt::Assign { id, value, .. } => {
                if candidate_muts.contains(id) {
                    out.insert(*id);
                }
                collect_assigned_locals_expr(value, candidate_muts, out);
            }
            TypedStmt::For { iter, body, .. } => {
                collect_assigned_locals_expr(iter, candidate_muts, out);
                collect_assigned_locals_stmts(body, candidate_muts, out);
            }
            TypedStmt::Expr { expr: e, .. } => collect_assigned_locals_expr(e, candidate_muts, out),
        }
    }
}

fn collect_assigned_locals_expr(
    expr: &SirExpr,
    candidate_muts: &BTreeSet<LocalId>,
    out: &mut BTreeSet<LocalId>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_assigned_locals_expr(x, candidate_muts, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_assigned_locals_expr(k, candidate_muts, out);
                collect_assigned_locals_expr(v, candidate_muts, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            collect_assigned_locals_expr(inner, candidate_muts, out);
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_assigned_locals_expr(p, candidate_muts, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_assigned_locals_expr(lhs, candidate_muts, out);
            collect_assigned_locals_expr(rhs, candidate_muts, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_assigned_locals_expr(cond, candidate_muts, out);
            collect_assigned_locals_expr(then_branch, candidate_muts, out);
            if let Some(eb) = else_branch {
                collect_assigned_locals_expr(eb, candidate_muts, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_assigned_locals_expr(scrutinee, candidate_muts, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_assigned_locals_expr(g, candidate_muts, out);
                }
                collect_assigned_locals_expr(&a.body, candidate_muts, out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                if a.is_inout
                    && let TypedExprKind::Local { id, .. } = &a.expr.kind
                    && candidate_muts.contains(id)
                {
                    out.insert(*id);
                }
                collect_assigned_locals_expr(&a.expr, candidate_muts, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => {
                collect_assigned_locals_expr(a, candidate_muts, out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_assigned_locals_expr(a, candidate_muts, out);
                collect_assigned_locals_expr(b, candidate_muts, out);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                collect_assigned_locals_expr(map, candidate_muts, out);
                collect_assigned_locals_expr(key, candidate_muts, out);
                collect_assigned_locals_expr(val, candidate_muts, out);
            }
            TypedContainerOp::ListMap { list, .. } | TypedContainerOp::ListFilter { list, .. } => {
                collect_assigned_locals_expr(list, candidate_muts, out);
            }
            TypedContainerOp::ListFold { list, init, .. } => {
                collect_assigned_locals_expr(list, candidate_muts, out);
                collect_assigned_locals_expr(init, candidate_muts, out);
            }
            TypedContainerOp::MapMapValues { map, .. } => {
                collect_assigned_locals_expr(map, candidate_muts, out);
            }
        },
        TypedExprKind::Quantifier { coll, .. } => {
            collect_assigned_locals_expr(coll, candidate_muts, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_assigned_locals_stmts(stmts, candidate_muts, out);
            if let Some(t) = tail {
                collect_assigned_locals_expr(t, candidate_muts, out);
            }
        }
    }
}

fn collect_free_in_expr(
    expr: &SirExpr,
    bound: &BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::Local { id, .. } => {
            if !bound.contains(id) {
                free_out.insert(*id);
            }
        }
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_free_in_expr(x, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_free_in_expr(k, bound, inout_pack_locals, free_out);
                collect_free_in_expr(v, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. } => {
            collect_free_in_expr(inner, bound, inout_pack_locals, free_out);
        }
        TypedExprKind::Return { value: inner } => {
            collect_free_in_expr(inner, bound, inout_pack_locals, free_out);
            for lid in inout_pack_locals {
                if !bound.contains(lid) {
                    free_out.insert(*lid);
                }
            }
        }
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_free_in_expr(p, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_free_in_expr(lhs, bound, inout_pack_locals, free_out);
            collect_free_in_expr(rhs, bound, inout_pack_locals, free_out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_in_expr(cond, bound, inout_pack_locals, free_out);
            collect_free_in_expr(then_branch, bound, inout_pack_locals, free_out);
            if let Some(eb) = else_branch {
                collect_free_in_expr(eb, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_free_in_expr(scrutinee, bound, inout_pack_locals, free_out);
            for a in arms {
                let mut arm_bound = bound.clone();
                collect_pattern_locals(&a.pattern, &mut arm_bound);
                if let Some(g) = &a.guard {
                    collect_free_in_expr(g, &arm_bound, inout_pack_locals, free_out);
                }
                collect_free_in_expr(&a.body, &arm_bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::Call { args, .. } => {
            for a in args {
                collect_free_in_expr(&a.expr, bound, inout_pack_locals, free_out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => {
                collect_free_in_expr(a, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_free_in_expr(a, bound, inout_pack_locals, free_out);
                collect_free_in_expr(b, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                collect_free_in_expr(map, bound, inout_pack_locals, free_out);
                collect_free_in_expr(key, bound, inout_pack_locals, free_out);
                collect_free_in_expr(val, bound, inout_pack_locals, free_out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                collect_free_in_expr(list, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                collect_free_in_expr(list, bound, inout_pack_locals, free_out);
                collect_free_in_expr(init, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(acc_param.id);
                inner.insert(elem_param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                collect_free_in_expr(map, bound, inout_pack_locals, free_out);
                let mut inner = bound.clone();
                inner.insert(key_param.id);
                inner.insert(val_param.id);
                collect_free_in_expr(body, &inner, &[], free_out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            coll,
            body,
            ..
        } => {
            collect_free_in_expr(coll, bound, inout_pack_locals, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_expr(body, &inner, &[], free_out);
        }
        TypedExprKind::Block { stmts, tail } => {
            let mut local_bound = bound.clone();
            for s in stmts {
                collect_free_in_stmt(s, &mut local_bound, inout_pack_locals, free_out);
            }
            if let Some(t) = tail {
                collect_free_in_expr(t, &local_bound, inout_pack_locals, free_out);
            }
        }
    }
}

fn collect_free_in_stmts(
    stmts: &[TypedStmt],
    bound: &BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    let mut local_bound = bound.clone();
    for s in stmts {
        collect_free_in_stmt(s, &mut local_bound, inout_pack_locals, free_out);
    }
}

fn collect_free_in_stmt(
    stmt: &TypedStmt,
    bound: &mut BTreeSet<LocalId>,
    inout_pack_locals: &[LocalId],
    free_out: &mut BTreeSet<LocalId>,
) {
    match stmt {
        TypedStmt::Let { id, value, .. } => {
            collect_free_in_expr(value, bound, inout_pack_locals, free_out);
            bound.insert(*id);
        }
        TypedStmt::Assign { id, value, .. } => {
            collect_free_in_expr(value, bound, inout_pack_locals, free_out);
            if !bound.contains(id) {
                free_out.insert(*id);
            }
        }
        TypedStmt::For {
            pattern,
            iter,
            body,
            ..
        } => {
            collect_free_in_expr(iter, bound, inout_pack_locals, free_out);
            let mut inner = bound.clone();
            collect_pattern_locals(pattern, &mut inner);
            collect_free_in_stmts(body, &inner, inout_pack_locals, free_out);
        }
        TypedStmt::Expr { expr: e, .. } => {
            collect_free_in_expr(e, bound, inout_pack_locals, free_out);
        }
    }
}

fn collect_fn_callees(expr: &SirExpr, out: &mut Vec<FnId>) {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => {}
        TypedExprKind::TupleLit(xs)
        | TypedExprKind::ListLit { items: xs, .. }
        | TypedExprKind::StructLit { fields: xs, .. } => {
            for x in xs {
                collect_fn_callees(x, out);
            }
        }
        TypedExprKind::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_fn_callees(k, out);
                collect_fn_callees(v, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::OptionSome { value: inner, .. }
        | TypedExprKind::FieldProj { base: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => collect_fn_callees(inner, out),
        TypedExprKind::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_fn_callees(p, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            collect_fn_callees(lhs, out);
            collect_fn_callees(rhs, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_fn_callees(cond, out);
            collect_fn_callees(then_branch, out);
            if let Some(eb) = else_branch {
                collect_fn_callees(eb, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            collect_fn_callees(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_fn_callees(g, out);
                }
                collect_fn_callees(&a.body, out);
            }
        }
        TypedExprKind::Call { target, args, .. } => {
            if let CallTarget::Function(fid) = target {
                out.push(*fid);
            }
            for a in args {
                collect_fn_callees(&a.expr, out);
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => collect_fn_callees(a, out),
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                collect_fn_callees(a, out);
                collect_fn_callees(b, out);
            }
            TypedContainerOp::MapInsert { map, key, val } => {
                collect_fn_callees(map, out);
                collect_fn_callees(key, out);
                collect_fn_callees(val, out);
            }
            TypedContainerOp::ListMap { list, body, .. }
            | TypedContainerOp::ListFilter { list, body, .. } => {
                collect_fn_callees(list, out);
                collect_fn_callees(body, out);
            }
            TypedContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_fn_callees(list, out);
                collect_fn_callees(init, out);
                collect_fn_callees(body, out);
            }
            TypedContainerOp::MapMapValues { map, body, .. } => {
                collect_fn_callees(map, out);
                collect_fn_callees(body, out);
            }
        },
        TypedExprKind::Quantifier { coll, body, .. } => {
            collect_fn_callees(coll, out);
            collect_fn_callees(body, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            collect_fn_callees_stmts(stmts, out);
            if let Some(t) = tail {
                collect_fn_callees(t, out);
            }
        }
    }
}

fn collect_fn_callees_stmts(stmts: &[TypedStmt], out: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
                collect_fn_callees(value, out);
            }
            TypedStmt::For { iter, body, .. } => {
                collect_fn_callees(iter, out);
                collect_fn_callees_stmts(body, out);
            }
            TypedStmt::Expr { expr: e, .. } => collect_fn_callees(e, out),
        }
    }
}

fn bool_term_to_prop(term: VclTerm) -> VclProp {
    match term {
        VclTerm::Binary {
            op: VclBinOp::Eq,
            lhs,
            rhs,
            ..
        } => VclProp::Eq(*lhs, *rhs),
        other => VclProp::BoolTrue(other),
    }
}

fn span_to_origin(sm: &SourceMap, span: Span) -> Option<SourceOrigin> {
    let file = sm.file(span.file_id)?;
    Some(SourceOrigin {
        file: file.name.clone(),
        start: span.start,
        end: span.end,
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use num_bigint::BigInt;
    use vouch_kernel::{KernelError, VCL_VERSION, admit_env, check_eval_eq, eval_closed};
    use vouch_sir::{compile, compile_single};

    use super::*;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn load_settlement_sources(fast_override: Option<String>) -> Vec<(String, String)> {
        let root = workspace_root();
        let v1 = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
        let fast = fast_override.unwrap_or_else(|| {
            std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap()
        });
        let dec1 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-001.vch"))
            .unwrap();
        let dec2 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-002.vch"))
            .unwrap();
        let dec3 = std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-003.vch"))
            .unwrap();
        vec![
            ("v1.vch".to_string(), v1),
            ("fast.vch".to_string(), fast),
            ("DEC-001.vch".to_string(), dec1),
            ("DEC-002.vch".to_string(), dec2),
            ("DEC-003.vch".to_string(), dec3),
        ]
    }

    #[test]
    fn t14_settle_batch_passes_all_three_decs_in_k1_kernel() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.expect("settlement sources must compile cleanly");
        let target_fn = module.find_function("settle_batch").unwrap();
        assert!(fn_has_inout(target_fn));

        let mut lowered = lower_function_env(&module, &sm, target_fn.id).unwrap();
        assert!(lowered.via_adapter_ok_def.is_some());
        assert!(lowered.via_obs_def.is_some());
        assert!(lowered.via_dec_eval_def.is_some());

        let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);

        for dec_name in ["DEC_001", "DEC_002", "DEC_003"] {
            let dec = module
                .decisions
                .iter()
                .find(|d| d.name == dec_name)
                .unwrap();
            let goal_by_env =
                lower_decision_goal(&module, &sm, target_fn, dec, &mut lowered.env).unwrap();
            let goal_for_env =
                lower_decision_goal_for_env(&module, &sm, target_fn, dec, &mut lowered).unwrap();
            assert_eq!(goal_by_env.target_def, lowered.via_dec_eval_def.unwrap());
            assert_eq!(goal_for_env.target_def, lowered.via_dec_eval_def.unwrap());
            assert_eq!(goal_by_env.goal_id, format!("settle_batch::{dec_name}"));

            let admitted = admit_env(&lowered.env).expect("lowered settle_batch must be admitted");
            let cert = check_eval_eq(&admitted, &goal_by_env, 100_000)
                .unwrap_or_else(|e| panic!("DEC {dec_name} must pass K1 kernel: {e}"));
            assert_eq!(cert.vcl_version, VCL_VERSION);

            match &cert.canonical_value {
                VclValue::Tuple(items) => {
                    assert_eq!(items.len(), 2);
                    assert_eq!(items[0], VclValue::Bool(true));
                    if dec_name == "DEC_003" {
                        assert_eq!(
                            items[1],
                            VclValue::Enum {
                                id: outcome_enum_id,
                                variant_idx: 1,
                                payload: None,
                            }
                        );
                    } else {
                        assert!(matches!(
                            items[1],
                            VclValue::Enum {
                                id,
                                variant_idx: 0,
                                payload: Some(_),
                            } if id == outcome_enum_id
                        ));
                    }
                }
                other => panic!("expected (Bool, Outcome) canonical value, got {other}"),
            }
        }

        // Also exercise the second-loop negative-balance rollback path via `make_closed_via_goal`.
        let admitted = admit_env(&lowered.env).unwrap();
        let transfer_id = StructId(module.find_struct("Transfer").unwrap().id.0);
        let ledger_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(0))),
                (VclValue::U64(2), VclValue::Int(BigInt::from(0))),
            ]),
        };
        let txs_in = VclValue::List {
            elem_ty: VclType::Struct(transfer_id),
            items: vec![VclValue::Struct {
                id: transfer_id,
                fields: vec![
                    VclValue::U64(1),
                    VclValue::U64(2),
                    VclValue::Int(BigInt::from(1)),
                ],
            }],
        };
        let reject_val = VclValue::Enum {
            id: outcome_enum_id,
            variant_idx: 1,
            payload: None,
        };
        let neg_goal = make_closed_via_goal(
            "settle_batch::neg_final_balance".to_string(),
            lowered.via_dec_eval_def.unwrap(),
            target_fn.version.clone(),
            &[ledger_in, txs_in],
            true,
            reject_val,
        );
        let cert = check_eval_eq(&admitted, &neg_goal, 100_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);
    }

    #[test]
    fn t12_settle_batch_no_rollback_fails_dec003_across_all_three_r5_guard_variants() {
        let base_fast =
            std::fs::read_to_string(workspace_root().join("examples/settlement/fast.vch")).unwrap();

        let variants = [
            ("no_guard", "Status::Rejected => Reject,"),
            (
                "weak_guard_nonnegative",
                "Status::Rejected if nonnegative(ledger) => Reject,",
            ),
            (
                "strong_guard_eq_old",
                "Status::Rejected if ledger == old(ledger) => Reject,",
            ),
        ];

        for (label, rejected_arm) in variants {
            // Replace only the `settle_batch_no_rollback` Rejected arm.
            let marker = "pub total fn settle_batch_no_rollback";
            let split_idx = base_fast.find(marker).unwrap();
            let (prefix, suffix) = base_fast.split_at(split_idx);
            let replaced_suffix = suffix.replacen("Status::Rejected => Reject,", rejected_arm, 1);
            let fast_src = format!("{prefix}{replaced_suffix}");

            let sources = load_settlement_sources(Some(fast_src));
            let (sm, res) = compile(&sources);
            let module = res.unwrap_or_else(|d| panic!("variant '{label}' failed compile: {d:?}"));
            let target_fn = module.find_function("settle_batch_no_rollback").unwrap();
            let dec3 = module
                .decisions
                .iter()
                .find(|d| d.name == "DEC_003")
                .unwrap();

            let mut lowered = lower_function_env(&module, &sm, target_fn.id).unwrap();
            let goal3 =
                lower_decision_goal(&module, &sm, target_fn, dec3, &mut lowered.env).unwrap();
            let admitted = admit_env(&lowered.env)
                .unwrap_or_else(|e| panic!("variant '{label}' failed admit: {e}"));

            let err = check_eval_eq(&admitted, &goal3, 100_000).unwrap_err();
            let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);
            let reject_val = VclValue::Enum {
                id: outcome_enum_id,
                variant_idx: 1,
                payload: None,
            };
            match err {
                KernelError::EvalNotEqual {
                    lhs_value,
                    rhs_value,
                    ..
                } => {
                    assert_eq!(
                        *lhs_value,
                        VclValue::Tuple(vec![VclValue::Bool(false), reject_val.clone()]),
                        "variant '{label}' must produce (false, Reject)"
                    );
                    assert_eq!(
                        *rhs_value,
                        VclValue::Tuple(vec![VclValue::Bool(true), reject_val]),
                        "variant '{label}' rhs must be (true, Reject)"
                    );
                }
                other => panic!("variant '{label}': expected EvalNotEqual, got {other:?}"),
            }
        }
    }

    #[test]
    fn t15_fault_injection_makes_no_rollback_falsely_pass_in_vcl() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let target_fn = module.find_function("settle_batch_no_rollback").unwrap();
        let dec3 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_003")
            .unwrap();
        let outcome_enum_id = EnumId(module.find_enum("Outcome").unwrap().id.0);
        let expected_false_pass = VclValue::Tuple(vec![
            VclValue::Bool(true),
            VclValue::Enum {
                id: outcome_enum_id,
                variant_idx: 1,
                payload: None,
            },
        ]);

        for fault in [
            LowerFault::DropViaFramePreserve,
            LowerFault::DropInOutFinalBinding,
        ] {
            let mut lowered =
                lower_function_env_with_fault(&module, &sm, target_fn.id, fault).unwrap();
            let goal3 =
                lower_decision_goal(&module, &sm, target_fn, dec3, &mut lowered.env).unwrap();
            let admitted = admit_env(&lowered.env).unwrap();
            let cert = check_eval_eq(&admitted, &goal3, 100_000)
                .unwrap_or_else(|e| panic!("fault {fault:?} should falsely pass VCL, got {e}"));
            assert_eq!(cert.canonical_value, expected_false_pass);
        }
    }

    #[test]
    fn nested_inout_helper_map_remove_list_push_and_swapped_via_params() {
        let src = r#"
pub type Bag = Map<u64, Int>
pub enum Res { Done(Bag, List<Int>), Aborted }
pub enum Code { Ok, Fail }

contract process(xs: List<Int>, bag: Bag) -> Res

pub total fn push_and_prune(inout m: Bag, inout log: List<Int>, k: u64) -> Int {
    match m.get(k) {
        Some(v) => {
            m.remove(k);
            log.push(v);
            v
        }
        None => {
            log.push(0);
            0
        }
    }
}

pub total fn run_process(inout bag: Bag, xs: List<Int>) -> Code
    implements process(xs, old(bag)) via |c| {
        Code::Ok => Done(bag, xs),
        Code::Fail => Aborted,
    }
{
    let mut log: List<Int> = [];
    for x in xs {
        if x < 0 {
            return Code::Fail;
        }
        let k: u64 = if x == 1 { 1 } else { 2 };
        let removed = push_and_prune(inout bag, inout log, k);
        if removed > 100 {
            bag.set(k, removed);
        }
    }
    if log.len() == xs.len() {
        Code::Ok
    } else {
        Code::Fail
    }
}

pub total fn direct_ops(inout m: Bag, inout log: List<Int>) -> Int {
    let a = push_and_prune(inout m, inout log, 1);
    let b = push_and_prune(inout m, inout log, 2);
    a + b
}
"#;
        let (sm, res) = compile_single("ops.vch", src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Test `direct_ops`: nested `inout` helper call + `MapRemove` + `ListPush`.
        let direct_fn = module.find_function("direct_ops").unwrap();
        let lowered_direct = lower_function_env(&module, &sm, direct_fn.id).unwrap();
        let admitted_direct = admit_env(&lowered_direct.env).unwrap();

        let m_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(10))),
                (VclValue::U64(3), VclValue::Int(BigInt::from(30))),
            ]),
        };
        let log_in = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![],
        };
        let call_term = VclTerm::Call {
            callee: lowered_direct.target_def,
            args: vec![
                VclTerm::Lit {
                    value: m_in,
                    origin: None,
                },
                VclTerm::Lit {
                    value: log_in,
                    origin: None,
                },
            ],
            origin: None,
        };
        let (val, _) = eval_closed(&admitted_direct, &call_term, 50_000).unwrap();
        assert_eq!(
            val,
            VclValue::Tuple(vec![
                VclValue::Int(BigInt::from(10)),
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Int,
                    entries: BTreeMap::from([(VclValue::U64(3), VclValue::Int(BigInt::from(30)))]),
                },
                VclValue::List {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclValue::Int(BigInt::from(10)),
                        VclValue::Int(BigInt::from(0)),
                    ],
                },
            ])
        );

        // 2. Test `run_process`: swapped `contract_param_map` (`process(xs, old(bag))` vs `run_process(inout bag, xs)`),
        //    nested `inout` call inside a `for` loop, `MapRemove`, `ListPush`, and `via` evaluation.
        let run_fn = module.find_function("run_process").unwrap();
        let lowered_run = lower_function_env(&module, &sm, run_fn.id).unwrap();
        let admitted_run = admit_env(&lowered_run.env).unwrap();
        let dec_eval_def = lowered_run.via_dec_eval_def.unwrap();

        let xs_in = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![VclValue::Int(BigInt::from(1))],
        };
        let bag_in = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: BTreeMap::from([
                (VclValue::U64(1), VclValue::Int(BigInt::from(42))),
                (VclValue::U64(9), VclValue::Int(BigInt::from(99))),
            ]),
        };
        let res_enum_id = EnumId(module.find_enum("Res").unwrap().id.0);
        let expected_done = VclValue::Enum {
            id: res_enum_id,
            variant_idx: 0,
            payload: Some(Box::new(VclValue::Tuple(vec![
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Int,
                    entries: BTreeMap::from([(VclValue::U64(9), VclValue::Int(BigInt::from(99)))]),
                },
                xs_in.clone(),
            ]))),
        };
        // Note contract param order is `(xs, bag)`!
        let goal = make_closed_via_goal(
            "run_process::swapped_ok".to_string(),
            dec_eval_def,
            None,
            &[xs_in, bag_in.clone()],
            true,
            expected_done,
        );
        let cert = check_eval_eq(&admitted_run, &goal, 50_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);

        // Now trigger `Code::Fail` AFTER mutating `bag` (first x=1 removes key 1, second x=-1 returns Fail without rollback)
        // -> `adapter_ok` must be `false`!
        let xs_abort = VclValue::List {
            elem_ty: VclType::Int,
            items: vec![
                VclValue::Int(BigInt::from(1)),
                VclValue::Int(BigInt::from(-1)),
            ],
        };
        let expected_aborted = VclValue::Enum {
            id: res_enum_id,
            variant_idx: 1,
            payload: None,
        };
        let abort_goal = make_closed_via_goal(
            "run_process::dirty_abort".to_string(),
            dec_eval_def,
            None,
            &[xs_abort, bag_in],
            true,
            expected_aborted.clone(),
        );
        let err = check_eval_eq(&admitted_run, &abort_goal, 50_000).unwrap_err();
        match err {
            KernelError::EvalNotEqual {
                lhs_value,
                rhs_value,
                ..
            } => {
                assert_eq!(
                    *lhs_value,
                    VclValue::Tuple(vec![VclValue::Bool(false), expected_aborted.clone()])
                );
                assert_eq!(
                    *rhs_value,
                    VclValue::Tuple(vec![VclValue::Bool(true), expected_aborted])
                );
            }
            other => panic!("expected EvalNotEqual on dirty abort, got {other:?}"),
        }
    }

    #[test]
    fn multi_inout_early_return_and_nested_mut_scoping() {
        let src = r#"
pub enum Status { Ok, Err }

pub total fn bump(inout x: Int, delta: Int) -> Bool {
    x = x + delta;
    x > 0
}

pub total fn multi_state(inout a: Int, inout b: Int, xs: List<Int>) -> Status {
    let mut extra = 0;
    for x in xs {
        let mut step_delta = 0;
        if x > 0 {
            step_delta = x;
        }
        a = a + step_delta;
        if x < 0 {
            // `b` is NOT modified in this loop, yet must be packed on early return!
            return Status::Err;
        }
        if bump(inout extra, step_delta) {
            // keep going
        }
    }
    let bonus = {
        let mut tmp = 0;
        if extra > 0 {
            tmp = 1;
        }
        tmp
    };
    b = b + bonus;
    Status::Ok
}

pub total fn tail_inout_call(inout a: Int, delta: Int) -> Bool {
    bump(inout a, delta)
}
"#;
        let (sm, res) = compile_single("multi.vch", src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Normal execution: early return packs mutated `a` and untouched `b`.
        let multi_fn = module.find_function("multi_state").unwrap();
        let lowered = lower_function_env(&module, &sm, multi_fn.id).unwrap();
        let admitted = admit_env(&lowered.env).unwrap();
        let status_enum_id = EnumId(module.find_enum("Status").unwrap().id.0);

        let call_early = VclTerm::Call {
            callee: lowered.target_def,
            args: vec![
                VclTerm::int_lit(10),
                VclTerm::int_lit(5),
                VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![
                        VclTerm::int_lit(3),
                        VclTerm::int_lit(-1),
                        VclTerm::int_lit(9),
                    ],
                    origin: None,
                },
            ],
            origin: None,
        };
        let (v_early, _) = eval_closed(&admitted, &call_early, 50_000).unwrap();
        assert_eq!(
            v_early,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 1,
                    payload: None,
                },
                VclValue::Int(BigInt::from(13)),
                VclValue::Int(BigInt::from(5)),
            ])
        );

        // 2. Normal completion: updates both `a` and `b` via local `let mut` inside loop + value block `if`.
        let call_ok = VclTerm::Call {
            callee: lowered.target_def,
            args: vec![
                VclTerm::int_lit(10),
                VclTerm::int_lit(5),
                VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items: vec![VclTerm::int_lit(3), VclTerm::int_lit(4)],
                    origin: None,
                },
            ],
            origin: None,
        };
        let (v_ok, _) = eval_closed(&admitted, &call_ok, 50_000).unwrap();
        assert_eq!(
            v_ok,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 0,
                    payload: None,
                },
                VclValue::Int(BigInt::from(17)),
                VclValue::Int(BigInt::from(6)),
            ])
        );

        // 3. Under `DropInOutFinalBinding`, early return packs entry `(10, 5)` instead of `(13, 5)`.
        let lowered_fault = lower_function_env_with_fault(
            &module,
            &sm,
            multi_fn.id,
            LowerFault::DropInOutFinalBinding,
        )
        .unwrap();
        let admitted_fault = admit_env(&lowered_fault.env).unwrap();
        let (v_fault, _) = eval_closed(&admitted_fault, &call_early, 50_000).unwrap();
        assert_eq!(
            v_fault,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_enum_id,
                    variant_idx: 1,
                    payload: None,
                },
                VclValue::Int(BigInt::from(10)),
                VclValue::Int(BigInt::from(5)),
            ])
        );

        // 4. Tail `inout` call propagates mutation into returned state tuple.
        let tail_fn = module.find_function("tail_inout_call").unwrap();
        let lowered_tail = lower_function_env(&module, &sm, tail_fn.id).unwrap();
        let admitted_tail = admit_env(&lowered_tail.env).unwrap();
        let call_tail = VclTerm::Call {
            callee: lowered_tail.target_def,
            args: vec![VclTerm::int_lit(4), VclTerm::int_lit(3)],
            origin: None,
        };
        let (v_tail, _) = eval_closed(&admitted_tail, &call_tail, 10_000).unwrap();
        assert_eq!(
            v_tail,
            VclValue::Tuple(vec![VclValue::Bool(true), VclValue::Int(BigInt::from(7))])
        );
    }

    #[test]
    fn s0_pure_settle_model_preserves_non_inout_return_shape() {
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let settle_model = module.find_function("settle_model").unwrap();
        assert!(!fn_has_inout(settle_model));

        let mut lowered = lower_function_env(&module, &sm, settle_model.id).unwrap();
        assert!(lowered.via_adapter_ok_def.is_none());
        assert!(lowered.via_obs_def.is_none());
        assert!(lowered.via_dec_eval_def.is_none());

        let target_def = lowered
            .env
            .defs
            .iter()
            .find(|d| d.id == lowered.target_def)
            .unwrap();
        assert_eq!(
            target_def.ret_ty,
            VclType::Enum(EnumId(module.find_enum("Outcome").unwrap().id.0))
        );

        let dec1 = module
            .decisions
            .iter()
            .find(|d| d.name == "DEC_001")
            .unwrap();
        let goal1 =
            lower_decision_goal(&module, &sm, settle_model, dec1, &mut lowered.env).unwrap();
        assert_eq!(goal1.target_def, lowered.target_def);

        let admitted = admit_env(&lowered.env).unwrap();
        let cert = check_eval_eq(&admitted, &goal1, 100_000).unwrap();
        assert_eq!(cert.vcl_version, VCL_VERSION);
    }

    #[test]
    fn k1_2_stage_c_settlement_obligations_and_single_mutations() {
        use vouch_kernel::{compute_obligation_digest, props_alpha_eq};
        use vouch_sir::compile_single;

        // 1. Settlement v1.vch produces independent `conservation` + `empty_batch` obligations
        //    and reports `swap_neighbors` / `split_two` as unsupported cross-input obligations.
        let sources = load_settlement_sources(None);
        let (sm, res) = compile(&sources);
        let module = res.unwrap();
        let settle_model = module.find_function("settle_model").unwrap();
        let out = lower_function_env_with_obligations(&module, &sm, settle_model.id).unwrap();
        let admitted = admit_env(&out.lowered.env).unwrap();

        let ob_names: Vec<&str> = out
            .obligations
            .iter()
            .map(|o| o.id.law_name.as_str())
            .collect();
        assert_eq!(ob_names, vec!["conservation", "empty_batch"]);
        let unsup_names: Vec<&str> = out
            .unsupported_obligations
            .iter()
            .map(|u| u.law_name.as_str())
            .collect();
        assert_eq!(unsup_names, vec!["swap_neighbors", "split_two"]);

        // Validate every generated obligation in `vouch-kernel` (0-theorem proof module).
        let empty_pm = vouch_kernel::ProofModule {
            module_name: "validate_obs".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };
        vouch_kernel::check_proof_against_obligations(&admitted, &out.obligations, &empty_pm, 1000)
            .expect("generated settlement obligations must pass kernel closed/domain validation");

        // 2. Single-mutation sensitivity + alpha-renaming invariance on a self-contained contract.
        let base_src = r#"
            total fn law_only_bonus(x: Int) -> Int { x + 1 }
            total fn guard_ok(x: Int) -> bool { x >= 0 }

            contract add_c@v1(a: Int, b: Int) -> Int
                requires guard_ok(a)

            law sum_law(a: Int, b: Int) for add_c
                requires b >= 0
            {
                law_only_bonus(add_c(a, b)) == law_only_bonus(a + b)
            }

            total fn add_impl(a: Int, b: Int) -> Int implements add_c {
                a + b
            }

            total fn add_alt(a: Int, b: Int) -> Int implements add_c {
                b + a
            }
        "#;

        let lower_ob = |src: &str, target: &str| {
            let (smap, mres) = compile_single("mut.vch", src);
            let m = mres.expect("source must compile");
            let f = m.find_function(target).expect("target fn");
            let lo = lower_function_env_with_obligations(&m, &smap, f.id).expect("lower");
            let adm = admit_env(&lo.lowered.env).expect("admit");
            assert_eq!(lo.obligations.len(), 1);
            let ob = lo.obligations[0].clone();
            let dig = compute_obligation_digest(&adm, &ob);
            (adm, ob, dig)
        };

        let (_adm_base, ob_base, dig_base) = lower_ob(base_src, "add_impl");

        // Positive alpha-renaming + whitespace/line shift: identical obligation_digest & alpha-eq!
        let alpha_src = r#"
            total fn law_only_bonus(z: Int) -> Int { z + 1 }
            total fn guard_ok(z: Int) -> bool { z >= 0 }

            contract add_c@v1(p: Int, q: Int) -> Int
                requires guard_ok(p)

            // Extra comment shifting source line numbers
            law sum_law(u: Int, v: Int) for add_c
                requires v >= 0
            {
                law_only_bonus(add_c(u, v)) == law_only_bonus(u + v)
            }

            total fn add_impl(x: Int, y: Int) -> Int implements add_c {
                x + y
            }

            total fn add_alt(a: Int, b: Int) -> Int implements add_c {
                b + a
            }
        "#;
        let (_adm_alpha, ob_alpha, dig_alpha) = lower_ob(alpha_src, "add_impl");
        assert!(props_alpha_eq(&ob_base.goal, &ob_alpha.goal));
        assert_eq!(
            dig_base, dig_alpha,
            "alpha-renaming + whitespace must preserve obligation_digest"
        );

        // Mutation 1: Law guard (`b >= 0` -> `b > 0`)
        let mut_guard = base_src.replace("requires b >= 0", "requires b > 0");
        let (_, ob_g, dig_g) = lower_ob(&mut_guard, "add_impl");
        assert!(!props_alpha_eq(&ob_base.goal, &ob_g.goal));
        assert_ne!(dig_base, dig_g);

        // Mutation 2: Parameter order in Law (`(a: Int, b: Int)` -> `(b: Int, a: Int)`)
        let mut_order =
            base_src.replace("law sum_law(a: Int, b: Int)", "law sum_law(b: Int, a: Int)");
        let (_, ob_o, dig_o) = lower_ob(&mut_order, "add_impl");
        assert!(!props_alpha_eq(&ob_base.goal, &ob_o.goal));
        assert_ne!(dig_base, dig_o);

        // Mutation 3: Target candidate (`add_impl` -> `add_alt`)
        let (_, ob_c, dig_c) = lower_ob(base_src, "add_alt");
        assert_ne!(ob_base.id, ob_c.id);
        assert_ne!(dig_base, dig_c);

        // Mutation 4: Contract version (`@v1` -> `@v2`)
        let mut_ver = base_src.replace("contract add_c@v1", "contract add_c@v2");
        let (_, ob_v, dig_v) = lower_ob(&mut_ver, "add_impl");
        assert_ne!(ob_base.id, ob_v.id);
        assert_ne!(dig_base, dig_v);

        // Mutation 5: Law-only helper definition (`x + 1` -> `x + 2`)
        let mut_helper = base_src.replace("x + 1", "x + 2");
        let (adm_h, _ob_h, dig_h) = lower_ob(&mut_helper, "add_impl");
        assert_ne!(
            _adm_base.env_digest(),
            adm_h.env_digest(),
            "law-only helper must affect env_digest"
        );
        assert_ne!(
            dig_base, dig_h,
            "law-only helper change must invalidate obligation_digest"
        );
    }
}

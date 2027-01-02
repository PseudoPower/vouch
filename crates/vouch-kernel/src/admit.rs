use std::collections::{BTreeMap, BTreeSet};

use num_traits::{ToPrimitive, Zero};
use sha2::{Digest, Sha256};

use crate::types::*;

#[derive(Clone)]
pub(crate) struct TypeRegistry<'a> {
    pub structs: BTreeMap<StructId, &'a VclStructDecl>,
    pub enums: BTreeMap<EnumId, &'a VclEnumDecl>,
    pub defs: BTreeMap<DefId, &'a VclDef>,
    pub admitted_env: Option<&'a AdmittedEnv>,
    pub extra_checked_schemas: Vec<VerifiedCheckedSchema>,
}

impl<'a> TypeRegistry<'a> {
    pub(crate) fn from_admitted(env: &'a AdmittedEnv) -> Self {
        Self {
            structs: env.structs.iter().map(|(&k, v)| (k, v)).collect(),
            enums: env.enums.iter().map(|(&k, v)| (k, v)).collect(),
            defs: env.defs.iter().map(|(&k, v)| (k, &v.def)).collect(),
            admitted_env: Some(env),
            extra_checked_schemas: Vec::new(),
        }
    }

    pub(crate) fn with_admitted(&self, env: &'a AdmittedEnv) -> Self {
        Self {
            structs: self.structs.clone(),
            enums: self.enums.clone(),
            defs: self.defs.clone(),
            admitted_env: Some(env),
            extra_checked_schemas: self.extra_checked_schemas.clone(),
        }
    }

    pub(crate) fn validate_type(&self, ty: &VclType) -> Result<(), KernelError> {
        self.validate_type_inner(
            ty,
            &mut BTreeSet::new(),
            &mut Vec::new(),
            &mut BTreeSet::new(),
            &mut BTreeSet::new(),
        )
    }

    fn validate_type_inner(
        &self,
        ty: &VclType,
        visiting_preds: &mut BTreeSet<DefId>,
        pred_stack: &mut Vec<DefId>,
        visiting_structs: &mut BTreeSet<StructId>,
        visiting_enums: &mut BTreeSet<EnumId>,
    ) -> Result<(), KernelError> {
        match ty {
            VclType::Unit
            | VclType::Bool
            | VclType::Int
            | VclType::I64
            | VclType::U64
            | VclType::U32
            | VclType::U8
            | VclType::Bytes => Ok(()),
            VclType::Tuple(ts) => {
                for t in ts {
                    self.validate_type_inner(
                        t,
                        visiting_preds,
                        pred_stack,
                        visiting_structs,
                        visiting_enums,
                    )?;
                }
                Ok(())
            }
            VclType::Option(t) | VclType::List(t) => self.validate_type_inner(
                t,
                visiting_preds,
                pred_stack,
                visiting_structs,
                visiting_enums,
            ),
            VclType::Map(k, v) => {
                self.validate_type_inner(
                    k,
                    visiting_preds,
                    pred_stack,
                    visiting_structs,
                    visiting_enums,
                )?;
                if !k.is_valid_map_key() {
                    return Err(KernelError::InvalidMapKeyType { ty: k.to_string() });
                }
                self.validate_type_inner(
                    v,
                    visiting_preds,
                    pred_stack,
                    visiting_structs,
                    visiting_enums,
                )
            }
            VclType::Struct(id) => {
                let sdecl = self
                    .structs
                    .get(id)
                    .copied()
                    .ok_or(KernelError::UnknownTypeDecl {
                        kind: "struct",
                        id: id.0,
                    })?;
                if !visiting_preds.is_empty() && visiting_structs.insert(*id) {
                    let res = (|| {
                        for (_, fty) in &sdecl.fields {
                            self.validate_type_inner(
                                fty,
                                visiting_preds,
                                pred_stack,
                                visiting_structs,
                                visiting_enums,
                            )?;
                        }
                        Ok(())
                    })();
                    visiting_structs.remove(id);
                    res?;
                }
                Ok(())
            }
            VclType::Enum(id) => {
                let edecl = self
                    .enums
                    .get(id)
                    .copied()
                    .ok_or(KernelError::UnknownTypeDecl {
                        kind: "enum",
                        id: id.0,
                    })?;
                if !visiting_preds.is_empty() && visiting_enums.insert(*id) {
                    let res = (|| {
                        for (_, pty) in &edecl.variants {
                            if let Some(t) = pty {
                                self.validate_type_inner(
                                    t,
                                    visiting_preds,
                                    pred_stack,
                                    visiting_structs,
                                    visiting_enums,
                                )?;
                            }
                        }
                        Ok(())
                    })();
                    visiting_enums.remove(id);
                    res?;
                }
                Ok(())
            }
            VclType::Step { ret_ty, state_ty } => {
                self.validate_type_inner(
                    ret_ty,
                    visiting_preds,
                    pred_stack,
                    visiting_structs,
                    visiting_enums,
                )?;
                self.validate_type_inner(
                    state_ty,
                    visiting_preds,
                    pred_stack,
                    visiting_structs,
                    visiting_enums,
                )
            }
            VclType::Checked { inner, pred } => {
                let pred_def = self
                    .defs
                    .get(pred)
                    .copied()
                    .ok_or(KernelError::UnknownDefinition { id: *pred })?;
                if !visiting_preds.insert(*pred) {
                    let pos = pred_stack.iter().position(|x| x == pred).unwrap_or(0);
                    let mut cycle: Vec<String> = pred_stack[pos..]
                        .iter()
                        .map(|id| {
                            self.defs
                                .get(id)
                                .map(|d| d.name.clone())
                                .unwrap_or_else(|| format!("Def#{}", id.0))
                        })
                        .collect();
                    cycle.push(pred_def.name.clone());
                    return Err(KernelError::CyclicDefinition { cycle });
                }
                pred_stack.push(*pred);
                let res = (|| {
                    self.validate_type_inner(
                        inner,
                        visiting_preds,
                        pred_stack,
                        visiting_structs,
                        visiting_enums,
                    )?;
                    if pred_def.params.len() != 1 {
                        return Err(KernelError::ArityMismatch {
                            callee: pred_def.name.clone(),
                            expected: 1,
                            actual: pred_def.params.len(),
                        });
                    }
                    self.validate_type_inner(
                        &pred_def.params[0].2,
                        visiting_preds,
                        pred_stack,
                        visiting_structs,
                        visiting_enums,
                    )?;
                    if &pred_def.params[0].2 != inner.as_ref() {
                        return Err(KernelError::TypeMismatch {
                            context: format!(
                                "Checked predicate '{}' parameter type",
                                pred_def.name
                            ),
                            expected: inner.to_string(),
                            actual: pred_def.params[0].2.to_string(),
                            origin: pred_def.origin.clone(),
                        });
                    }
                    if pred_def.ret_ty != VclType::Bool {
                        return Err(KernelError::TypeMismatch {
                            context: format!("Checked predicate '{}' return type", pred_def.name),
                            expected: "Bool".to_string(),
                            actual: pred_def.ret_ty.to_string(),
                            origin: pred_def.origin.clone(),
                        });
                    }
                    if pred_def.requires.is_some() {
                        return Err(KernelError::TypeMismatch {
                            context: format!("Checked predicate '{}' precondition", pred_def.name),
                            expected: "total predicate without requires".to_string(),
                            actual: "predicate with requires".to_string(),
                            origin: pred_def.origin.clone(),
                        });
                    }
                    Ok(())
                })();
                pred_stack.pop();
                visiting_preds.remove(pred);
                res
            }
        }
    }

    /// Recursively validate that a `VclValue` is well-formed with respect to all
    /// declared types, variant bounds, field counts, map key ordering, and nested payloads.
    pub(crate) fn check_value(
        &self,
        value: &VclValue,
        expected: Option<&VclType>,
        context: &str,
        origin: &Option<SourceOrigin>,
    ) -> Result<VclType, KernelError> {
        let actual = match value {
            VclValue::Unit => VclType::Unit,
            VclValue::Bool(_) => VclType::Bool,
            VclValue::Int(_) => VclType::Int,
            VclValue::I64(_) => VclType::I64,
            VclValue::U64(_) => VclType::U64,
            VclValue::U32(_) => VclType::U32,
            VclValue::U8(_) => VclType::U8,
            VclValue::Bytes(_) => VclType::Bytes,
            VclValue::Tuple(vs) => {
                let exp_elems = match expected {
                    Some(VclType::Tuple(ts)) if ts.len() == vs.len() => Some(ts.as_slice()),
                    _ => None,
                };
                let mut tys = Vec::with_capacity(vs.len());
                for (i, v) in vs.iter().enumerate() {
                    let elem_ctx = format!("Tuple element #{i} of {context}");
                    let exp_i = exp_elems.map(|ts| &ts[i]);
                    tys.push(self.check_value(v, exp_i, &elem_ctx, origin)?);
                }
                VclType::Tuple(tys)
            }
            VclValue::Option { elem_ty, value } => {
                self.validate_type(elem_ty)?;
                if let Some(inner) = value {
                    let inner_ctx = format!("Option::Some payload of {context}");
                    self.check_value(inner, Some(elem_ty), &inner_ctx, origin)?;
                }
                VclType::Option(Box::new(elem_ty.clone()))
            }
            VclValue::Step {
                ret_ty,
                state_ty,
                is_return,
                payload,
            } => {
                self.validate_type(ret_ty)?;
                self.validate_type(state_ty)?;
                let (tag, payload_ty) = if *is_return {
                    ("Step::Return", ret_ty)
                } else {
                    ("Step::Continue", state_ty)
                };
                let payload_ctx = format!("{tag} payload of {context}");
                self.check_value(payload, Some(payload_ty), &payload_ctx, origin)?;
                VclType::Step {
                    ret_ty: Box::new(ret_ty.clone()),
                    state_ty: Box::new(state_ty.clone()),
                }
            }
            VclValue::List { elem_ty, items } => {
                self.validate_type(elem_ty)?;
                for (i, item) in items.iter().enumerate() {
                    let item_ctx = format!("List element #{i} of {context}");
                    self.check_value(item, Some(elem_ty), &item_ctx, origin)?;
                }
                VclType::List(Box::new(elem_ty.clone()))
            }
            VclValue::Map {
                key_ty,
                val_ty,
                entries,
            } => {
                self.validate_type(key_ty)?;
                if !is_ordered_map_key_type(key_ty) {
                    return Err(KernelError::InvalidMapKeyType {
                        ty: key_ty.to_string(),
                    });
                }
                self.validate_type(val_ty)?;
                for (i, (k, v)) in entries.iter().enumerate() {
                    let key_ctx = format!("Map entry #{i} key of {context}");
                    self.check_value(k, Some(key_ty), &key_ctx, origin)?;
                    let val_ctx = format!("Map entry #{i} value of {context}");
                    self.check_value(v, Some(val_ty), &val_ctx, origin)?;
                }
                VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()))
            }
            VclValue::Struct { id, fields } => {
                let sdecl = self.structs.get(id).ok_or(KernelError::UnknownTypeDecl {
                    kind: "struct",
                    id: id.0,
                })?;
                if fields.len() != sdecl.fields.len() {
                    return Err(KernelError::ArityMismatch {
                        callee: format!("Struct#{} ({}) in {context}", id.0, sdecl.name),
                        expected: sdecl.fields.len(),
                        actual: fields.len(),
                    });
                }
                for (i, (fv, (fname, fty))) in fields.iter().zip(&sdecl.fields).enumerate() {
                    let field_ctx = format!("Struct#{} field #{i} ('{fname}') of {context}", id.0);
                    self.check_value(fv, Some(fty), &field_ctx, origin)?;
                }
                VclType::Struct(*id)
            }
            VclValue::Enum {
                id,
                variant_idx,
                payload,
            } => {
                let edecl = self.enums.get(id).ok_or(KernelError::UnknownTypeDecl {
                    kind: "enum",
                    id: id.0,
                })?;
                if *variant_idx >= edecl.variants.len() {
                    return Err(KernelError::TypeMismatch {
                        context: format!(
                            "Enum#{} ({}) variant index of {context}",
                            id.0, edecl.name
                        ),
                        expected: format!("variant index < {}", edecl.variants.len()),
                        actual: variant_idx.to_string(),
                        origin: origin.clone(),
                    });
                }
                let (vname, expected_pty) = &edecl.variants[*variant_idx];
                match (expected_pty, payload) {
                    (None, None) => {}
                    (Some(ept), Some(pv)) => {
                        let payload_ctx = format!(
                            "Enum#{}::{} ({}::{}) payload of {context}",
                            id.0, variant_idx, edecl.name, vname
                        );
                        self.check_value(pv, Some(ept), &payload_ctx, origin)?;
                    }
                    (exp, act) => {
                        return Err(KernelError::ArityMismatch {
                            callee: format!(
                                "Enum#{}::{} ({}::{}) in {context}",
                                id.0, variant_idx, edecl.name, vname
                            ),
                            expected: usize::from(exp.is_some()),
                            actual: usize::from(act.is_some()),
                        });
                    }
                }
                VclType::Enum(*id)
            }
            VclValue::Checked {
                inner_ty,
                pred,
                value,
            } => {
                let checked_ty = VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred: *pred,
                };
                self.validate_type(&checked_ty)?;
                let inner_ctx = format!("Checked payload of {context}");
                self.check_value(value, Some(inner_ty), &inner_ctx, origin)?;
                if let Some(admitted_env) = self.admitted_env {
                    let call_term = VclTerm::Call {
                        callee: *pred,
                        args: vec![VclTerm::Lit {
                            value: (**value).clone(),
                            origin: None,
                        }],
                        origin: None,
                    };
                    match crate::eval::eval_closed(admitted_env, &call_term, 10_000) {
                        Ok((VclValue::Bool(true), _)) => {}
                        _ => {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Checked value invariant in {context}"),
                                expected: format!("predicate Def#{} satisfied (== true)", pred.0),
                                actual: format!("{value} violated predicate Def#{}", pred.0),
                                origin: origin.clone(),
                            });
                        }
                    }
                }
                checked_ty
            }
        };

        if let Some(exp) = expected
            && &actual != exp
        {
            return Err(KernelError::TypeMismatch {
                context: context.to_string(),
                expected: exp.to_string(),
                actual: actual.to_string(),
                origin: origin.clone(),
            });
        }
        Ok(actual)
    }
}

/// Canonical origin-free projection of pure, binder-free VCL terms for path-sensitive domain checks.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum CanonTerm {
    Lit(VclValue),
    Var(VarId),
    Unary(VclUnaryOp, Box<CanonTerm>),
    Binary(VclBinOp, Box<CanonTerm>, Box<CanonTerm>),
    If(Box<CanonTerm>, Box<CanonTerm>, Box<CanonTerm>),
    Call(DefId, Vec<CanonTerm>),
    TupleLit(Vec<CanonTerm>),
    TupleProj(Box<CanonTerm>, usize),
    SomeLit(VclType, Box<CanonTerm>),
    NoneLit(VclType),
    ListLit(VclType, Vec<CanonTerm>),
    ListCons(Box<CanonTerm>, Box<CanonTerm>),
    MapLit(VclType, VclType, Vec<(CanonTerm, CanonTerm)>),
    StructLit(StructId, Vec<CanonTerm>),
    FieldProj(Box<CanonTerm>, usize),
    EnumLit(EnumId, usize, Option<Box<CanonTerm>>),
    StepContinue(VclType, VclType, Box<CanonTerm>),
    StepReturn(VclType, VclType, Box<CanonTerm>),
    Container(u8, Vec<CanonTerm>),
    CheckedCheck(DefId, Box<CanonTerm>),
    CheckedFromProved(u32, DefId, Box<CanonTerm>),
    CheckedValue(Box<CanonTerm>),
    IntCast {
        expr: Box<CanonTerm>,
        from_ty: VclType,
        to_ty: VclType,
        checked: bool,
    },
}

enum CanonEnv<'a> {
    Caller(&'a BTreeMap<VarId, CanonTerm>),
    Callee(&'a BTreeMap<VarId, Option<CanonTerm>>),
}

impl CanonTerm {
    pub(crate) fn from_term(
        term: &VclTerm,
        alias_env: &BTreeMap<VarId, CanonTerm>,
    ) -> Option<Self> {
        Self::from_term_env(term, &CanonEnv::Caller(alias_env))
    }

    fn from_term_env(term: &VclTerm, env: &CanonEnv<'_>) -> Option<Self> {
        match term {
            VclTerm::Lit { value, .. } => Some(CanonTerm::Lit(value.clone())),
            VclTerm::Var { id, .. } => match env {
                CanonEnv::Caller(alias_env) => {
                    Some(alias_env.get(id).cloned().unwrap_or(CanonTerm::Var(*id)))
                }
                CanonEnv::Callee(sub_alias) => sub_alias.get(id).cloned().flatten(),
            },
            VclTerm::Let { var, val, body, .. } => {
                let c_val = Self::from_term_env(val, env)?;
                match env {
                    CanonEnv::Caller(alias_env) => {
                        let mut inner = (*alias_env).clone();
                        inner.insert(*var, c_val);
                        Self::from_term_env(body, &CanonEnv::Caller(&inner))
                    }
                    CanonEnv::Callee(sub_alias) => {
                        let mut inner = (*sub_alias).clone();
                        inner.insert(*var, Some(c_val));
                        Self::from_term_env(body, &CanonEnv::Callee(&inner))
                    }
                }
            }
            VclTerm::Unary { op, expr, .. } => {
                let ce = Self::from_term_env(expr, env)?;
                match (op, &ce) {
                    (VclUnaryOp::Neg, CanonTerm::Lit(VclValue::Int(n))) => {
                        Some(CanonTerm::Lit(VclValue::Int(-n)))
                    }
                    (VclUnaryOp::Neg, CanonTerm::Lit(VclValue::I64(n))) => n
                        .checked_neg()
                        .map(|v| CanonTerm::Lit(VclValue::I64(v)))
                        .or_else(|| Some(CanonTerm::Unary(*op, Box::new(ce)))),
                    (VclUnaryOp::Not, CanonTerm::Lit(VclValue::Bool(b))) => {
                        Some(CanonTerm::Lit(VclValue::Bool(!b)))
                    }
                    _ => Some(CanonTerm::Unary(*op, Box::new(ce))),
                }
            }
            VclTerm::Binary { op, lhs, rhs, .. } => {
                let cl = Self::from_term_env(lhs, env)?;
                let cr = Self::from_term_env(rhs, env)?;
                match (op, &cl, &cr) {
                    (
                        VclBinOp::Add,
                        CanonTerm::Lit(VclValue::Int(a)),
                        CanonTerm::Lit(VclValue::Int(b)),
                    ) => Some(CanonTerm::Lit(VclValue::Int(a + b))),
                    (
                        VclBinOp::Sub,
                        CanonTerm::Lit(VclValue::Int(a)),
                        CanonTerm::Lit(VclValue::Int(b)),
                    ) => Some(CanonTerm::Lit(VclValue::Int(a - b))),
                    (
                        VclBinOp::Mul,
                        CanonTerm::Lit(VclValue::Int(a)),
                        CanonTerm::Lit(VclValue::Int(b)),
                    ) => Some(CanonTerm::Lit(VclValue::Int(a * b))),
                    (_, CanonTerm::Lit(lv), CanonTerm::Lit(rv)) => {
                        if let Some(res) = canon_fold_fixed_arith(*op, lv, rv) {
                            Some(CanonTerm::Lit(res))
                        } else if let Some(res) = eval_lit_binop(*op, lv, rv) {
                            Some(CanonTerm::Lit(VclValue::Bool(res)))
                        } else {
                            Some(CanonTerm::Binary(*op, Box::new(cl), Box::new(cr)))
                        }
                    }
                    _ => Some(CanonTerm::Binary(*op, Box::new(cl), Box::new(cr))),
                }
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                let cc = Self::from_term_env(cond, env)?;
                if cc == CanonTerm::Lit(VclValue::Bool(true)) {
                    return Self::from_term_env(then_branch, env);
                }
                if cc == CanonTerm::Lit(VclValue::Bool(false)) {
                    return Self::from_term_env(else_branch, env);
                }
                let ct = Self::from_term_env(then_branch, env)?;
                let ce = Self::from_term_env(else_branch, env)?;
                Some(CanonTerm::If(Box::new(cc), Box::new(ct), Box::new(ce)))
            }
            VclTerm::Call { callee, args, .. } => {
                let mut cargs = Vec::with_capacity(args.len());
                for a in args {
                    cargs.push(Self::from_term_env(a, env)?);
                }
                Some(CanonTerm::Call(*callee, cargs))
            }
            VclTerm::TupleLit { items, .. } => {
                let mut citems = Vec::with_capacity(items.len());
                for i in items {
                    citems.push(Self::from_term_env(i, env)?);
                }
                Some(CanonTerm::TupleLit(citems))
            }
            VclTerm::TupleProj { tuple, index, .. } => Some(CanonTerm::TupleProj(
                Box::new(Self::from_term_env(tuple, env)?),
                *index,
            )),
            VclTerm::SomeLit { elem_ty, value, .. } => Some(CanonTerm::SomeLit(
                elem_ty.clone(),
                Box::new(Self::from_term_env(value, env)?),
            )),
            VclTerm::NoneLit { elem_ty, .. } => Some(CanonTerm::NoneLit(elem_ty.clone())),
            VclTerm::ListLit { elem_ty, items, .. } => {
                let mut citems = Vec::with_capacity(items.len());
                for i in items {
                    citems.push(Self::from_term_env(i, env)?);
                }
                Some(CanonTerm::ListLit(elem_ty.clone(), citems))
            }
            VclTerm::ListCons { head, tail, .. } => Some(CanonTerm::ListCons(
                Box::new(Self::from_term_env(head, env)?),
                Box::new(Self::from_term_env(tail, env)?),
            )),
            VclTerm::MapLit {
                key_ty,
                val_ty,
                entries,
                ..
            } => {
                let mut centries = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    centries.push((Self::from_term_env(k, env)?, Self::from_term_env(v, env)?));
                }
                Some(CanonTerm::MapLit(key_ty.clone(), val_ty.clone(), centries))
            }
            VclTerm::StructLit { id, fields, .. } => {
                let mut cfields = Vec::with_capacity(fields.len());
                for f in fields {
                    cfields.push(Self::from_term_env(f, env)?);
                }
                Some(CanonTerm::StructLit(*id, cfields))
            }
            VclTerm::FieldProj {
                base, field_idx, ..
            } => Some(CanonTerm::FieldProj(
                Box::new(Self::from_term_env(base, env)?),
                *field_idx,
            )),
            VclTerm::EnumLit {
                id,
                variant_idx,
                payload,
                ..
            } => {
                let cpay = match payload {
                    Some(p) => Some(Box::new(Self::from_term_env(p, env)?)),
                    None => None,
                };
                Some(CanonTerm::EnumLit(*id, *variant_idx, cpay))
            }
            VclTerm::StepContinue {
                ret_ty,
                state_ty,
                state,
                ..
            } => Some(CanonTerm::StepContinue(
                ret_ty.clone(),
                state_ty.clone(),
                Box::new(Self::from_term_env(state, env)?),
            )),
            VclTerm::StepReturn {
                ret_ty,
                state_ty,
                value,
                ..
            } => Some(CanonTerm::StepReturn(
                ret_ty.clone(),
                state_ty.clone(),
                Box::new(Self::from_term_env(value, env)?),
            )),
            VclTerm::Container { op, .. } => {
                let (tag, args) = match op {
                    VclContainerOp::ListConcat { lhs, rhs } => (
                        0u8,
                        vec![
                            Self::from_term_env(lhs, env)?,
                            Self::from_term_env(rhs, env)?,
                        ],
                    ),
                    VclContainerOp::ListLen { list } => {
                        (1u8, vec![Self::from_term_env(list, env)?])
                    }
                    VclContainerOp::ListGet { list, index } => (
                        2u8,
                        vec![
                            Self::from_term_env(list, env)?,
                            Self::from_term_env(index, env)?,
                        ],
                    ),
                    VclContainerOp::ListContains { list, elem } => (
                        3u8,
                        vec![
                            Self::from_term_env(list, env)?,
                            Self::from_term_env(elem, env)?,
                        ],
                    ),
                    VclContainerOp::ListPush { list, elem } => (
                        4u8,
                        vec![
                            Self::from_term_env(list, env)?,
                            Self::from_term_env(elem, env)?,
                        ],
                    ),
                    VclContainerOp::ListSumInt { list } => {
                        (5u8, vec![Self::from_term_env(list, env)?])
                    }
                    VclContainerOp::MapLen { map } => (6u8, vec![Self::from_term_env(map, env)?]),
                    VclContainerOp::MapContains { map, key } => (
                        7u8,
                        vec![
                            Self::from_term_env(map, env)?,
                            Self::from_term_env(key, env)?,
                        ],
                    ),
                    VclContainerOp::MapGet { map, key } => (
                        8u8,
                        vec![
                            Self::from_term_env(map, env)?,
                            Self::from_term_env(key, env)?,
                        ],
                    ),
                    VclContainerOp::MapSet { map, key, val } => (
                        9u8,
                        vec![
                            Self::from_term_env(map, env)?,
                            Self::from_term_env(key, env)?,
                            Self::from_term_env(val, env)?,
                        ],
                    ),
                    VclContainerOp::MapRemove { map, key } => (
                        10u8,
                        vec![
                            Self::from_term_env(map, env)?,
                            Self::from_term_env(key, env)?,
                        ],
                    ),
                    VclContainerOp::MapKeys { map } => (11u8, vec![Self::from_term_env(map, env)?]),
                    VclContainerOp::MapValues { map } => {
                        (12u8, vec![Self::from_term_env(map, env)?])
                    }
                    VclContainerOp::BytesLen { bytes } => {
                        (13u8, vec![Self::from_term_env(bytes, env)?])
                    }
                    VclContainerOp::BytesIsEmpty { bytes } => {
                        (14u8, vec![Self::from_term_env(bytes, env)?])
                    }
                    VclContainerOp::BytesGet { bytes, index } => (
                        15u8,
                        vec![
                            Self::from_term_env(bytes, env)?,
                            Self::from_term_env(index, env)?,
                        ],
                    ),
                    VclContainerOp::BytesSlice { bytes, start, end } => (
                        16u8,
                        vec![
                            Self::from_term_env(bytes, env)?,
                            Self::from_term_env(start, env)?,
                            Self::from_term_env(end, env)?,
                        ],
                    ),
                    VclContainerOp::BytesToList { bytes } => {
                        (17u8, vec![Self::from_term_env(bytes, env)?])
                    }
                    VclContainerOp::BytesFromList { list } => {
                        (18u8, vec![Self::from_term_env(list, env)?])
                    }
                };
                Some(CanonTerm::Container(tag, args))
            }
            VclTerm::CheckedCheck { pred, expr, .. } => Some(CanonTerm::CheckedCheck(
                *pred,
                Box::new(Self::from_term_env(expr, env)?),
            )),
            VclTerm::CheckedFromProved {
                site_id,
                pred,
                expr,
                ..
            } => Some(CanonTerm::CheckedFromProved(
                *site_id,
                *pred,
                Box::new(Self::from_term_env(expr, env)?),
            )),
            VclTerm::CheckedValue { expr, .. } => {
                let ce = Self::from_term_env(expr, env)?;
                if let CanonTerm::Lit(VclValue::Checked { value, .. }) = ce {
                    Some(CanonTerm::Lit((*value).clone()))
                } else {
                    Some(CanonTerm::CheckedValue(Box::new(ce)))
                }
            }
            VclTerm::IntCast {
                expr,
                from_ty,
                to_ty,
                checked,
                ..
            } => {
                let ce = Self::from_term_env(expr, env)?;
                if !checked
                    && let CanonTerm::Lit(v) = &ce
                    && let Some(folded) = fold_widen_lit(v, from_ty, to_ty)
                {
                    return Some(CanonTerm::Lit(folded));
                }
                Some(CanonTerm::IntCast {
                    expr: Box::new(ce),
                    from_ty: from_ty.clone(),
                    to_ty: to_ty.clone(),
                    checked: *checked,
                })
            }
            // Match and higher-order combinators are conservatively non-canonical.
            VclTerm::Match { .. }
            | VclTerm::FoldUntil { .. }
            | VclTerm::ListFold { .. }
            | VclTerm::ListMap { .. }
            | VclTerm::ListFilter { .. }
            | VclTerm::MapMapValues { .. } => None,
        }
    }

    pub(crate) fn mentions_any(&self, vars: &BTreeSet<VarId>) -> bool {
        if vars.is_empty() {
            return false;
        }
        match self {
            CanonTerm::Lit(_) | CanonTerm::NoneLit(_) => false,
            CanonTerm::Var(v) => vars.contains(v),
            CanonTerm::Unary(_, e)
            | CanonTerm::TupleProj(e, _)
            | CanonTerm::SomeLit(_, e)
            | CanonTerm::FieldProj(e, _)
            | CanonTerm::StepContinue(_, _, e)
            | CanonTerm::StepReturn(_, _, e)
            | CanonTerm::CheckedCheck(_, e)
            | CanonTerm::CheckedFromProved(_, _, e)
            | CanonTerm::CheckedValue(e)
            | CanonTerm::IntCast { expr: e, .. } => e.mentions_any(vars),
            CanonTerm::Binary(_, l, r) | CanonTerm::ListCons(l, r) => {
                l.mentions_any(vars) || r.mentions_any(vars)
            }
            CanonTerm::If(c, t, e) => {
                c.mentions_any(vars) || t.mentions_any(vars) || e.mentions_any(vars)
            }
            CanonTerm::Call(_, args)
            | CanonTerm::TupleLit(args)
            | CanonTerm::ListLit(_, args)
            | CanonTerm::StructLit(_, args)
            | CanonTerm::Container(_, args) => args.iter().any(|a| a.mentions_any(vars)),
            CanonTerm::MapLit(_, _, entries) => entries
                .iter()
                .any(|(k, v)| k.mentions_any(vars) || v.mentions_any(vars)),
            CanonTerm::EnumLit(_, _, payload) => {
                payload.as_deref().is_some_and(|p| p.mentions_any(vars))
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum FixedIntKind {
    U8,
    U32,
    U64,
    I64,
}

impl FixedIntKind {
    fn from_vcl_type(ty: &VclType) -> Option<Self> {
        match ty {
            VclType::U8 => Some(Self::U8),
            VclType::U32 => Some(Self::U32),
            VclType::U64 => Some(Self::U64),
            VclType::I64 => Some(Self::I64),
            _ => None,
        }
    }

    fn min_i128(self) -> i128 {
        match self {
            Self::U8 | Self::U32 | Self::U64 => 0,
            Self::I64 => i128::from(i64::MIN),
        }
    }

    fn max_i128(self) -> i128 {
        match self {
            Self::U8 => i128::from(u8::MAX),
            Self::U32 => i128::from(u32::MAX),
            Self::U64 => i128::from(u64::MAX),
            Self::I64 => i128::from(i64::MAX),
        }
    }

    fn is_unsigned(self) -> bool {
        !matches!(self, Self::I64)
    }

    fn max_vcl_value(self) -> VclValue {
        match self {
            Self::U8 => VclValue::U8(u8::MAX),
            Self::U32 => VclValue::U32(u32::MAX),
            Self::U64 => VclValue::U64(u64::MAX),
            Self::I64 => VclValue::I64(i64::MAX),
        }
    }

    fn add_op(self) -> &'static str {
        match self {
            Self::U8 => "u8_add",
            Self::U32 => "u32_add",
            Self::U64 => "u64_add",
            Self::I64 => "i64_add",
        }
    }

    fn sub_op(self) -> &'static str {
        match self {
            Self::U8 => "u8_sub",
            Self::U32 => "u32_sub",
            Self::U64 => "u64_sub",
            Self::I64 => "i64_sub",
        }
    }

    fn mul_op(self) -> &'static str {
        match self {
            Self::U8 => "u8_mul",
            Self::U32 => "u32_mul",
            Self::U64 => "u64_mul",
            Self::I64 => "i64_mul",
        }
    }

    fn div_op(self) -> &'static str {
        match self {
            Self::U8 => "u8_div",
            Self::U32 => "u32_div",
            Self::U64 => "u64_div",
            Self::I64 => "i64_div",
        }
    }

    fn rem_op(self) -> &'static str {
        match self {
            Self::U8 => "u8_rem",
            Self::U32 => "u32_rem",
            Self::U64 => "u64_rem",
            Self::I64 => "i64_rem",
        }
    }
}

fn fixed_val_as_i128_kind(val: &VclValue) -> Option<(i128, FixedIntKind)> {
    match val {
        VclValue::U8(u) => Some((i128::from(*u), FixedIntKind::U8)),
        VclValue::U32(u) => Some((i128::from(*u), FixedIntKind::U32)),
        VclValue::U64(u) => Some((i128::from(*u), FixedIntKind::U64)),
        VclValue::I64(i) => Some((i128::from(*i), FixedIntKind::I64)),
        _ => None,
    }
}

fn canon_fold_fixed_arith(op: VclBinOp, lv: &VclValue, rv: &VclValue) -> Option<VclValue> {
    match (op, lv, rv) {
        (VclBinOp::Add, VclValue::I64(a), VclValue::I64(b)) => a.checked_add(*b).map(VclValue::I64),
        (VclBinOp::Sub, VclValue::I64(a), VclValue::I64(b)) => a.checked_sub(*b).map(VclValue::I64),
        (VclBinOp::Mul, VclValue::I64(a), VclValue::I64(b)) => a.checked_mul(*b).map(VclValue::I64),
        (VclBinOp::Add, VclValue::U64(a), VclValue::U64(b)) => a.checked_add(*b).map(VclValue::U64),
        (VclBinOp::Sub, VclValue::U64(a), VclValue::U64(b)) => a.checked_sub(*b).map(VclValue::U64),
        (VclBinOp::Mul, VclValue::U64(a), VclValue::U64(b)) => a.checked_mul(*b).map(VclValue::U64),
        (VclBinOp::Add, VclValue::U32(a), VclValue::U32(b)) => a.checked_add(*b).map(VclValue::U32),
        (VclBinOp::Sub, VclValue::U32(a), VclValue::U32(b)) => a.checked_sub(*b).map(VclValue::U32),
        (VclBinOp::Mul, VclValue::U32(a), VclValue::U32(b)) => a.checked_mul(*b).map(VclValue::U32),
        (VclBinOp::Add, VclValue::U8(a), VclValue::U8(b)) => a.checked_add(*b).map(VclValue::U8),
        (VclBinOp::Sub, VclValue::U8(a), VclValue::U8(b)) => a.checked_sub(*b).map(VclValue::U8),
        (VclBinOp::Mul, VclValue::U8(a), VclValue::U8(b)) => a.checked_mul(*b).map(VclValue::U8),
        _ => None,
    }
}

fn fold_widen_lit(val: &VclValue, from_ty: &VclType, to_ty: &VclType) -> Option<VclValue> {
    if !is_valid_int_cast(from_ty, to_ty, false) || &val.ty() != from_ty {
        return None;
    }
    match (val, to_ty) {
        (VclValue::U8(x), VclType::U32) => Some(VclValue::U32(u32::from(*x))),
        (VclValue::U8(x), VclType::U64) => Some(VclValue::U64(u64::from(*x))),
        (VclValue::U8(x), VclType::I64) => Some(VclValue::I64(i64::from(*x))),
        (VclValue::U8(x), VclType::Int) => Some(VclValue::Int(num_bigint::BigInt::from(*x))),
        (VclValue::U32(x), VclType::U64) => Some(VclValue::U64(u64::from(*x))),
        (VclValue::U32(x), VclType::I64) => Some(VclValue::I64(i64::from(*x))),
        (VclValue::U32(x), VclType::Int) => Some(VclValue::Int(num_bigint::BigInt::from(*x))),
        (VclValue::U64(x), VclType::Int) => Some(VclValue::Int(num_bigint::BigInt::from(*x))),
        (VclValue::I64(x), VclType::Int) => Some(VclValue::Int(num_bigint::BigInt::from(*x))),
        _ => None,
    }
}

#[derive(Debug, Clone, Default)]
pub(crate) struct PathFacts {
    pub(crate) nonzero: BTreeSet<CanonTerm>,
    pub(crate) known_true: BTreeSet<CanonTerm>,
    pub(crate) known_false: BTreeSet<CanonTerm>,
    pub(crate) alias_env: BTreeMap<VarId, CanonTerm>,
    /// Sound mathematical lower bounds `t >= lo` for fixed-width terms `t`.
    pub(crate) fixed_lower: BTreeMap<CanonTerm, i128>,
    /// Sound mathematical upper bounds `t <= hi` for fixed-width terms `t`.
    pub(crate) fixed_upper: BTreeMap<CanonTerm, i128>,
    /// Inferred fixed-width scalar kind when established by comparisons.
    pub(crate) fixed_kinds: BTreeMap<CanonTerm, FixedIntKind>,
    /// Sound relational facts `a >= b` over ordered canonical terms.
    pub(crate) ge_pairs: BTreeSet<(CanonTerm, CanonTerm)>,
}

impl PathFacts {
    pub(crate) fn without_vars(&self, shadowed: &BTreeSet<VarId>) -> Self {
        if shadowed.is_empty() {
            return self.clone();
        }
        Self {
            nonzero: self
                .nonzero
                .iter()
                .filter(|t| !t.mentions_any(shadowed))
                .cloned()
                .collect(),
            known_true: self
                .known_true
                .iter()
                .filter(|t| !t.mentions_any(shadowed))
                .cloned()
                .collect(),
            known_false: self
                .known_false
                .iter()
                .filter(|t| !t.mentions_any(shadowed))
                .cloned()
                .collect(),
            alias_env: self
                .alias_env
                .iter()
                .filter(|(k, v)| !shadowed.contains(k) && !v.mentions_any(shadowed))
                .map(|(k, v)| (*k, v.clone()))
                .collect(),
            fixed_lower: self
                .fixed_lower
                .iter()
                .filter(|(k, _)| !k.mentions_any(shadowed))
                .map(|(k, v)| (k.clone(), *v))
                .collect(),
            fixed_upper: self
                .fixed_upper
                .iter()
                .filter(|(k, _)| !k.mentions_any(shadowed))
                .map(|(k, v)| (k.clone(), *v))
                .collect(),
            fixed_kinds: self
                .fixed_kinds
                .iter()
                .filter(|(k, _)| !k.mentions_any(shadowed))
                .map(|(k, v)| (k.clone(), *v))
                .collect(),
            ge_pairs: self
                .ge_pairs
                .iter()
                .filter(|(a, b)| !a.mentions_any(shadowed) && !b.mentions_any(shadowed))
                .cloned()
                .collect(),
        }
    }

    fn tighten_fixed_lower(&mut self, term: CanonTerm, lo: i128, kind: FixedIntKind) {
        if !matches!(term, CanonTerm::Lit(_)) {
            self.fixed_kinds.entry(term.clone()).or_insert(kind);
            self.fixed_lower
                .entry(term)
                .and_modify(|cur| *cur = (*cur).max(lo))
                .or_insert(lo);
        }
    }

    fn tighten_fixed_upper(&mut self, term: CanonTerm, hi: i128, kind: FixedIntKind) {
        if !matches!(term, CanonTerm::Lit(_)) {
            self.fixed_kinds.entry(term.clone()).or_insert(kind);
            self.fixed_upper
                .entry(term)
                .and_modify(|cur| *cur = (*cur).min(hi))
                .or_insert(hi);
        }
    }

    fn has_fixed_bound(&self, term: &CanonTerm) -> bool {
        match term {
            CanonTerm::Lit(v) => fixed_val_as_i128_kind(v).is_some(),
            CanonTerm::IntCast { checked: false, .. } => true,
            _ => {
                self.fixed_lower.contains_key(term)
                    || self.fixed_upper.contains_key(term)
                    || self.fixed_kinds.contains_key(term)
            }
        }
    }

    fn infer_fixed_kind(&self, canon: &CanonTerm) -> Option<FixedIntKind> {
        if let Some(&k) = self.fixed_kinds.get(canon) {
            return Some(k);
        }
        match canon {
            CanonTerm::Lit(v) => fixed_val_as_i128_kind(v).map(|(_, k)| k),
            CanonTerm::IntCast {
                to_ty,
                checked: false,
                ..
            } => FixedIntKind::from_vcl_type(to_ty),
            CanonTerm::Unary(VclUnaryOp::Neg, inner) => self.infer_fixed_kind(inner),
            CanonTerm::Binary(
                VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul | VclBinOp::Div | VclBinOp::Mod,
                a,
                b,
            ) => self
                .infer_fixed_kind(a)
                .or_else(|| self.infer_fixed_kind(b)),
            _ => None,
        }
    }

    /// Derive a sound mathematical `[lo, hi]` interval for a fixed-width canonical term.
    pub(crate) fn fixed_bounds_with_kind(
        &self,
        canon: &CanonTerm,
        default_kind: Option<FixedIntKind>,
    ) -> (i128, i128) {
        let eff_kind = default_kind.or_else(|| self.infer_fixed_kind(canon));
        let (type_lo, type_hi) =
            eff_kind.map_or((i128::MIN, i128::MAX), |k| (k.min_i128(), k.max_i128()));
        let (mut lo, mut hi) = match canon {
            CanonTerm::Lit(v) => {
                if let Some((n, _)) = fixed_val_as_i128_kind(v) {
                    (n, n)
                } else if let VclValue::Int(n) = v
                    && let Some(i) = n.to_i128()
                {
                    (i, i)
                } else {
                    (type_lo, type_hi)
                }
            }
            CanonTerm::IntCast {
                expr,
                from_ty,
                checked: false,
                ..
            } => self.fixed_bounds_with_kind(expr, FixedIntKind::from_vcl_type(from_ty)),
            CanonTerm::Unary(VclUnaryOp::Neg, inner) => {
                let (a_lo, a_hi) = self.fixed_bounds_with_kind(inner, eff_kind);
                let n_lo = a_hi.checked_neg().map_or(type_lo, |v| v.max(type_lo));
                let n_hi = a_lo.checked_neg().map_or(type_hi, |v| v.min(type_hi));
                (n_lo, n_hi)
            }
            CanonTerm::Binary(op, a, b) => {
                let (a_lo, a_hi) = self.fixed_bounds_with_kind(a, eff_kind);
                let (b_lo, b_hi) = self.fixed_bounds_with_kind(b, eff_kind);
                match op {
                    VclBinOp::Add => (
                        a_lo.checked_add(b_lo).map_or(type_lo, |v| v.max(type_lo)),
                        a_hi.checked_add(b_hi).map_or(type_hi, |v| v.min(type_hi)),
                    ),
                    VclBinOp::Sub => (
                        a_lo.checked_sub(b_hi).map_or(type_lo, |v| v.max(type_lo)),
                        a_hi.checked_sub(b_lo).map_or(type_hi, |v| v.min(type_hi)),
                    ),
                    VclBinOp::Mul => {
                        let corners = [
                            a_lo.checked_mul(b_lo),
                            a_lo.checked_mul(b_hi),
                            a_hi.checked_mul(b_lo),
                            a_hi.checked_mul(b_hi),
                        ];
                        if corners.iter().all(Option::is_some) {
                            let vals: Vec<i128> = corners.into_iter().flatten().collect();
                            let p_lo = vals.iter().copied().min().unwrap();
                            let p_hi = vals.iter().copied().max().unwrap();
                            (p_lo.max(type_lo), p_hi.min(type_hi))
                        } else {
                            (type_lo, type_hi)
                        }
                    }
                    VclBinOp::Div => {
                        if b_lo >= 1 && a_lo >= 0 {
                            (
                                a_lo.checked_div(b_hi).unwrap_or(0).max(type_lo),
                                a_hi.checked_div(b_lo).unwrap_or(a_hi).min(type_hi),
                            )
                        } else if b_lo >= 1 || b_hi <= -1 {
                            let corners = [
                                a_lo.checked_div(b_lo),
                                a_lo.checked_div(b_hi),
                                a_hi.checked_div(b_lo),
                                a_hi.checked_div(b_hi),
                            ];
                            if corners.iter().all(Option::is_some) {
                                let vals: Vec<i128> = corners.into_iter().flatten().collect();
                                (
                                    vals.iter().copied().min().unwrap().max(type_lo),
                                    vals.iter().copied().max().unwrap().min(type_hi),
                                )
                            } else {
                                (type_lo, type_hi)
                            }
                        } else {
                            (type_lo, type_hi)
                        }
                    }
                    VclBinOp::Mod => {
                        let max_abs_b = b_lo.unsigned_abs().max(b_hi.unsigned_abs());
                        let rem_bound = max_abs_b
                            .checked_sub(1)
                            .and_then(|m| i128::try_from(m).ok());
                        if let Some(rb) = rem_bound {
                            if a_lo >= 0 {
                                (0i128.max(type_lo), rb.min(a_hi).min(type_hi))
                            } else {
                                let max_abs_a =
                                    i128::try_from(a_lo.unsigned_abs().max(a_hi.unsigned_abs()))
                                        .unwrap_or(type_hi);
                                let bound = rb.min(max_abs_a);
                                ((-bound).max(type_lo), bound.min(type_hi))
                            }
                        } else {
                            (type_lo, type_hi)
                        }
                    }
                    _ => (type_lo, type_hi),
                }
            }
            _ => (type_lo, type_hi),
        };
        if let Some(&fact_lo) = self.fixed_lower.get(canon) {
            lo = lo.max(fact_lo);
        }
        if let Some(&fact_hi) = self.fixed_upper.get(canon) {
            hi = hi.min(fact_hi);
        }
        (lo, hi)
    }

    fn term_fixed_bounds(&self, canon: Option<&CanonTerm>, kind: FixedIntKind) -> (i128, i128) {
        canon.map_or((kind.min_i128(), kind.max_i128()), |c| {
            self.fixed_bounds_with_kind(c, Some(kind))
        })
    }

    pub(crate) fn is_fixed_neg_safe(&self, expr: &VclTerm) -> bool {
        let canon = CanonTerm::from_term(expr, &self.alias_env);
        let (lo, _) = self.term_fixed_bounds(canon.as_ref(), FixedIntKind::I64);
        if lo > i128::from(i64::MIN) {
            return true;
        }
        if let Some(c) = &canon
            && is_provably_bool_canon(
                &CanonTerm::Binary(
                    VclBinOp::Ne,
                    Box::new(c.clone()),
                    Box::new(CanonTerm::Lit(VclValue::I64(i64::MIN))),
                ),
                true,
                self,
            )
        {
            return true;
        }
        false
    }

    pub(crate) fn is_fixed_add_safe(
        &self,
        kind: FixedIntKind,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (lhs_lo, lhs_hi) = self.term_fixed_bounds(l_canon.as_ref(), kind);
        let (rhs_lo, rhs_hi) = self.term_fixed_bounds(r_canon.as_ref(), kind);
        if let (Some(sum_lo), Some(sum_hi)) =
            (lhs_lo.checked_add(rhs_lo), lhs_hi.checked_add(rhs_hi))
            && sum_lo >= kind.min_i128()
            && sum_hi <= kind.max_i128()
        {
            return true;
        }
        if kind.is_unsigned()
            && let (Some(cl), Some(cr)) = (&l_canon, &r_canon)
        {
            let max_lit = CanonTerm::Lit(kind.max_vcl_value());
            let max_minus_r = CanonTerm::Binary(
                VclBinOp::Sub,
                Box::new(max_lit.clone()),
                Box::new(cr.clone()),
            );
            let max_minus_l =
                CanonTerm::Binary(VclBinOp::Sub, Box::new(max_lit), Box::new(cl.clone()));
            if self.ge_pairs.contains(&(max_minus_r, cl.clone()))
                || self.ge_pairs.contains(&(max_minus_l, cr.clone()))
            {
                return true;
            }
        }
        false
    }

    pub(crate) fn is_fixed_sub_safe(
        &self,
        kind: FixedIntKind,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (lhs_lo, lhs_hi) = self.term_fixed_bounds(l_canon.as_ref(), kind);
        let (rhs_lo, rhs_hi) = self.term_fixed_bounds(r_canon.as_ref(), kind);
        if let (Some(diff_lo), Some(diff_hi)) =
            (lhs_lo.checked_sub(rhs_hi), lhs_hi.checked_sub(rhs_lo))
            && diff_lo >= kind.min_i128()
            && diff_hi <= kind.max_i128()
        {
            return true;
        }
        if kind.is_unsigned()
            && let (Some(cl), Some(cr)) = (&l_canon, &r_canon)
            && (cl == cr || self.ge_pairs.contains(&(cl.clone(), cr.clone())))
        {
            return true;
        }
        false
    }

    pub(crate) fn is_fixed_mul_safe(
        &self,
        kind: FixedIntKind,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (lhs_lo, lhs_hi) = self.term_fixed_bounds(l_canon.as_ref(), kind);
        let (rhs_lo, rhs_hi) = self.term_fixed_bounds(r_canon.as_ref(), kind);
        let corners = [
            lhs_lo.checked_mul(rhs_lo),
            lhs_lo.checked_mul(rhs_hi),
            lhs_hi.checked_mul(rhs_lo),
            lhs_hi.checked_mul(rhs_hi),
        ];
        if corners.iter().all(Option::is_some) {
            let min_p = corners.iter().flatten().copied().min().unwrap();
            let max_p = corners.iter().flatten().copied().max().unwrap();
            min_p >= kind.min_i128() && max_p <= kind.max_i128()
        } else {
            false
        }
    }

    pub(crate) fn is_fixed_div_mod_safe(
        &self,
        kind: FixedIntKind,
        lhs: &VclTerm,
        rhs: &VclTerm,
    ) -> bool {
        if !self.is_nonzero(rhs) {
            return false;
        }
        if kind != FixedIntKind::I64 {
            return true;
        }
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (l_lo, _) = self.term_fixed_bounds(l_canon.as_ref(), FixedIntKind::I64);
        let (r_lo, r_hi) = self.term_fixed_bounds(r_canon.as_ref(), FixedIntKind::I64);
        if l_lo > i128::from(i64::MIN) || r_lo > -1 || r_hi < -1 {
            return true;
        }
        if let Some(cl) = &l_canon
            && is_provably_bool_canon(
                &CanonTerm::Binary(
                    VclBinOp::Ne,
                    Box::new(cl.clone()),
                    Box::new(CanonTerm::Lit(VclValue::I64(i64::MIN))),
                ),
                true,
                self,
            )
        {
            return true;
        }
        if let Some(cr) = &r_canon
            && is_provably_bool_canon(
                &CanonTerm::Binary(
                    VclBinOp::Ne,
                    Box::new(cr.clone()),
                    Box::new(CanonTerm::Lit(VclValue::I64(-1))),
                ),
                true,
                self,
            )
        {
            return true;
        }
        if let (Some(cl), Some(cr)) = (&l_canon, &r_canon) {
            let min_lit = CanonTerm::Lit(VclValue::I64(i64::MIN));
            let neg1_lit = CanonTerm::Lit(VclValue::I64(-1));
            let true_lit = CanonTerm::Lit(VclValue::Bool(true));
            let false_lit = CanonTerm::Lit(VclValue::Bool(false));

            let eq_min = [
                CanonTerm::Binary(
                    VclBinOp::Eq,
                    Box::new(cl.clone()),
                    Box::new(min_lit.clone()),
                ),
                CanonTerm::Binary(
                    VclBinOp::Eq,
                    Box::new(min_lit.clone()),
                    Box::new(cl.clone()),
                ),
            ];
            let eq_neg1 = [
                CanonTerm::Binary(
                    VclBinOp::Eq,
                    Box::new(cr.clone()),
                    Box::new(neg1_lit.clone()),
                ),
                CanonTerm::Binary(
                    VclBinOp::Eq,
                    Box::new(neg1_lit.clone()),
                    Box::new(cr.clone()),
                ),
            ];
            for a in &eq_min {
                for b in &eq_neg1 {
                    let and_ab = CanonTerm::If(
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                        Box::new(false_lit.clone()),
                    );
                    let and_ba = CanonTerm::If(
                        Box::new(b.clone()),
                        Box::new(a.clone()),
                        Box::new(false_lit.clone()),
                    );
                    if is_provably_bool_canon(&and_ab, false, self)
                        || is_provably_bool_canon(&and_ba, false, self)
                    {
                        return true;
                    }
                }
            }

            let ne_min = [
                CanonTerm::Binary(
                    VclBinOp::Ne,
                    Box::new(cl.clone()),
                    Box::new(min_lit.clone()),
                ),
                CanonTerm::Binary(VclBinOp::Ne, Box::new(min_lit), Box::new(cl.clone())),
            ];
            let ne_neg1 = [
                CanonTerm::Binary(
                    VclBinOp::Ne,
                    Box::new(cr.clone()),
                    Box::new(neg1_lit.clone()),
                ),
                CanonTerm::Binary(VclBinOp::Ne, Box::new(neg1_lit), Box::new(cr.clone())),
            ];
            for a in &ne_min {
                for b in &ne_neg1 {
                    let or_ab = CanonTerm::If(
                        Box::new(a.clone()),
                        Box::new(true_lit.clone()),
                        Box::new(b.clone()),
                    );
                    let or_ba = CanonTerm::If(
                        Box::new(b.clone()),
                        Box::new(true_lit.clone()),
                        Box::new(a.clone()),
                    );
                    if is_provably_bool_canon(&or_ab, true, self)
                        || is_provably_bool_canon(&or_ba, true, self)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub(crate) fn is_nonzero_canon(&self, canon: &CanonTerm) -> bool {
        match canon {
            CanonTerm::Lit(VclValue::Int(n)) => !n.is_zero(),
            CanonTerm::Lit(VclValue::I64(i)) => *i != 0,
            CanonTerm::Lit(VclValue::U64(u)) => *u != 0,
            CanonTerm::Lit(VclValue::U32(u)) => *u != 0,
            CanonTerm::Lit(VclValue::U8(u)) => *u != 0,
            CanonTerm::Lit(_) => false,
            other => {
                self.nonzero.contains(other)
                    || self.fixed_lower.get(other).is_some_and(|&lo| lo >= 1)
                    || self.fixed_upper.get(other).is_some_and(|&hi| hi <= -1)
            }
        }
    }

    pub(crate) fn is_nonzero(&self, term: &VclTerm) -> bool {
        CanonTerm::from_term(term, &self.alias_env)
            .is_some_and(|canon| self.is_nonzero_canon(&canon))
    }

    pub(crate) fn is_provably_true(&self, cond: &VclTerm) -> bool {
        is_provably_bool(cond, true, &CanonEnv::Caller(&self.alias_env), self)
    }

    pub(crate) fn is_provably_false(&self, cond: &VclTerm) -> bool {
        is_provably_bool(cond, false, &CanonEnv::Caller(&self.alias_env), self)
    }

    pub(crate) fn with_true_cond(&self, cond: &VclTerm) -> Self {
        let mut next = self.clone();
        extract_facts(cond, true, &mut next);
        next
    }

    pub(crate) fn with_false_cond(&self, cond: &VclTerm) -> Self {
        let mut next = self.clone();
        extract_facts(cond, false, &mut next);
        next
    }
}

fn is_zero_num_term(term: &CanonTerm) -> bool {
    matches!(term, CanonTerm::Lit(VclValue::Int(n)) if n.is_zero())
        || matches!(
            term,
            CanonTerm::Lit(
                VclValue::I64(0) | VclValue::U64(0) | VclValue::U32(0) | VclValue::U8(0)
            )
        )
}

fn eval_lit_binop(op: VclBinOp, lv: &VclValue, rv: &VclValue) -> Option<bool> {
    match (op, lv, rv) {
        (VclBinOp::Eq, a, b) if a.ty() == b.ty() => Some(a == b),
        (VclBinOp::Ne, a, b) if a.ty() == b.ty() => Some(a != b),
        (VclBinOp::Lt, VclValue::Int(a), VclValue::Int(b)) => Some(a < b),
        (VclBinOp::Le, VclValue::Int(a), VclValue::Int(b)) => Some(a <= b),
        (VclBinOp::Gt, VclValue::Int(a), VclValue::Int(b)) => Some(a > b),
        (VclBinOp::Ge, VclValue::Int(a), VclValue::Int(b)) => Some(a >= b),
        (op @ (VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge), l, r) => {
            let (a, lk) = fixed_val_as_i128_kind(l)?;
            let (b, rk) = fixed_val_as_i128_kind(r)?;
            if lk != rk {
                return None;
            }
            Some(match op {
                VclBinOp::Lt => a < b,
                VclBinOp::Le => a <= b,
                VclBinOp::Gt => a > b,
                VclBinOp::Ge => a >= b,
                _ => unreachable!(),
            })
        }
        _ => None,
    }
}

fn insert_nonzero(facts: &mut PathFacts, term: CanonTerm) {
    if !matches!(term, CanonTerm::Lit(_)) {
        facts.nonzero.insert(term);
    }
}

fn extract_canon_facts(canon: &CanonTerm, when_true: bool, facts: &mut PathFacts) {
    if !matches!(canon, CanonTerm::Lit(_)) {
        if when_true {
            facts.known_true.insert(canon.clone());
        } else {
            facts.known_false.insert(canon.clone());
        }
    }
    match canon {
        CanonTerm::Unary(VclUnaryOp::Not, inner) => {
            extract_canon_facts(inner, !when_true, facts);
        }
        CanonTerm::Binary(op, cl, cr) => {
            let eff_op = if when_true {
                Some(*op)
            } else {
                match op {
                    VclBinOp::Eq => Some(VclBinOp::Ne),
                    VclBinOp::Ne => Some(VclBinOp::Eq),
                    VclBinOp::Lt => Some(VclBinOp::Ge),
                    VclBinOp::Le => Some(VclBinOp::Gt),
                    VclBinOp::Gt => Some(VclBinOp::Le),
                    VclBinOp::Ge => Some(VclBinOp::Lt),
                    _ => None,
                }
            };
            match eff_op {
                Some(VclBinOp::Ne) => {
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cr.as_ref() {
                        extract_canon_facts(cl, !*b, facts);
                    } else if let CanonTerm::Lit(VclValue::Bool(b)) = cl.as_ref() {
                        extract_canon_facts(cr, !*b, facts);
                    }
                    if is_zero_num_term(cr) {
                        insert_nonzero(facts, (**cl).clone());
                    } else if is_zero_num_term(cl) {
                        insert_nonzero(facts, (**cr).clone());
                    }
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        if k == kind.min_i128() {
                            facts.tighten_fixed_lower((**cl).clone(), k + 1, kind);
                        } else if k == kind.max_i128() {
                            facts.tighten_fixed_upper((**cl).clone(), k - 1, kind);
                        }
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        if k == kind.min_i128() {
                            facts.tighten_fixed_lower((**cr).clone(), k + 1, kind);
                        } else if k == kind.max_i128() {
                            facts.tighten_fixed_upper((**cr).clone(), k - 1, kind);
                        }
                    }
                }
                Some(VclBinOp::Eq) => {
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cr.as_ref() {
                        extract_canon_facts(cl, *b, facts);
                    } else if let CanonTerm::Lit(VclValue::Bool(b)) = cl.as_ref() {
                        extract_canon_facts(cr, *b, facts);
                    }
                    facts.ge_pairs.insert(((**cl).clone(), (**cr).clone()));
                    facts.ge_pairs.insert(((**cr).clone(), (**cl).clone()));
                    if facts.is_nonzero_canon(cr) {
                        insert_nonzero(facts, (**cl).clone());
                    }
                    if facts.is_nonzero_canon(cl) {
                        insert_nonzero(facts, (**cr).clone());
                    }
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_lower((**cl).clone(), k, kind);
                        facts.tighten_fixed_upper((**cl).clone(), k, kind);
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_lower((**cr).clone(), k, kind);
                        facts.tighten_fixed_upper((**cr).clone(), k, kind);
                    }
                    if let (CanonTerm::Var(v), CanonTerm::Lit(_)) = (cl.as_ref(), cr.as_ref()) {
                        facts.alias_env.entry(*v).or_insert_with(|| (**cr).clone());
                    } else if let (CanonTerm::Lit(_), CanonTerm::Var(v)) =
                        (cl.as_ref(), cr.as_ref())
                    {
                        facts.alias_env.entry(*v).or_insert_with(|| (**cl).clone());
                    }
                }
                Some(VclBinOp::Ge) => {
                    facts.ge_pairs.insert(((**cl).clone(), (**cr).clone()));
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_lower((**cl).clone(), k, kind);
                        if k >= 1 {
                            insert_nonzero(facts, (**cl).clone());
                        }
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_upper((**cr).clone(), k, kind);
                        if k <= -1 {
                            insert_nonzero(facts, (**cr).clone());
                        }
                    }
                }
                Some(VclBinOp::Gt) => {
                    facts.ge_pairs.insert(((**cl).clone(), (**cr).clone()));
                    if is_zero_num_term(cr) {
                        insert_nonzero(facts, (**cl).clone());
                    } else if is_zero_num_term(cl) {
                        insert_nonzero(facts, (**cr).clone());
                    }
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                        && let Some(lo) = k.checked_add(1)
                    {
                        facts.tighten_fixed_lower((**cl).clone(), lo, kind);
                        if lo >= 1 {
                            insert_nonzero(facts, (**cl).clone());
                        }
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                        && let Some(hi) = k.checked_sub(1)
                    {
                        facts.tighten_fixed_upper((**cr).clone(), hi, kind);
                        if hi <= -1 {
                            insert_nonzero(facts, (**cr).clone());
                        }
                    }
                }
                Some(VclBinOp::Le) => {
                    facts.ge_pairs.insert(((**cr).clone(), (**cl).clone()));
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_upper((**cl).clone(), k, kind);
                        if k <= -1 {
                            insert_nonzero(facts, (**cl).clone());
                        }
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                    {
                        facts.tighten_fixed_lower((**cr).clone(), k, kind);
                        if k >= 1 {
                            insert_nonzero(facts, (**cr).clone());
                        }
                    }
                }
                Some(VclBinOp::Lt) => {
                    facts.ge_pairs.insert(((**cr).clone(), (**cl).clone()));
                    if is_zero_num_term(cr) {
                        insert_nonzero(facts, (**cl).clone());
                    } else if is_zero_num_term(cl) {
                        insert_nonzero(facts, (**cr).clone());
                    }
                    if let CanonTerm::Lit(lv) = cr.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                        && let Some(hi) = k.checked_sub(1)
                    {
                        facts.tighten_fixed_upper((**cl).clone(), hi, kind);
                        if hi <= -1 {
                            insert_nonzero(facts, (**cl).clone());
                        }
                    }
                    if let CanonTerm::Lit(lv) = cl.as_ref()
                        && let Some((k, kind)) = fixed_val_as_i128_kind(lv)
                        && let Some(lo) = k.checked_add(1)
                    {
                        facts.tighten_fixed_lower((**cr).clone(), lo, kind);
                        if lo >= 1 {
                            insert_nonzero(facts, (**cr).clone());
                        }
                    }
                }
                _ => {}
            }
        }
        CanonTerm::If(inner_c, then_b, else_b) => {
            let then_is_true = **then_b == CanonTerm::Lit(VclValue::Bool(true));
            let then_is_false = **then_b == CanonTerm::Lit(VclValue::Bool(false));
            let else_is_true = **else_b == CanonTerm::Lit(VclValue::Bool(true));
            let else_is_false = **else_b == CanonTerm::Lit(VclValue::Bool(false));
            if else_is_false {
                if when_true {
                    extract_canon_facts(inner_c, true, facts);
                    extract_canon_facts(then_b, true, facts);
                } else if then_is_true {
                    extract_canon_facts(inner_c, false, facts);
                } else if is_provably_bool_canon(inner_c, true, facts) {
                    extract_canon_facts(then_b, false, facts);
                } else if is_provably_bool_canon(then_b, true, facts) {
                    extract_canon_facts(inner_c, false, facts);
                }
            } else if then_is_true {
                if !when_true {
                    extract_canon_facts(inner_c, false, facts);
                    extract_canon_facts(else_b, false, facts);
                } else if is_provably_bool_canon(inner_c, false, facts) {
                    extract_canon_facts(else_b, true, facts);
                } else if is_provably_bool_canon(else_b, false, facts) {
                    extract_canon_facts(inner_c, true, facts);
                }
            } else if then_is_false && else_is_true {
                extract_canon_facts(inner_c, !when_true, facts);
            } else if is_provably_bool_canon(inner_c, true, facts) {
                extract_canon_facts(then_b, when_true, facts);
            } else if is_provably_bool_canon(inner_c, false, facts) {
                extract_canon_facts(else_b, when_true, facts);
            }
        }
        _ => {}
    }
}

fn is_term_bool_lit(term: &VclTerm, expected: bool, env: &CanonEnv<'_>) -> bool {
    matches!(term, VclTerm::Lit { value: VclValue::Bool(b), .. } if *b == expected)
        || CanonTerm::from_term_env(term, env) == Some(CanonTerm::Lit(VclValue::Bool(expected)))
}

fn extract_facts(cond: &VclTerm, when_true: bool, facts: &mut PathFacts) {
    if let Some(canon) = CanonTerm::from_term(cond, &facts.alias_env)
        && !matches!(canon, CanonTerm::Lit(_))
    {
        if when_true {
            facts.known_true.insert(canon);
        } else {
            facts.known_false.insert(canon);
        }
    }
    match cond {
        VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr,
            ..
        } => {
            extract_facts(expr, !when_true, facts);
        }
        VclTerm::If {
            cond: inner_c,
            then_branch,
            else_branch,
            ..
        } => {
            let env = CanonEnv::Caller(&facts.alias_env);
            let then_is_true = is_term_bool_lit(then_branch, true, &env);
            let then_is_false = is_term_bool_lit(then_branch, false, &env);
            let else_is_true = is_term_bool_lit(else_branch, true, &env);
            let else_is_false = is_term_bool_lit(else_branch, false, &env);

            if else_is_false {
                if when_true {
                    extract_facts(inner_c, true, facts);
                    extract_facts(then_branch, true, facts);
                } else if then_is_true {
                    extract_facts(inner_c, false, facts);
                } else if facts.is_provably_true(inner_c) {
                    extract_facts(then_branch, false, facts);
                } else if facts.is_provably_true(then_branch) {
                    extract_facts(inner_c, false, facts);
                }
            } else if then_is_true {
                if !when_true {
                    extract_facts(inner_c, false, facts);
                    extract_facts(else_branch, false, facts);
                } else if facts.is_provably_false(inner_c) {
                    extract_facts(else_branch, true, facts);
                } else if facts.is_provably_false(else_branch) {
                    extract_facts(inner_c, true, facts);
                }
            } else if then_is_false && else_is_true {
                extract_facts(inner_c, !when_true, facts);
            } else if facts.is_provably_true(inner_c) {
                extract_facts(then_branch, when_true, facts);
            } else if facts.is_provably_false(inner_c) {
                extract_facts(else_branch, when_true, facts);
            }
        }
        _ => {
            if let Some(canon) = CanonTerm::from_term(cond, &facts.alias_env) {
                extract_canon_facts(&canon, when_true, facts);
            }
        }
    }
}

pub(crate) fn collect_pattern_vars(pat: &VclPattern, out: &mut BTreeSet<VarId>) {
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

pub(crate) fn inject_checked_term_facts(
    checked_term: &VclTerm,
    _inner_ty: &VclType,
    pred: DefId,
    reg: &TypeRegistry<'_>,
    facts: &mut PathFacts,
) {
    let cv = VclTerm::CheckedValue {
        expr: Box::new(checked_term.clone()),
        origin: None,
    };
    let pred_call = VclTerm::Call {
        callee: pred,
        args: vec![cv.clone()],
        origin: None,
    };
    extract_facts(&pred_call, true, facts);
    if let Some(pred_def) = reg.defs.get(&pred)
        && pred_def.params.len() == 1
    {
        let param_var = pred_def.params[0].0;
        if let Ok(subst_body) = crate::proof::try_subst_term(&pred_def.body, param_var, &cv) {
            extract_facts(&subst_body, true, facts);
        }
    }
}

pub(crate) type RegistryAndTopo<'a> = (TypeRegistry<'a>, Vec<DefId>, BTreeMap<DefId, Vec<DefId>>);

pub(crate) fn build_registry_and_topo(env: &VclEnv) -> Result<RegistryAndTopo<'_>, KernelError> {
    let mut structs = BTreeMap::new();
    for s in &env.structs {
        if structs.insert(s.id, s).is_some() {
            return Err(KernelError::DuplicateTypeDecl {
                kind: "struct",
                id: s.id.0,
            });
        }
    }
    let mut enums = BTreeMap::new();
    for e in &env.enums {
        if enums.insert(e.id, e).is_some() {
            return Err(KernelError::DuplicateTypeDecl {
                kind: "enum",
                id: e.id.0,
            });
        }
    }
    let mut raw_defs = BTreeMap::new();
    for def in &env.defs {
        if raw_defs.insert(def.id, def).is_some() {
            return Err(KernelError::DuplicateDefId { id: def.id });
        }
    }

    let reg = TypeRegistry {
        structs,
        enums,
        defs: raw_defs,
        admitted_env: None,
        extra_checked_schemas: Vec::new(),
    };

    for s in reg.structs.values() {
        for (_, fty) in &s.fields {
            reg.validate_type(fty)?;
        }
    }
    for e in reg.enums.values() {
        for (_, pty) in &e.variants {
            if let Some(t) = pty {
                reg.validate_type(t)?;
            }
        }
    }

    // 1. Check call-graph & predicate-dependency acyclicity via 3-color DFS.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        White,
        Gray,
        Black,
    }
    let mut dep_map: BTreeMap<DefId, Vec<DefId>> = BTreeMap::new();
    for (&id, def) in &reg.defs {
        let mut deps = Vec::new();
        collect_def_deps(def, &reg, &mut deps);
        dep_map.insert(id, deps);
    }

    let mut colors: BTreeMap<DefId, Color> = reg.defs.keys().map(|&k| (k, Color::White)).collect();
    let mut stack: Vec<DefId> = Vec::new();
    let mut topo_order: Vec<DefId> = Vec::with_capacity(reg.defs.len());

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        u: DefId,
        defs: &BTreeMap<DefId, &VclDef>,
        dep_map: &BTreeMap<DefId, Vec<DefId>>,
        colors: &mut BTreeMap<DefId, Color>,
        stack: &mut Vec<DefId>,
        topo_order: &mut Vec<DefId>,
    ) -> Result<(), KernelError> {
        colors.insert(u, Color::Gray);
        stack.push(u);
        if !defs.contains_key(&u) {
            return Err(KernelError::UnknownDefinition { id: u });
        }
        for &v in &dep_map[&u] {
            if !defs.contains_key(&v) {
                return Err(KernelError::UnknownDefinition { id: v });
            }
            match colors[&v] {
                Color::White => dfs(v, defs, dep_map, colors, stack, topo_order)?,
                Color::Gray => {
                    let pos = stack.iter().position(|&x| x == v).unwrap_or(0);
                    let mut cycle: Vec<String> = stack[pos..]
                        .iter()
                        .map(|id| defs[id].name.clone())
                        .collect();
                    cycle.push(defs[&v].name.clone());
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

    for &id in reg.defs.keys() {
        if colors[&id] == Color::White {
            dfs(
                id,
                &reg.defs,
                &dep_map,
                &mut colors,
                &mut stack,
                &mut topo_order,
            )?;
        }
    }

    Ok((reg, topo_order, dep_map))
}

pub(crate) fn prepare_def_scope_and_base_facts(
    def: &VclDef,
    reg: &TypeRegistry<'_>,
) -> Result<(BTreeMap<VarId, VclType>, PathFacts), KernelError> {
    reg.validate_type(&def.ret_ty)?;
    let mut scope = BTreeMap::new();
    let mut base_facts = PathFacts::default();
    for (var_id, _, ty) in &def.params {
        reg.validate_type(ty)?;
        if scope.insert(*var_id, ty.clone()).is_some() {
            return Err(KernelError::DuplicateParamVar {
                def: def.name.clone(),
                var: *var_id,
            });
        }
        if let VclType::Checked { inner, pred } = ty {
            inject_checked_term_facts(&VclTerm::var(*var_id), inner, *pred, reg, &mut base_facts);
        }
    }
    Ok((scope, base_facts))
}

/// Independently validate types, call-graph acyclicity, pattern exhaustiveness, domain obligations, and digests.
pub fn admit_env(env: &VclEnv) -> Result<AdmittedEnv, KernelError> {
    let (reg, topo_order, _) = build_registry_and_topo(env)?;
    let empty_verified = BTreeSet::new();

    let mut partial_admitted = AdmittedEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: reg.structs.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        enums: reg.enums.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        defs: BTreeMap::new(),
        env_digest: String::new(),
    };
    let mut def_digests: BTreeMap<DefId, String> = BTreeMap::new();

    for id in topo_order {
        let def = reg.defs[&id];
        let reg_with_adm = reg.with_admitted(&partial_admitted);
        let (scope, mut base_facts) = prepare_def_scope_and_base_facts(def, &reg_with_adm)?;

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
            check_domain_with_sites(
                &def.name,
                req,
                &scope,
                &base_facts,
                &reg_with_adm,
                Some(def.id),
                &empty_verified,
                Some(&partial_admitted),
                false,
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
        check_domain_with_sites(
            &def.name,
            &def.body,
            &scope,
            &base_facts,
            &reg_with_adm,
            Some(def.id),
            &empty_verified,
            Some(&partial_admitted),
            false,
        )?;

        let digest = compute_def_digest(def, &def_digests, &reg);
        def_digests.insert(id, digest.clone());
        partial_admitted.defs.insert(
            id,
            AdmittedDef {
                def: (*def).clone(),
                digest,
            },
        );
    }

    partial_admitted.env_digest = compute_env_digest(env, &reg, &def_digests);
    Ok(partial_admitted)
}

/// Perform structural, type, acyclicity, and non-`CheckedConstruct` domain validation,
/// computing deterministic per-definition digests and `env_digest` in topological order
/// WITHOUT failing on `UnresolvedCheckedConstruct` (for pre-validating `--cert` before proof replay).
pub fn compute_vcl_env_digests(
    env: &VclEnv,
) -> Result<(BTreeMap<DefId, String>, String), KernelError> {
    let (reg, topo_order, dep_map) = build_registry_and_topo(env)?;
    let empty_verified = BTreeSet::new();

    let mut partial_admitted = AdmittedEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: reg.structs.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        enums: reg.enums.iter().map(|(&k, &v)| (k, v.clone())).collect(),
        defs: BTreeMap::new(),
        env_digest: String::new(),
    };
    let mut def_digests: BTreeMap<DefId, String> = BTreeMap::new();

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
        let mut had_unproved = false;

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
            if check_domain_with_sites(
                &def.name,
                req,
                &scope,
                &base_facts,
                &reg_for_def,
                Some(def.id),
                &empty_verified,
                prefix_opt,
                false,
            )
            .is_err()
            {
                check_domain_with_sites(
                    &def.name,
                    req,
                    &scope,
                    &base_facts,
                    &reg_for_def,
                    Some(def.id),
                    &empty_verified,
                    prefix_opt,
                    true,
                )?;
                had_unproved = true;
            }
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
        if check_domain_with_sites(
            &def.name,
            &def.body,
            &scope,
            &base_facts,
            &reg_for_def,
            Some(def.id),
            &empty_verified,
            prefix_opt,
            false,
        )
        .is_err()
        {
            check_domain_with_sites(
                &def.name,
                &def.body,
                &scope,
                &base_facts,
                &reg_for_def,
                Some(def.id),
                &empty_verified,
                prefix_opt,
                true,
            )?;
            had_unproved = true;
        }

        let digest = compute_def_digest(def, &def_digests, &reg);
        def_digests.insert(id, digest.clone());
        if deps_admitted && !had_unproved {
            partial_admitted.defs.insert(
                id,
                AdmittedDef {
                    def: (*def).clone(),
                    digest,
                },
            );
        }
    }

    let env_digest = compute_env_digest(env, &reg, &def_digests);
    Ok((def_digests, env_digest))
}

pub(crate) fn value_preds_all_admitted_in_def(def: &VclDef, admitted: &AdmittedEnv) -> bool {
    let mut preds = Vec::new();
    if let Some(req) = &def.requires {
        collect_value_preds_in_term(req, &mut preds);
    }
    collect_value_preds_in_term(&def.body, &mut preds);
    preds.into_iter().all(|p| admitted.defs.contains_key(&p))
}

fn collect_value_preds_in_value(val: &VclValue, out: &mut Vec<DefId>) {
    match val {
        VclValue::Unit
        | VclValue::Bool(_)
        | VclValue::Int(_)
        | VclValue::I64(_)
        | VclValue::U64(_)
        | VclValue::U32(_)
        | VclValue::U8(_)
        | VclValue::Bytes(_) => {}
        VclValue::Tuple(vs)
        | VclValue::List { items: vs, .. }
        | VclValue::Struct { fields: vs, .. } => {
            for v in vs {
                collect_value_preds_in_value(v, out);
            }
        }
        VclValue::Option { value: Some(v), .. }
        | VclValue::Enum {
            payload: Some(v), ..
        }
        | VclValue::Step { payload: v, .. } => collect_value_preds_in_value(v, out),
        VclValue::Option { value: None, .. } | VclValue::Enum { payload: None, .. } => {}
        VclValue::Map { entries, .. } => {
            for (k, v) in entries {
                collect_value_preds_in_value(k, out);
                collect_value_preds_in_value(v, out);
            }
        }
        VclValue::Checked { pred, value, .. } => {
            out.push(*pred);
            collect_value_preds_in_value(value, out);
        }
    }
}

fn collect_value_preds_in_pattern(pat: &VclPattern, out: &mut Vec<DefId>) {
    match pat {
        VclPattern::Wildcard | VclPattern::Bind(_) | VclPattern::OptionNone => {}
        VclPattern::Lit(v) => collect_value_preds_in_value(v, out),
        VclPattern::Tuple(ps) => {
            for p in ps {
                collect_value_preds_in_pattern(p, out);
            }
        }
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            collect_value_preds_in_pattern(p, out);
        }
        VclPattern::EnumVariant {
            payload: Some(p), ..
        } => collect_value_preds_in_pattern(p, out),
        VclPattern::EnumVariant { payload: None, .. } => {}
    }
}

fn collect_value_preds_in_term(root: &VclTerm, out: &mut Vec<DefId>) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::Lit { value, .. } => collect_value_preds_in_value(value, out),
            VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {}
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
                    collect_value_preds_in_pattern(&arm.pattern, out);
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
}

fn collect_type_deps(
    ty: &VclType,
    reg: Option<&TypeRegistry<'_>>,
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    out: &mut Vec<DefId>,
) {
    match ty {
        VclType::Unit
        | VclType::Bool
        | VclType::Int
        | VclType::I64
        | VclType::U64
        | VclType::U32
        | VclType::U8
        | VclType::Bytes => {}
        VclType::Tuple(ts) => {
            for t in ts {
                collect_type_deps(t, reg, visited_structs, visited_enums, out);
            }
        }
        VclType::Option(t) | VclType::List(t) => {
            collect_type_deps(t, reg, visited_structs, visited_enums, out);
        }
        VclType::Map(k, v) => {
            collect_type_deps(k, reg, visited_structs, visited_enums, out);
            collect_type_deps(v, reg, visited_structs, visited_enums, out);
        }
        VclType::Step { ret_ty, state_ty } => {
            collect_type_deps(ret_ty, reg, visited_structs, visited_enums, out);
            collect_type_deps(state_ty, reg, visited_structs, visited_enums, out);
        }
        VclType::Checked { inner, pred } => {
            out.push(*pred);
            collect_type_deps(inner, reg, visited_structs, visited_enums, out);
        }
        VclType::Struct(sid) => {
            if let Some(r) = reg
                && visited_structs.insert(*sid)
                && let Some(s) = r.structs.get(sid)
            {
                for (_, fty) in &s.fields {
                    collect_type_deps(fty, reg, visited_structs, visited_enums, out);
                }
            }
        }
        VclType::Enum(eid) => {
            if let Some(r) = reg
                && visited_enums.insert(*eid)
                && let Some(e) = r.enums.get(eid)
            {
                for (_, pty) in &e.variants {
                    if let Some(t) = pty {
                        collect_type_deps(t, reg, visited_structs, visited_enums, out);
                    }
                }
            }
        }
    }
}

fn collect_value_deps(
    val: &VclValue,
    reg: Option<&TypeRegistry<'_>>,
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    out: &mut Vec<DefId>,
) {
    match val {
        VclValue::Unit
        | VclValue::Bool(_)
        | VclValue::Int(_)
        | VclValue::I64(_)
        | VclValue::U64(_)
        | VclValue::U32(_)
        | VclValue::U8(_)
        | VclValue::Bytes(_) => {}
        VclValue::Tuple(vs) => {
            for v in vs {
                collect_value_deps(v, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::Option { elem_ty, value } => {
            collect_type_deps(elem_ty, reg, visited_structs, visited_enums, out);
            if let Some(v) = value {
                collect_value_deps(v, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::List { elem_ty, items } => {
            collect_type_deps(elem_ty, reg, visited_structs, visited_enums, out);
            for i in items {
                collect_value_deps(i, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::Map {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_type_deps(key_ty, reg, visited_structs, visited_enums, out);
            collect_type_deps(val_ty, reg, visited_structs, visited_enums, out);
            for (k, v) in entries {
                collect_value_deps(k, reg, visited_structs, visited_enums, out);
                collect_value_deps(v, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::Struct { id, fields } => {
            collect_type_deps(
                &VclType::Struct(*id),
                reg,
                visited_structs,
                visited_enums,
                out,
            );
            for f in fields {
                collect_value_deps(f, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::Enum { id, payload, .. } => {
            collect_type_deps(
                &VclType::Enum(*id),
                reg,
                visited_structs,
                visited_enums,
                out,
            );
            if let Some(p) = payload {
                collect_value_deps(p, reg, visited_structs, visited_enums, out);
            }
        }
        VclValue::Step {
            ret_ty,
            state_ty,
            payload,
            ..
        } => {
            collect_type_deps(ret_ty, reg, visited_structs, visited_enums, out);
            collect_type_deps(state_ty, reg, visited_structs, visited_enums, out);
            collect_value_deps(payload, reg, visited_structs, visited_enums, out);
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => {
            out.push(*pred);
            collect_type_deps(inner_ty, reg, visited_structs, visited_enums, out);
            collect_value_deps(value, reg, visited_structs, visited_enums, out);
        }
    }
}

fn collect_pattern_deps(
    pat: &VclPattern,
    reg: Option<&TypeRegistry<'_>>,
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    out: &mut Vec<DefId>,
) {
    match pat {
        VclPattern::Wildcard | VclPattern::Bind(_) | VclPattern::OptionNone => {}
        VclPattern::Lit(v) => collect_value_deps(v, reg, visited_structs, visited_enums, out),
        VclPattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_deps(p, reg, visited_structs, visited_enums, out);
            }
        }
        VclPattern::OptionSome(p) | VclPattern::StepContinue(p) | VclPattern::StepReturn(p) => {
            collect_pattern_deps(p, reg, visited_structs, visited_enums, out);
        }
        VclPattern::EnumVariant {
            enum_id, payload, ..
        } => {
            collect_type_deps(
                &VclType::Enum(*enum_id),
                reg,
                visited_structs,
                visited_enums,
                out,
            );
            if let Some(p) = payload {
                collect_pattern_deps(p, reg, visited_structs, visited_enums, out);
            }
        }
    }
}

pub(crate) fn collect_def_deps(def: &VclDef, reg: &TypeRegistry<'_>, out: &mut Vec<DefId>) {
    let mut visited_structs = BTreeSet::new();
    let mut visited_enums = BTreeSet::new();
    for (_, _, ty) in &def.params {
        collect_type_deps(ty, Some(reg), &mut visited_structs, &mut visited_enums, out);
    }
    collect_type_deps(
        &def.ret_ty,
        Some(reg),
        &mut visited_structs,
        &mut visited_enums,
        out,
    );
    if let Some(req) = &def.requires {
        collect_term_deps(
            req,
            Some(reg),
            &mut visited_structs,
            &mut visited_enums,
            out,
        );
    }
    collect_term_deps(
        &def.body,
        Some(reg),
        &mut visited_structs,
        &mut visited_enums,
        out,
    );
}

pub(crate) fn collect_callees(root: &VclTerm, out: &mut Vec<DefId>) {
    let mut visited_structs = BTreeSet::new();
    let mut visited_enums = BTreeSet::new();
    collect_term_deps(root, None, &mut visited_structs, &mut visited_enums, out);
}

fn collect_term_deps(
    root: &VclTerm,
    reg: Option<&TypeRegistry<'_>>,
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    out: &mut Vec<DefId>,
) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::Lit { value, .. } => {
                collect_value_deps(value, reg, visited_structs, visited_enums, out);
            }
            VclTerm::Var { .. } => {}
            VclTerm::NoneLit { elem_ty, .. } => {
                collect_type_deps(elem_ty, reg, visited_structs, visited_enums, out);
            }
            VclTerm::Let { ty, val, body, .. } => {
                collect_type_deps(ty, reg, visited_structs, visited_enums, out);
                stack.push(body);
                stack.push(val);
            }
            VclTerm::SomeLit { elem_ty, value, .. } => {
                collect_type_deps(elem_ty, reg, visited_structs, visited_enums, out);
                stack.push(value);
            }
            VclTerm::StepContinue {
                ret_ty,
                state_ty,
                state: expr,
                ..
            }
            | VclTerm::StepReturn {
                ret_ty,
                state_ty,
                value: expr,
                ..
            } => {
                collect_type_deps(ret_ty, reg, visited_structs, visited_enums, out);
                collect_type_deps(state_ty, reg, visited_structs, visited_enums, out);
                stack.push(expr);
            }
            VclTerm::CheckedCheck {
                inner_ty,
                pred,
                expr,
                ..
            }
            | VclTerm::CheckedFromProved {
                inner_ty,
                pred,
                expr,
                ..
            } => {
                out.push(*pred);
                collect_type_deps(inner_ty, reg, visited_structs, visited_enums, out);
                stack.push(expr);
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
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
            VclTerm::Call { callee, args, .. } => {
                out.push(*callee);
                for a in args.iter().rev() {
                    stack.push(a);
                }
            }
            VclTerm::TupleLit { items, .. } => {
                for i in items.iter().rev() {
                    stack.push(i);
                }
            }
            VclTerm::ListLit { elem_ty, items, .. } => {
                collect_type_deps(elem_ty, reg, visited_structs, visited_enums, out);
                for i in items.iter().rev() {
                    stack.push(i);
                }
            }
            VclTerm::StructLit { id, fields, .. } => {
                collect_type_deps(
                    &VclType::Struct(*id),
                    reg,
                    visited_structs,
                    visited_enums,
                    out,
                );
                for i in fields.iter().rev() {
                    stack.push(i);
                }
            }
            VclTerm::MapLit {
                key_ty,
                val_ty,
                entries,
                ..
            } => {
                collect_type_deps(key_ty, reg, visited_structs, visited_enums, out);
                collect_type_deps(val_ty, reg, visited_structs, visited_enums, out);
                for (k, v) in entries.iter().rev() {
                    stack.push(v);
                    stack.push(k);
                }
            }
            VclTerm::EnumLit { id, payload, .. } => {
                collect_type_deps(
                    &VclType::Enum(*id),
                    reg,
                    visited_structs,
                    visited_enums,
                    out,
                );
                if let Some(p) = payload {
                    stack.push(p);
                }
            }
            VclTerm::Match {
                scrutinee, arms, ..
            } => {
                for arm in arms.iter().rev() {
                    collect_pattern_deps(&arm.pattern, reg, visited_structs, visited_enums, out);
                    stack.push(&arm.body);
                    if let Some(g) = &arm.guard {
                        stack.push(g);
                    }
                }
                stack.push(scrutinee);
            }
            VclTerm::Container { op, .. } => match op {
                VclContainerOp::ListConcat { lhs, rhs } => {
                    stack.push(rhs);
                    stack.push(lhs);
                }
                VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                    stack.push(list);
                }
                VclContainerOp::ListGet { list, index } => {
                    stack.push(index);
                    stack.push(list);
                }
                VclContainerOp::ListContains { list, elem }
                | VclContainerOp::ListPush { list, elem } => {
                    stack.push(elem);
                    stack.push(list);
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
                    stack.push(key);
                    stack.push(map);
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
                step_def,
                env_args,
                ..
            }
            | VclTerm::ListFold {
                coll,
                init,
                step_def,
                env_args,
                ..
            } => {
                out.push(*step_def);
                for a in env_args.iter().rev() {
                    stack.push(a);
                }
                stack.push(init);
                stack.push(coll);
            }
            VclTerm::ListMap {
                list,
                map_def: target_def,
                env_args,
                ..
            }
            | VclTerm::ListFilter {
                list,
                pred_def: target_def,
                env_args,
                ..
            } => {
                out.push(*target_def);
                for a in env_args.iter().rev() {
                    stack.push(a);
                }
                stack.push(list);
            }
            VclTerm::MapMapValues {
                map,
                map_def,
                env_args,
                ..
            } => {
                out.push(*map_def);
                for a in env_args.iter().rev() {
                    stack.push(a);
                }
                stack.push(map);
            }
        }
    }
}

pub(crate) fn typecheck_term(
    root: &VclTerm,
    initial_scope: &BTreeMap<VarId, VclType>,
    reg: &TypeRegistry<'_>,
    context: &str,
) -> Result<VclType, KernelError> {
    enum TcWork<'a> {
        Eval(&'a VclTerm),
        RestoreScope(Vec<(VarId, Option<VclType>)>),
        LetEnterBody {
            var: VarId,
            ty: &'a VclType,
            body: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
        FinishUnary {
            op: VclUnaryOp,
            origin: &'a Option<SourceOrigin>,
        },
        FinishBinary {
            op: VclBinOp,
            origin: &'a Option<SourceOrigin>,
        },
        FinishIf {
            cond_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
        FinishCall {
            callee: DefId,
            args: &'a [VclTerm],
            origin: &'a Option<SourceOrigin>,
        },
        FinishTupleLit(usize),
        FinishTupleProj {
            index: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishSomeLit {
            elem_ty: &'a VclType,
            origin: &'a Option<SourceOrigin>,
        },
        FinishListLit {
            elem_ty: &'a VclType,
            items: &'a [VclTerm],
            origin: &'a Option<SourceOrigin>,
        },
        FinishListCons {
            head_origin: Option<SourceOrigin>,
            tail_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
        FinishMapLit {
            key_ty: &'a VclType,
            val_ty: &'a VclType,
            entries: &'a [(VclTerm, VclTerm)],
            origin: &'a Option<SourceOrigin>,
        },
        FinishStructLit {
            id: StructId,
            fields: &'a [VclTerm],
            origin: &'a Option<SourceOrigin>,
        },
        FinishFieldProj {
            field_idx: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishEnumPayload {
            id: EnumId,
            variant_idx: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishStepContinue {
            ret_ty: &'a VclType,
            state_ty: &'a VclType,
            origin: &'a Option<SourceOrigin>,
        },
        FinishStepReturn {
            ret_ty: &'a VclType,
            state_ty: &'a VclType,
            origin: &'a Option<SourceOrigin>,
        },
        MatchAfterScrut {
            arms: &'a [VclMatchArm],
            origin: &'a Option<SourceOrigin>,
        },
        MatchEnterArm {
            scrut_ty: VclType,
            arm: &'a VclMatchArm,
            origin: &'a Option<SourceOrigin>,
        },
        MatchCheckGuard {
            origin: Option<SourceOrigin>,
        },
        MatchMerge {
            arms: &'a [VclMatchArm],
            origin: &'a Option<SourceOrigin>,
        },
        FinishContainer {
            op: &'a VclContainerOp,
            origin: &'a Option<SourceOrigin>,
        },
        FinishFoldUntil {
            step_def: DefId,
            env_len: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishListFold {
            step_def: DefId,
            env_len: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishListMap {
            map_def: DefId,
            env_len: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishListFilter {
            pred_def: DefId,
            env_len: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishMapMapValues {
            map_def: DefId,
            env_len: usize,
            origin: &'a Option<SourceOrigin>,
        },
        FinishCheckedCheck {
            inner_ty: &'a VclType,
            pred: DefId,
            expr_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
        FinishCheckedFromProved {
            inner_ty: &'a VclType,
            pred: DefId,
            expr_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
        FinishCheckedValue {
            expr_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
        FinishIntCast {
            from_ty: &'a VclType,
            to_ty: &'a VclType,
            checked: bool,
            expr_origin: Option<SourceOrigin>,
            origin: &'a Option<SourceOrigin>,
        },
    }

    let mut scope = initial_scope.clone();
    let mut vals: Vec<VclType> = Vec::new();
    let mut work: Vec<TcWork<'_>> = vec![TcWork::Eval(root)];

    while let Some(task) = work.pop() {
        match task {
            TcWork::RestoreScope(saved) => {
                for (vid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(t) => {
                            scope.insert(vid, t);
                        }
                        None => {
                            scope.remove(&vid);
                        }
                    }
                }
            }
            TcWork::Eval(term) => match term {
                VclTerm::Lit { value, origin } => {
                    let ty =
                        reg.check_value(value, None, &format!("literal in {context}"), origin)?;
                    vals.push(ty);
                }
                VclTerm::Var { id, .. } => {
                    let ty =
                        scope
                            .get(id)
                            .cloned()
                            .ok_or_else(|| KernelError::UnboundVariable {
                                context: context.to_string(),
                                var: *id,
                            })?;
                    vals.push(ty);
                }
                VclTerm::Let {
                    var,
                    ty,
                    val,
                    body,
                    origin,
                } => {
                    reg.validate_type(ty)?;
                    work.push(TcWork::LetEnterBody {
                        var: *var,
                        ty,
                        body,
                        origin,
                    });
                    work.push(TcWork::Eval(val));
                }
                VclTerm::Unary { op, expr, origin } => {
                    work.push(TcWork::FinishUnary { op: *op, origin });
                    work.push(TcWork::Eval(expr));
                }
                VclTerm::Binary {
                    op,
                    lhs,
                    rhs,
                    origin,
                } => {
                    work.push(TcWork::FinishBinary { op: *op, origin });
                    work.push(TcWork::Eval(rhs));
                    work.push(TcWork::Eval(lhs));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    origin,
                } => {
                    work.push(TcWork::FinishIf {
                        cond_origin: cond.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(else_branch));
                    work.push(TcWork::Eval(then_branch));
                    work.push(TcWork::Eval(cond));
                }
                VclTerm::Call {
                    callee,
                    args,
                    origin,
                } => {
                    let def = reg
                        .defs
                        .get(callee)
                        .ok_or(KernelError::UnknownDefinition { id: *callee })?;
                    if args.len() != def.params.len() {
                        return Err(KernelError::ArityMismatch {
                            callee: def.name.clone(),
                            expected: def.params.len(),
                            actual: args.len(),
                        });
                    }
                    work.push(TcWork::FinishCall {
                        callee: *callee,
                        args,
                        origin,
                    });
                    for a in args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                }
                VclTerm::TupleLit { items, .. } => {
                    work.push(TcWork::FinishTupleLit(items.len()));
                    for i in items.iter().rev() {
                        work.push(TcWork::Eval(i));
                    }
                }
                VclTerm::TupleProj {
                    tuple,
                    index,
                    origin,
                } => {
                    work.push(TcWork::FinishTupleProj {
                        index: *index,
                        origin,
                    });
                    work.push(TcWork::Eval(tuple));
                }
                VclTerm::SomeLit {
                    elem_ty,
                    value,
                    origin,
                } => {
                    reg.validate_type(elem_ty)?;
                    work.push(TcWork::FinishSomeLit { elem_ty, origin });
                    work.push(TcWork::Eval(value));
                }
                VclTerm::NoneLit { elem_ty, .. } => {
                    reg.validate_type(elem_ty)?;
                    vals.push(VclType::Option(Box::new(elem_ty.clone())));
                }
                VclTerm::ListLit {
                    elem_ty,
                    items,
                    origin,
                } => {
                    reg.validate_type(elem_ty)?;
                    work.push(TcWork::FinishListLit {
                        elem_ty,
                        items,
                        origin,
                    });
                    for item in items.iter().rev() {
                        work.push(TcWork::Eval(item));
                    }
                }
                VclTerm::ListCons { head, tail, origin } => {
                    work.push(TcWork::FinishListCons {
                        head_origin: head.origin().cloned(),
                        tail_origin: tail.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(head));
                    work.push(TcWork::Eval(tail));
                }
                VclTerm::MapLit {
                    key_ty,
                    val_ty,
                    entries,
                    origin,
                } => {
                    let mty = VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()));
                    reg.validate_type(&mty)?;
                    work.push(TcWork::FinishMapLit {
                        key_ty,
                        val_ty,
                        entries,
                        origin,
                    });
                    for (k, v) in entries.iter().rev() {
                        work.push(TcWork::Eval(v));
                        work.push(TcWork::Eval(k));
                    }
                }
                VclTerm::StructLit { id, fields, origin } => {
                    let sdecl = reg.structs.get(id).ok_or(KernelError::UnknownTypeDecl {
                        kind: "struct",
                        id: id.0,
                    })?;
                    if fields.len() != sdecl.fields.len() {
                        return Err(KernelError::ArityMismatch {
                            callee: sdecl.name.clone(),
                            expected: sdecl.fields.len(),
                            actual: fields.len(),
                        });
                    }
                    work.push(TcWork::FinishStructLit {
                        id: *id,
                        fields,
                        origin,
                    });
                    for f in fields.iter().rev() {
                        work.push(TcWork::Eval(f));
                    }
                }
                VclTerm::FieldProj {
                    base,
                    field_idx,
                    origin,
                } => {
                    work.push(TcWork::FinishFieldProj {
                        field_idx: *field_idx,
                        origin,
                    });
                    work.push(TcWork::Eval(base));
                }
                VclTerm::EnumLit {
                    id,
                    variant_idx,
                    payload,
                    origin,
                } => {
                    let edecl = reg.enums.get(id).ok_or(KernelError::UnknownTypeDecl {
                        kind: "enum",
                        id: id.0,
                    })?;
                    if *variant_idx >= edecl.variants.len() {
                        return Err(KernelError::TypeMismatch {
                            context: format!("enum variant index in {context}"),
                            expected: format!("variant < {}", edecl.variants.len()),
                            actual: variant_idx.to_string(),
                            origin: origin.clone(),
                        });
                    }
                    let (vname, expected_pty) = &edecl.variants[*variant_idx];
                    match (expected_pty, payload) {
                        (None, None) => vals.push(VclType::Enum(*id)),
                        (Some(_), Some(pexpr)) => {
                            work.push(TcWork::FinishEnumPayload {
                                id: *id,
                                variant_idx: *variant_idx,
                                origin,
                            });
                            work.push(TcWork::Eval(pexpr));
                        }
                        (exp, act) => {
                            return Err(KernelError::ArityMismatch {
                                callee: format!("{}::{}", edecl.name, vname),
                                expected: usize::from(exp.is_some()),
                                actual: usize::from(act.is_some()),
                            });
                        }
                    }
                }
                VclTerm::StepContinue {
                    ret_ty,
                    state_ty,
                    state,
                    origin,
                } => {
                    reg.validate_type(ret_ty)?;
                    reg.validate_type(state_ty)?;
                    work.push(TcWork::FinishStepContinue {
                        ret_ty,
                        state_ty,
                        origin,
                    });
                    work.push(TcWork::Eval(state));
                }
                VclTerm::StepReturn {
                    ret_ty,
                    state_ty,
                    value,
                    origin,
                } => {
                    reg.validate_type(ret_ty)?;
                    reg.validate_type(state_ty)?;
                    work.push(TcWork::FinishStepReturn {
                        ret_ty,
                        state_ty,
                        origin,
                    });
                    work.push(TcWork::Eval(value));
                }
                VclTerm::Match {
                    scrutinee,
                    arms,
                    origin,
                } => {
                    work.push(TcWork::MatchAfterScrut { arms, origin });
                    work.push(TcWork::Eval(scrutinee));
                }
                VclTerm::Container { op, origin } => {
                    work.push(TcWork::FinishContainer { op, origin });
                    match op {
                        VclContainerOp::ListConcat { lhs, rhs } => {
                            work.push(TcWork::Eval(rhs));
                            work.push(TcWork::Eval(lhs));
                        }
                        VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                            work.push(TcWork::Eval(list));
                        }
                        VclContainerOp::ListGet { list, index } => {
                            work.push(TcWork::Eval(index));
                            work.push(TcWork::Eval(list));
                        }
                        VclContainerOp::ListContains { list, elem }
                        | VclContainerOp::ListPush { list, elem } => {
                            work.push(TcWork::Eval(elem));
                            work.push(TcWork::Eval(list));
                        }
                        VclContainerOp::MapLen { map }
                        | VclContainerOp::MapKeys { map }
                        | VclContainerOp::MapValues { map }
                        | VclContainerOp::BytesLen { bytes: map }
                        | VclContainerOp::BytesIsEmpty { bytes: map }
                        | VclContainerOp::BytesToList { bytes: map }
                        | VclContainerOp::BytesFromList { list: map } => {
                            work.push(TcWork::Eval(map));
                        }
                        VclContainerOp::MapContains { map, key }
                        | VclContainerOp::MapGet { map, key }
                        | VclContainerOp::MapRemove { map, key }
                        | VclContainerOp::BytesGet {
                            bytes: map,
                            index: key,
                        } => {
                            work.push(TcWork::Eval(key));
                            work.push(TcWork::Eval(map));
                        }
                        VclContainerOp::MapSet { map, key, val }
                        | VclContainerOp::BytesSlice {
                            bytes: map,
                            start: key,
                            end: val,
                        } => {
                            work.push(TcWork::Eval(val));
                            work.push(TcWork::Eval(key));
                            work.push(TcWork::Eval(map));
                        }
                    }
                }
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    origin,
                } => {
                    work.push(TcWork::FinishFoldUntil {
                        step_def: *step_def,
                        env_len: env_args.len(),
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                    work.push(TcWork::Eval(init));
                    work.push(TcWork::Eval(coll));
                }
                VclTerm::ListFold {
                    coll,
                    init,
                    step_def,
                    env_args,
                    origin,
                } => {
                    work.push(TcWork::FinishListFold {
                        step_def: *step_def,
                        env_len: env_args.len(),
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                    work.push(TcWork::Eval(init));
                    work.push(TcWork::Eval(coll));
                }
                VclTerm::ListMap {
                    list,
                    map_def,
                    env_args,
                    origin,
                } => {
                    work.push(TcWork::FinishListMap {
                        map_def: *map_def,
                        env_len: env_args.len(),
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                    work.push(TcWork::Eval(list));
                }
                VclTerm::ListFilter {
                    list,
                    pred_def,
                    env_args,
                    origin,
                } => {
                    work.push(TcWork::FinishListFilter {
                        pred_def: *pred_def,
                        env_len: env_args.len(),
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                    work.push(TcWork::Eval(list));
                }
                VclTerm::MapMapValues {
                    map,
                    map_def,
                    env_args,
                    origin,
                } => {
                    work.push(TcWork::FinishMapMapValues {
                        map_def: *map_def,
                        env_len: env_args.len(),
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(TcWork::Eval(a));
                    }
                    work.push(TcWork::Eval(map));
                }
                VclTerm::CheckedCheck {
                    inner_ty,
                    pred,
                    expr,
                    origin,
                } => {
                    let checked_ty = VclType::Checked {
                        inner: Box::new(inner_ty.clone()),
                        pred: *pred,
                    };
                    reg.validate_type(&checked_ty)?;
                    work.push(TcWork::FinishCheckedCheck {
                        inner_ty,
                        pred: *pred,
                        expr_origin: expr.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(expr));
                }
                VclTerm::CheckedFromProved {
                    inner_ty,
                    pred,
                    expr,
                    origin,
                    ..
                } => {
                    let checked_ty = VclType::Checked {
                        inner: Box::new(inner_ty.clone()),
                        pred: *pred,
                    };
                    reg.validate_type(&checked_ty)?;
                    work.push(TcWork::FinishCheckedFromProved {
                        inner_ty,
                        pred: *pred,
                        expr_origin: expr.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(expr));
                }
                VclTerm::CheckedValue { expr, origin } => {
                    work.push(TcWork::FinishCheckedValue {
                        expr_origin: expr.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(expr));
                }
                VclTerm::IntCast {
                    expr,
                    from_ty,
                    to_ty,
                    checked,
                    origin,
                } => {
                    reg.validate_type(from_ty)?;
                    reg.validate_type(to_ty)?;
                    if !is_valid_int_cast(from_ty, to_ty, *checked) {
                        return Err(KernelError::TypeMismatch {
                            context: format!("integer cast in {context}"),
                            expected: "supported fixed-width integer cast".to_string(),
                            actual: format!("{from_ty} -> {to_ty} (checked={checked})"),
                            origin: origin.clone(),
                        });
                    }
                    work.push(TcWork::FinishIntCast {
                        from_ty,
                        to_ty,
                        checked: *checked,
                        expr_origin: expr.origin().cloned(),
                        origin,
                    });
                    work.push(TcWork::Eval(expr));
                }
            },
            TcWork::LetEnterBody {
                var,
                ty,
                body,
                origin,
            } => {
                let val_ty = vals.pop().unwrap();
                if &val_ty != ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("let binding in {context}"),
                        expected: ty.to_string(),
                        actual: val_ty.to_string(),
                        origin: origin.clone(),
                    });
                }
                let prev = scope.insert(var, ty.clone());
                work.push(TcWork::RestoreScope(vec![(var, prev)]));
                work.push(TcWork::Eval(body));
            }
            TcWork::FinishUnary { op, origin } => {
                let inner = vals.pop().unwrap();
                match op {
                    VclUnaryOp::Neg => {
                        if !matches!(inner, VclType::Int | VclType::I64) {
                            return Err(KernelError::TypeMismatch {
                                context: format!("unary '-' in {context}"),
                                expected: "Int or i64".to_string(),
                                actual: inner.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        vals.push(inner);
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
                        vals.push(VclType::Bool);
                    }
                }
            }
            TcWork::FinishBinary { op, origin } => {
                let rt = vals.pop().unwrap();
                let lt = vals.pop().unwrap();
                let out = match op {
                    VclBinOp::Add
                    | VclBinOp::Sub
                    | VclBinOp::Mul
                    | VclBinOp::Div
                    | VclBinOp::Mod => {
                        if (lt == rt)
                            && (lt == VclType::Int || FixedIntKind::from_vcl_type(&lt).is_some())
                        {
                            lt
                        } else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("arithmetic op in {context}"),
                                expected: "matching numeric operands".to_string(),
                                actual: format!("({lt}, {rt})"),
                                origin: origin.clone(),
                            });
                        }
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
                        VclType::Bool
                    }
                    VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge => {
                        let valid = (lt == rt)
                            && (lt == VclType::Int || FixedIntKind::from_vcl_type(&lt).is_some());
                        if !valid {
                            return Err(KernelError::TypeMismatch {
                                context: format!("ordering comparison in {context}"),
                                expected: "matching numeric operands".to_string(),
                                actual: format!("({lt}, {rt})"),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Bool
                    }
                };
                vals.push(out);
            }
            TcWork::FinishIf {
                cond_origin,
                origin,
            } => {
                let et = vals.pop().unwrap();
                let tt = vals.pop().unwrap();
                let ct = vals.pop().unwrap();
                if ct != VclType::Bool {
                    return Err(KernelError::TypeMismatch {
                        context: format!("if condition in {context}"),
                        expected: "Bool".to_string(),
                        actual: ct.to_string(),
                        origin: cond_origin.or_else(|| origin.clone()),
                    });
                }
                if tt != et {
                    return Err(KernelError::TypeMismatch {
                        context: format!("if branches in {context}"),
                        expected: tt.to_string(),
                        actual: et.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(tt);
            }
            TcWork::FinishCall {
                callee,
                args,
                origin,
            } => {
                let def = reg
                    .defs
                    .get(&callee)
                    .ok_or(KernelError::UnknownDefinition { id: callee })?;
                let arg_tys = vals.split_off(vals.len() - args.len());
                for ((arg, aty), (_, pname, pty)) in args.iter().zip(arg_tys).zip(&def.params) {
                    if &aty != pty {
                        return Err(KernelError::TypeMismatch {
                            context: format!(
                                "argument '{}' to '{}' in {}",
                                pname, def.name, context
                            ),
                            expected: pty.to_string(),
                            actual: aty.to_string(),
                            origin: arg.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                vals.push(def.ret_ty.clone());
            }
            TcWork::FinishTupleLit(n) => {
                let tys = vals.split_off(vals.len() - n);
                vals.push(VclType::Tuple(tys));
            }
            TcWork::FinishTupleProj { index, origin } => {
                let tty = vals.pop().unwrap();
                match tty {
                    VclType::Tuple(ts) if index < ts.len() => vals.push(ts[index].clone()),
                    other => {
                        return Err(KernelError::TypeMismatch {
                            context: format!("tuple projection .{index} in {context}"),
                            expected: format!("tuple of length > {index}"),
                            actual: other.to_string(),
                            origin: origin.clone(),
                        });
                    }
                }
            }
            TcWork::FinishSomeLit { elem_ty, origin } => {
                let vty = vals.pop().unwrap();
                if &vty != elem_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Some(...) in {context}"),
                        expected: elem_ty.to_string(),
                        actual: vty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(VclType::Option(Box::new(elem_ty.clone())));
            }
            TcWork::FinishListLit {
                elem_ty,
                items,
                origin,
            } => {
                let item_tys = vals.split_off(vals.len() - items.len());
                for (item, ity) in items.iter().zip(item_tys) {
                    if &ity != elem_ty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("list literal element in {context}"),
                            expected: elem_ty.to_string(),
                            actual: ity.to_string(),
                            origin: item.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                vals.push(VclType::List(Box::new(elem_ty.clone())));
            }
            TcWork::FinishListCons {
                head_origin,
                tail_origin,
                origin,
            } => {
                let head_ty = vals.pop().unwrap();
                let tail_ty = vals.pop().unwrap();
                let VclType::List(elem_ty) = tail_ty else {
                    return Err(KernelError::TypeMismatch {
                        context: format!("cons tail in {context}"),
                        expected: "List<T>".to_string(),
                        actual: tail_ty.to_string(),
                        origin: tail_origin.or_else(|| origin.clone()),
                    });
                };
                if head_ty != *elem_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("cons head in {context}"),
                        expected: elem_ty.to_string(),
                        actual: head_ty.to_string(),
                        origin: head_origin.or_else(|| origin.clone()),
                    });
                }
                vals.push(VclType::List(elem_ty));
            }
            TcWork::FinishMapLit {
                key_ty,
                val_ty,
                entries,
                origin,
            } => {
                let flat = vals.split_off(vals.len() - entries.len() * 2);
                let mut it = flat.into_iter();
                for (k, v) in entries {
                    let kt = it.next().unwrap();
                    let vt = it.next().unwrap();
                    if &kt != key_ty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("map literal key in {context}"),
                            expected: key_ty.to_string(),
                            actual: kt.to_string(),
                            origin: k.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                    if &vt != val_ty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("map literal value in {context}"),
                            expected: val_ty.to_string(),
                            actual: vt.to_string(),
                            origin: v.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                vals.push(VclType::Map(
                    Box::new(key_ty.clone()),
                    Box::new(val_ty.clone()),
                ));
            }
            TcWork::FinishStructLit { id, fields, origin } => {
                let sdecl = reg.structs.get(&id).ok_or(KernelError::UnknownTypeDecl {
                    kind: "struct",
                    id: id.0,
                })?;
                let field_tys = vals.split_off(vals.len() - fields.len());
                for ((fexpr, ety), (fname, fty)) in fields.iter().zip(field_tys).zip(&sdecl.fields)
                {
                    if &ety != fty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("field '{}' of '{}' in {context}", fname, sdecl.name),
                            expected: fty.to_string(),
                            actual: ety.to_string(),
                            origin: fexpr.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                vals.push(VclType::Struct(id));
            }
            TcWork::FinishFieldProj { field_idx, origin } => {
                let bty = vals.pop().unwrap();
                match bty {
                    VclType::Struct(sid) => {
                        let sdecl = reg.structs.get(&sid).ok_or(KernelError::UnknownTypeDecl {
                            kind: "struct",
                            id: sid.0,
                        })?;
                        if field_idx >= sdecl.fields.len() {
                            return Err(KernelError::TypeMismatch {
                                context: format!(
                                    "field index {field_idx} on '{}' in {context}",
                                    sdecl.name
                                ),
                                expected: format!("index < {}", sdecl.fields.len()),
                                actual: field_idx.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        vals.push(sdecl.fields[field_idx].1.clone());
                    }
                    other => {
                        return Err(KernelError::TypeMismatch {
                            context: format!("field projection in {context}"),
                            expected: "Struct".to_string(),
                            actual: other.to_string(),
                            origin: origin.clone(),
                        });
                    }
                }
            }
            TcWork::FinishEnumPayload {
                id,
                variant_idx,
                origin,
            } => {
                let pty = vals.pop().unwrap();
                let edecl = reg.enums.get(&id).ok_or(KernelError::UnknownTypeDecl {
                    kind: "enum",
                    id: id.0,
                })?;
                let (vname, expected_pty) = &edecl.variants[variant_idx];
                let ept = expected_pty.as_ref().unwrap();
                if &pty != ept {
                    return Err(KernelError::TypeMismatch {
                        context: format!("variant '{}::{}' in {context}", edecl.name, vname),
                        expected: ept.to_string(),
                        actual: pty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(VclType::Enum(id));
            }
            TcWork::FinishStepContinue {
                ret_ty,
                state_ty,
                origin,
            } => {
                let sty = vals.pop().unwrap();
                if &sty != state_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Step::Continue in {context}"),
                        expected: state_ty.to_string(),
                        actual: sty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(VclType::Step {
                    ret_ty: Box::new(ret_ty.clone()),
                    state_ty: Box::new(state_ty.clone()),
                });
            }
            TcWork::FinishStepReturn {
                ret_ty,
                state_ty,
                origin,
            } => {
                let rty = vals.pop().unwrap();
                if &rty != ret_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Step::Return in {context}"),
                        expected: ret_ty.to_string(),
                        actual: rty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(VclType::Step {
                    ret_ty: Box::new(ret_ty.clone()),
                    state_ty: Box::new(state_ty.clone()),
                });
            }
            TcWork::MatchAfterScrut { arms, origin } => {
                let sty = vals.pop().unwrap();
                if arms.is_empty() {
                    return Err(KernelError::NonExhaustiveMatch {
                        context: context.to_string(),
                        origin: origin.clone(),
                    });
                }
                if !is_match_exhaustive(&sty, arms, reg) {
                    return Err(KernelError::NonExhaustiveMatch {
                        context: context.to_string(),
                        origin: origin.clone(),
                    });
                }
                work.push(TcWork::MatchMerge { arms, origin });
                for arm in arms.iter().rev() {
                    work.push(TcWork::MatchEnterArm {
                        scrut_ty: sty.clone(),
                        arm,
                        origin,
                    });
                }
            }
            TcWork::MatchEnterArm {
                scrut_ty,
                arm,
                origin,
            } => {
                let mut arm_bindings = BTreeMap::new();
                check_pattern(
                    &arm.pattern,
                    &scrut_ty,
                    reg,
                    context,
                    &mut arm_bindings,
                    origin,
                )?;
                let mut saved = Vec::with_capacity(arm_bindings.len());
                for (vid, bty) in arm_bindings {
                    let prev = scope.insert(vid, bty);
                    saved.push((vid, prev));
                }
                work.push(TcWork::RestoreScope(saved));
                work.push(TcWork::Eval(&arm.body));
                if let Some(g) = &arm.guard {
                    work.push(TcWork::MatchCheckGuard {
                        origin: g.origin().cloned().or_else(|| origin.clone()),
                    });
                    work.push(TcWork::Eval(g));
                }
            }
            TcWork::MatchCheckGuard { origin } => {
                let gty = vals.pop().unwrap();
                if gty != VclType::Bool {
                    return Err(KernelError::TypeMismatch {
                        context: format!("match guard in {context}"),
                        expected: "Bool".to_string(),
                        actual: gty.to_string(),
                        origin,
                    });
                }
            }
            TcWork::MatchMerge { arms, origin } => {
                let arm_tys = vals.split_off(vals.len() - arms.len());
                let mut iter = arms.iter().zip(arm_tys);
                let (_, first_ty) = iter.next().unwrap();
                for (arm, bty) in iter {
                    if bty != first_ty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("match arms in {context}"),
                            expected: first_ty.to_string(),
                            actual: bty.to_string(),
                            origin: arm.body.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                vals.push(first_ty);
            }
            TcWork::FinishContainer { op, origin } => {
                let out = match op {
                    VclContainerOp::ListConcat { .. } => {
                        let rt = vals.pop().unwrap();
                        let lt = vals.pop().unwrap();
                        if !matches!(lt, VclType::List(_)) || lt != rt {
                            return Err(KernelError::TypeMismatch {
                                context: format!("list '++' in {context}"),
                                expected: "matching List<T>".to_string(),
                                actual: format!("({lt}, {rt})"),
                                origin: origin.clone(),
                            });
                        }
                        lt
                    }
                    VclContainerOp::ListLen { .. } => {
                        let lt = vals.pop().unwrap();
                        if !matches!(lt, VclType::List(_)) {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::len in {context}"),
                                expected: "List<T>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Int
                    }
                    VclContainerOp::ListGet { .. } => {
                        let it = vals.pop().unwrap();
                        let lt = vals.pop().unwrap();
                        let VclType::List(elem) = lt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::get in {context}"),
                                expected: "List<T>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if it != VclType::Int {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::get index in {context}"),
                                expected: "Int".to_string(),
                                actual: it.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Option(elem)
                    }
                    VclContainerOp::ListContains { .. } => {
                        let et = vals.pop().unwrap();
                        let lt = vals.pop().unwrap();
                        let VclType::List(inner) = lt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::contains in {context}"),
                                expected: "List<T>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if *inner != et {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::contains element in {context}"),
                                expected: inner.to_string(),
                                actual: et.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Bool
                    }
                    VclContainerOp::ListPush { .. } => {
                        let et = vals.pop().unwrap();
                        let lt = vals.pop().unwrap();
                        let VclType::List(inner) = &lt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::push in {context}"),
                                expected: "List<T>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if **inner != et {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::push element in {context}"),
                                expected: inner.to_string(),
                                actual: et.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        lt
                    }
                    VclContainerOp::ListSumInt { .. } => {
                        let lt = vals.pop().unwrap();
                        if lt != VclType::List(Box::new(VclType::Int)) {
                            return Err(KernelError::TypeMismatch {
                                context: format!("List::sum in {context}"),
                                expected: "List<Int>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Int
                    }
                    VclContainerOp::MapLen { .. } => {
                        let mt = vals.pop().unwrap();
                        if !matches!(mt, VclType::Map(_, _)) {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::len in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Int
                    }
                    VclContainerOp::MapContains { .. } => {
                        let kt = vals.pop().unwrap();
                        let mt = vals.pop().unwrap();
                        let VclType::Map(mk, _) = mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::contains in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if *mk != kt {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::contains key in {context}"),
                                expected: mk.to_string(),
                                actual: kt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Bool
                    }
                    VclContainerOp::MapGet { .. } => {
                        let kt = vals.pop().unwrap();
                        let mt = vals.pop().unwrap();
                        let VclType::Map(mk, mv) = mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::get in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if *mk != kt {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::get key in {context}"),
                                expected: mk.to_string(),
                                actual: kt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Option(mv)
                    }
                    VclContainerOp::MapSet { .. } => {
                        let vt = vals.pop().unwrap();
                        let kt = vals.pop().unwrap();
                        let mt = vals.pop().unwrap();
                        let VclType::Map(mk, mv) = &mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::set in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if **mk != kt || **mv != vt {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::set key/val in {context}"),
                                expected: format!("({mk}, {mv})"),
                                actual: format!("({kt}, {vt})"),
                                origin: origin.clone(),
                            });
                        }
                        mt
                    }
                    VclContainerOp::MapRemove { .. } => {
                        let kt = vals.pop().unwrap();
                        let mt = vals.pop().unwrap();
                        let VclType::Map(mk, _) = &mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::remove in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        if **mk != kt {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::remove key in {context}"),
                                expected: mk.to_string(),
                                actual: kt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        mt
                    }
                    VclContainerOp::MapKeys { .. } => {
                        let mt = vals.pop().unwrap();
                        let VclType::Map(mk, _) = mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::keys in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        VclType::List(mk)
                    }
                    VclContainerOp::MapValues { .. } => {
                        let mt = vals.pop().unwrap();
                        let VclType::Map(_, mv) = mt else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Map::values in {context}"),
                                expected: "Map<K, V>".to_string(),
                                actual: mt.to_string(),
                                origin: origin.clone(),
                            });
                        };
                        VclType::List(mv)
                    }
                    VclContainerOp::BytesLen { .. } => {
                        let bt = vals.pop().unwrap();
                        if bt != VclType::Bytes {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::len in {context}"),
                                expected: "Bytes".to_string(),
                                actual: bt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Int
                    }
                    VclContainerOp::BytesIsEmpty { .. } => {
                        let bt = vals.pop().unwrap();
                        if bt != VclType::Bytes {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::is_empty in {context}"),
                                expected: "Bytes".to_string(),
                                actual: bt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Bool
                    }
                    VclContainerOp::BytesGet { .. } => {
                        let it = vals.pop().unwrap();
                        let bt = vals.pop().unwrap();
                        if bt != VclType::Bytes {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::get in {context}"),
                                expected: "Bytes".to_string(),
                                actual: bt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        if it != VclType::Int {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::get index in {context}"),
                                expected: "Int".to_string(),
                                actual: it.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Option(Box::new(VclType::U8))
                    }
                    VclContainerOp::BytesSlice { .. } => {
                        let et = vals.pop().unwrap();
                        let st = vals.pop().unwrap();
                        let bt = vals.pop().unwrap();
                        if bt != VclType::Bytes {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::slice in {context}"),
                                expected: "Bytes".to_string(),
                                actual: bt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        if st != VclType::Int || et != VclType::Int {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::slice bounds in {context}"),
                                expected: "(Int, Int)".to_string(),
                                actual: format!("({st}, {et})"),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Option(Box::new(VclType::Bytes))
                    }
                    VclContainerOp::BytesToList { .. } => {
                        let bt = vals.pop().unwrap();
                        if bt != VclType::Bytes {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::to_list in {context}"),
                                expected: "Bytes".to_string(),
                                actual: bt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::List(Box::new(VclType::U8))
                    }
                    VclContainerOp::BytesFromList { .. } => {
                        let lt = vals.pop().unwrap();
                        if lt != VclType::List(Box::new(VclType::U8)) {
                            return Err(KernelError::TypeMismatch {
                                context: format!("Bytes::from_list in {context}"),
                                expected: "List<u8>".to_string(),
                                actual: lt.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        VclType::Bytes
                    }
                };
                vals.push(out);
            }
            TcWork::FinishFoldUntil {
                step_def,
                env_len,
                origin,
            } => {
                let env_tys = vals.split_off(vals.len() - env_len);
                let state_ty = vals.pop().unwrap();
                let cty = vals.pop().unwrap();
                let elem_ty = collection_elem_type(&cty, context, origin)?;
                let sdef = reg
                    .defs
                    .get(&step_def)
                    .ok_or(KernelError::UnknownDefinition { id: step_def })?;
                check_combinator_params(
                    sdef,
                    &env_tys,
                    &[state_ty.clone(), elem_ty],
                    context,
                    origin,
                )?;
                match &sdef.ret_ty {
                    VclType::Step {
                        state_ty: ret_state,
                        ..
                    } if ret_state.as_ref() == &state_ty => vals.push(sdef.ret_ty.clone()),
                    other => {
                        return Err(KernelError::TypeMismatch {
                            context: format!(
                                "fold_until step '{}' return type in {context}",
                                sdef.name
                            ),
                            expected: format!("Step<R, {state_ty}>"),
                            actual: other.to_string(),
                            origin: origin.clone(),
                        });
                    }
                }
            }
            TcWork::FinishListFold {
                step_def,
                env_len,
                origin,
            } => {
                let env_tys = vals.split_off(vals.len() - env_len);
                let acc_ty = vals.pop().unwrap();
                let cty = vals.pop().unwrap();
                let elem_ty = collection_elem_type(&cty, context, origin)?;
                let sdef = reg
                    .defs
                    .get(&step_def)
                    .ok_or(KernelError::UnknownDefinition { id: step_def })?;
                check_combinator_params(
                    sdef,
                    &env_tys,
                    &[acc_ty.clone(), elem_ty],
                    context,
                    origin,
                )?;
                if sdef.ret_ty != acc_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("fold step '{}' return type in {context}", sdef.name),
                        expected: acc_ty.to_string(),
                        actual: sdef.ret_ty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(acc_ty);
            }
            TcWork::FinishListMap {
                map_def,
                env_len,
                origin,
            } => {
                let env_tys = vals.split_off(vals.len() - env_len);
                let lty = vals.pop().unwrap();
                let VclType::List(elem_ty) = lty else {
                    return Err(KernelError::TypeMismatch {
                        context: format!("list_map receiver in {context}"),
                        expected: "List<T>".to_string(),
                        actual: lty.to_string(),
                        origin: origin.clone(),
                    });
                };
                let mdef = reg
                    .defs
                    .get(&map_def)
                    .ok_or(KernelError::UnknownDefinition { id: map_def })?;
                check_combinator_params(mdef, &env_tys, &[*elem_ty], context, origin)?;
                vals.push(VclType::List(Box::new(mdef.ret_ty.clone())));
            }
            TcWork::FinishListFilter {
                pred_def,
                env_len,
                origin,
            } => {
                let env_tys = vals.split_off(vals.len() - env_len);
                let lty = vals.pop().unwrap();
                let VclType::List(elem_ty) = &lty else {
                    return Err(KernelError::TypeMismatch {
                        context: format!("list_filter receiver in {context}"),
                        expected: "List<T>".to_string(),
                        actual: lty.to_string(),
                        origin: origin.clone(),
                    });
                };
                let pdef = reg
                    .defs
                    .get(&pred_def)
                    .ok_or(KernelError::UnknownDefinition { id: pred_def })?;
                check_combinator_params(pdef, &env_tys, &[(**elem_ty).clone()], context, origin)?;
                if pdef.ret_ty != VclType::Bool {
                    return Err(KernelError::TypeMismatch {
                        context: format!("list_filter predicate '{}' in {context}", pdef.name),
                        expected: "Bool".to_string(),
                        actual: pdef.ret_ty.to_string(),
                        origin: origin.clone(),
                    });
                }
                vals.push(lty);
            }
            TcWork::FinishMapMapValues {
                map_def,
                env_len,
                origin,
            } => {
                let env_tys = vals.split_off(vals.len() - env_len);
                let mty = vals.pop().unwrap();
                let VclType::Map(kty, vty) = mty else {
                    return Err(KernelError::TypeMismatch {
                        context: format!("map_values receiver in {context}"),
                        expected: "Map<K, V>".to_string(),
                        actual: mty.to_string(),
                        origin: origin.clone(),
                    });
                };
                let mdef = reg
                    .defs
                    .get(&map_def)
                    .ok_or(KernelError::UnknownDefinition { id: map_def })?;
                check_combinator_params(mdef, &env_tys, &[*kty.clone(), *vty], context, origin)?;
                vals.push(VclType::Map(kty, Box::new(mdef.ret_ty.clone())));
            }
            TcWork::FinishCheckedCheck {
                inner_ty,
                pred,
                expr_origin,
                origin,
            } => {
                let ety = vals.pop().unwrap();
                if &ety != inner_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Checked::check argument in {context}"),
                        expected: inner_ty.to_string(),
                        actual: ety.to_string(),
                        origin: expr_origin.or_else(|| origin.clone()),
                    });
                }
                vals.push(VclType::Option(Box::new(VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred,
                })));
            }
            TcWork::FinishCheckedFromProved {
                inner_ty,
                pred,
                expr_origin,
                origin,
            } => {
                let ety = vals.pop().unwrap();
                if &ety != inner_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Checked::from_proved argument in {context}"),
                        expected: inner_ty.to_string(),
                        actual: ety.to_string(),
                        origin: expr_origin.or_else(|| origin.clone()),
                    });
                }
                vals.push(VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred,
                });
            }
            TcWork::FinishCheckedValue {
                expr_origin,
                origin,
            } => {
                let ety = vals.pop().unwrap();
                match ety {
                    VclType::Checked { inner, .. } => vals.push(*inner),
                    other => {
                        return Err(KernelError::TypeMismatch {
                            context: format!("Checked::value receiver in {context}"),
                            expected: "Checked<T, P>".to_string(),
                            actual: other.to_string(),
                            origin: expr_origin.or_else(|| origin.clone()),
                        });
                    }
                }
            }
            TcWork::FinishIntCast {
                from_ty,
                to_ty,
                checked,
                expr_origin,
                origin,
            } => {
                let ety = vals.pop().unwrap();
                if &ety != from_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("integer cast argument in {context}"),
                        expected: from_ty.to_string(),
                        actual: ety.to_string(),
                        origin: expr_origin.or_else(|| origin.clone()),
                    });
                }
                if checked {
                    vals.push(VclType::Option(Box::new(to_ty.clone())));
                } else {
                    vals.push(to_ty.clone());
                }
            }
        }
    }
    Ok(vals
        .pop()
        .expect("typecheck_term must produce a result type"))
}

fn collection_elem_type(
    cty: &VclType,
    context: &str,
    origin: &Option<SourceOrigin>,
) -> Result<VclType, KernelError> {
    match cty {
        VclType::List(t) => Ok((**t).clone()),
        VclType::Map(k, v) => Ok(VclType::Tuple(vec![(**k).clone(), (**v).clone()])),
        VclType::Bytes => Ok(VclType::U8),
        other => Err(KernelError::TypeMismatch {
            context: format!("foldable collection in {context}"),
            expected: "List<E>, Map<K, V>, or Bytes".to_string(),
            actual: other.to_string(),
            origin: origin.clone(),
        }),
    }
}

fn check_combinator_params(
    def: &VclDef,
    env_tys: &[VclType],
    extra_tys: &[VclType],
    context: &str,
    origin: &Option<SourceOrigin>,
) -> Result<(), KernelError> {
    let expected_len = env_tys.len() + extra_tys.len();
    if def.params.len() != expected_len {
        return Err(KernelError::ArityMismatch {
            callee: def.name.clone(),
            expected: expected_len,
            actual: def.params.len(),
        });
    }
    for (idx, expected) in env_tys.iter().chain(extra_tys.iter()).enumerate() {
        let actual = &def.params[idx].2;
        if actual != expected {
            return Err(KernelError::TypeMismatch {
                context: format!(
                    "parameter #{idx} of combinator step '{}' in {context}",
                    def.name
                ),
                expected: expected.to_string(),
                actual: actual.to_string(),
                origin: origin.clone(),
            });
        }
    }
    Ok(())
}

pub(crate) fn is_ordered_map_key_type(ty: &VclType) -> bool {
    ty.is_valid_map_key()
}

pub(crate) fn check_pattern(
    pat: &VclPattern,
    expected_ty: &VclType,
    reg: &TypeRegistry<'_>,
    context: &str,
    bindings: &mut BTreeMap<VarId, VclType>,
    origin: &Option<SourceOrigin>,
) -> Result<(), KernelError> {
    match pat {
        VclPattern::Wildcard => Ok(()),
        VclPattern::Bind(vid) => {
            if bindings.insert(*vid, expected_ty.clone()).is_some() {
                return Err(KernelError::DuplicatePatternVar {
                    context: context.to_string(),
                    var: *vid,
                });
            }
            Ok(())
        }
        VclPattern::Lit(v) => {
            reg.check_value(
                v,
                Some(expected_ty),
                &format!("literal pattern in {context}"),
                origin,
            )?;
            Ok(())
        }
        VclPattern::Tuple(subpats) => {
            let VclType::Tuple(elem_tys) = expected_ty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("tuple pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: "tuple pattern".to_string(),
                    origin: origin.clone(),
                });
            };
            if subpats.len() != elem_tys.len() {
                return Err(KernelError::ArityMismatch {
                    callee: "tuple pattern".to_string(),
                    expected: elem_tys.len(),
                    actual: subpats.len(),
                });
            }
            for (sp, et) in subpats.iter().zip(elem_tys) {
                check_pattern(sp, et, reg, context, bindings, origin)?;
            }
            Ok(())
        }
        VclPattern::OptionSome(inner) => {
            let VclType::Option(elem) = expected_ty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("Some pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: "Option<_>".to_string(),
                    origin: origin.clone(),
                });
            };
            check_pattern(inner, elem, reg, context, bindings, origin)
        }
        VclPattern::OptionNone => {
            if !matches!(expected_ty, VclType::Option(_)) {
                return Err(KernelError::TypeMismatch {
                    context: format!("None pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: "Option<_>".to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(())
        }
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            if expected_ty != &VclType::Enum(*enum_id) {
                return Err(KernelError::TypeMismatch {
                    context: format!("enum pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: format!("Enum#{}", enum_id.0),
                    origin: origin.clone(),
                });
            }
            let edecl = reg.enums.get(enum_id).ok_or(KernelError::UnknownTypeDecl {
                kind: "enum",
                id: enum_id.0,
            })?;
            if *variant_idx >= edecl.variants.len() {
                return Err(KernelError::ArityMismatch {
                    callee: edecl.name.clone(),
                    expected: edecl.variants.len(),
                    actual: *variant_idx,
                });
            }
            let (vname, exp_pty) = &edecl.variants[*variant_idx];
            match (exp_pty, payload) {
                (None, None) => Ok(()),
                (Some(ept), Some(sub)) => check_pattern(sub, ept, reg, context, bindings, origin),
                (e, a) => Err(KernelError::ArityMismatch {
                    callee: format!("{}::{}", edecl.name, vname),
                    expected: usize::from(e.is_some()),
                    actual: usize::from(a.is_some()),
                }),
            }
        }
        VclPattern::StepContinue(inner) => {
            let VclType::Step { state_ty, .. } = expected_ty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("Step::Continue pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: "Step<_, _>".to_string(),
                    origin: origin.clone(),
                });
            };
            check_pattern(inner, state_ty, reg, context, bindings, origin)
        }
        VclPattern::StepReturn(inner) => {
            let VclType::Step { ret_ty, .. } = expected_ty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("Step::Return pattern in {context}"),
                    expected: expected_ty.to_string(),
                    actual: "Step<_, _>".to_string(),
                    origin: origin.clone(),
                });
            };
            check_pattern(inner, ret_ty, reg, context, bindings, origin)
        }
    }
}

fn is_irrefutable_pattern(pat: &VclPattern, ty: &VclType) -> bool {
    match pat {
        VclPattern::Wildcard | VclPattern::Bind(_) => true,
        VclPattern::Tuple(ps) => {
            let VclType::Tuple(ts) = ty else {
                return false;
            };
            ps.len() == ts.len() && ps.iter().zip(ts).all(|(p, t)| is_irrefutable_pattern(p, t))
        }
        VclPattern::Lit(VclValue::Unit) => *ty == VclType::Unit,
        _ => false,
    }
}

fn is_match_exhaustive(scrut_ty: &VclType, arms: &[VclMatchArm], reg: &TypeRegistry<'_>) -> bool {
    // 1. Any unguarded irrefutable arm covers the entire type.
    if arms
        .iter()
        .any(|a| a.guard.is_none() && is_irrefutable_pattern(&a.pattern, scrut_ty))
    {
        return true;
    }

    match scrut_ty {
        VclType::Bool => {
            let has_true = arms
                .iter()
                .any(|a| a.guard.is_none() && a.pattern == VclPattern::Lit(VclValue::Bool(true)));
            let has_false = arms
                .iter()
                .any(|a| a.guard.is_none() && a.pattern == VclPattern::Lit(VclValue::Bool(false)));
            has_true && has_false
        }
        VclType::Option(inner) => {
            let has_none = arms
                .iter()
                .any(|a| a.guard.is_none() && a.pattern == VclPattern::OptionNone);
            let has_some = arms.iter().any(|a| {
                a.guard.is_none()
                    && matches!(&a.pattern, VclPattern::OptionSome(p) if is_irrefutable_pattern(p, inner))
            });
            has_none && has_some
        }
        VclType::Step { ret_ty, state_ty } => {
            let has_cont = arms.iter().any(|a| {
                a.guard.is_none()
                    && matches!(&a.pattern, VclPattern::StepContinue(p) if is_irrefutable_pattern(p, state_ty))
            });
            let has_ret = arms.iter().any(|a| {
                a.guard.is_none()
                    && matches!(&a.pattern, VclPattern::StepReturn(p) if is_irrefutable_pattern(p, ret_ty))
            });
            has_cont && has_ret
        }
        VclType::Enum(eid) => {
            let Some(edecl) = reg.enums.get(eid) else {
                return false;
            };
            (0..edecl.variants.len()).all(|vidx| {
                let expected_pty = &edecl.variants[vidx].1;
                arms.iter().any(|a| {
                    if a.guard.is_some() {
                        return false;
                    }
                    match (&a.pattern, expected_pty) {
                        (
                            VclPattern::EnumVariant {
                                enum_id,
                                variant_idx,
                                payload: None,
                            },
                            None,
                        ) => enum_id == eid && *variant_idx == vidx,
                        (
                            VclPattern::EnumVariant {
                                enum_id,
                                variant_idx,
                                payload: Some(sub),
                            },
                            Some(pty),
                        ) => {
                            enum_id == eid
                                && *variant_idx == vidx
                                && is_irrefutable_pattern(sub, pty)
                        }
                        _ => false,
                    }
                })
            })
        }
        _ => false,
    }
}

/// Unified, fail-closed Definedness Judgment (`Γ ⊢ t : T ∧ t↓`).
/// Every VCL term, unary/binary operator, and higher-order call MUST explicitly prove
/// its runtime domain obligations (matching `eval.rs`); any unhandled operator or
/// unprovable obligation is rejected by default.
///
/// Uses an explicit heap work stack with tail-optimized `PathFacts` restoration and
/// mutable `scope` undo records so arbitrarily deep `Let`/`If`/`Match` chains run in
/// O(1) Rust stack space.
#[inline(never)]
pub(crate) fn check_domain(
    def_name: &str,
    root: &VclTerm,
    initial_scope: &BTreeMap<VarId, VclType>,
    initial_facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> Result<(), KernelError> {
    let empty_verified = BTreeSet::new();
    check_domain_with_sites(
        def_name,
        root,
        initial_scope,
        initial_facts,
        reg,
        None,
        &empty_verified,
        reg.admitted_env,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
#[inline(never)]
pub(crate) fn check_domain_with_sites(
    def_name: &str,
    root: &VclTerm,
    initial_scope: &BTreeMap<VarId, VclType>,
    initial_facts: &PathFacts,
    reg: &TypeRegistry<'_>,
    current_def_id: Option<DefId>,
    verified_sites: &BTreeSet<(DefId, u32)>,
    admitted_prefix: Option<&AdmittedEnv>,
    allow_unproved_checked_sites: bool,
) -> Result<(), KernelError> {
    enum DomainWork<'a> {
        Check(&'a VclTerm),
        RestoreScope(Vec<(VarId, Option<VclType>)>),
        RestoreFacts(PathFacts),
        LetAfterVal {
            var: VarId,
            ty: &'a VclType,
            val: &'a VclTerm,
            body: &'a VclTerm,
        },
        IfAfterCond {
            cond: &'a VclTerm,
            then_branch: &'a VclTerm,
            else_branch: &'a VclTerm,
        },
        EnterIfBranch {
            cond: &'a VclTerm,
            branch: &'a VclTerm,
            assume_true: bool,
        },
        MatchAfterScrut {
            scrutinee: &'a VclTerm,
            arms: &'a [VclMatchArm],
            origin: &'a Option<SourceOrigin>,
        },
        EnterMatchArm {
            scrutinee: &'a VclTerm,
            scrut_ty: VclType,
            arm: &'a VclMatchArm,
            bool_refinement: Option<bool>,
            origin: &'a Option<SourceOrigin>,
        },
        MatchAfterGuard {
            guard: &'a VclTerm,
            body: &'a VclTerm,
        },
        CheckUnaryOp {
            op: VclUnaryOp,
            expr: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
        CheckBinaryOp {
            op: VclBinOp,
            lhs: &'a VclTerm,
            rhs: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
        CheckCallReq {
            callee: DefId,
            args: &'a [VclTerm],
            origin: &'a Option<SourceOrigin>,
        },
        CheckHigherOrderReq {
            callee_def: DefId,
            env_args: &'a [VclTerm],
            origin: &'a Option<SourceOrigin>,
        },
        CheckCheckedCheck {
            inner_ty: &'a VclType,
            pred: DefId,
            expr: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
        CheckCheckedFromProved {
            site_id: u32,
            inner_ty: &'a VclType,
            pred: DefId,
            expr: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
        CheckCheckedValue {
            expr: &'a VclTerm,
            origin: &'a Option<SourceOrigin>,
        },
    }

    fn set_facts_with_restore<'a>(
        work: &mut Vec<DomainWork<'a>>,
        facts: &mut PathFacts,
        next_facts: PathFacts,
    ) {
        // If no remaining task below `RestoreScope` entries will observe the current `facts`
        // before either returning or popping an outer `RestoreFacts`, overwrite `facts` in place!
        let needs_restore = work
            .iter()
            .rev()
            .find(|w| !matches!(w, DomainWork::RestoreScope(_)))
            .is_some_and(|w| !matches!(w, DomainWork::RestoreFacts(_)));
        if needs_restore {
            let old = std::mem::replace(facts, next_facts);
            work.push(DomainWork::RestoreFacts(old));
        } else {
            *facts = next_facts;
        }
    }

    let mut scope = initial_scope.clone();
    let mut facts = initial_facts.clone();
    for (vid, ty) in &scope {
        if let VclType::Checked { inner, pred } = ty {
            inject_checked_term_facts(&VclTerm::var(*vid), inner, *pred, reg, &mut facts);
        }
    }
    let mut work: Vec<DomainWork<'_>> = vec![DomainWork::Check(root)];

    while let Some(task) = work.pop() {
        match task {
            DomainWork::RestoreScope(saved) => {
                for (vid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(t) => {
                            scope.insert(vid, t);
                        }
                        None => {
                            scope.remove(&vid);
                        }
                    }
                }
            }
            DomainWork::RestoreFacts(old) => {
                facts = old;
            }
            DomainWork::Check(term) => match term {
                VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {}
                VclTerm::Let {
                    var, ty, val, body, ..
                } => {
                    work.push(DomainWork::LetAfterVal {
                        var: *var,
                        ty,
                        val,
                        body,
                    });
                    work.push(DomainWork::Check(val));
                }
                VclTerm::Unary { op, expr, origin } => {
                    work.push(DomainWork::CheckUnaryOp {
                        op: *op,
                        expr,
                        origin,
                    });
                    work.push(DomainWork::Check(expr));
                }
                VclTerm::TupleProj { tuple: expr, .. }
                | VclTerm::SomeLit { value: expr, .. }
                | VclTerm::FieldProj { base: expr, .. }
                | VclTerm::StepContinue { state: expr, .. }
                | VclTerm::StepReturn { value: expr, .. } => {
                    work.push(DomainWork::Check(expr));
                }
                VclTerm::Binary {
                    op,
                    lhs,
                    rhs,
                    origin,
                } => {
                    work.push(DomainWork::CheckBinaryOp {
                        op: *op,
                        lhs,
                        rhs,
                        origin,
                    });
                    work.push(DomainWork::Check(rhs));
                    work.push(DomainWork::Check(lhs));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    work.push(DomainWork::IfAfterCond {
                        cond,
                        then_branch,
                        else_branch,
                    });
                    work.push(DomainWork::Check(cond));
                }
                VclTerm::Call {
                    callee,
                    args,
                    origin,
                } => {
                    work.push(DomainWork::CheckCallReq {
                        callee: *callee,
                        args,
                        origin,
                    });
                    for a in args.iter().rev() {
                        work.push(DomainWork::Check(a));
                    }
                }
                VclTerm::TupleLit { items, .. }
                | VclTerm::ListLit { items, .. }
                | VclTerm::StructLit { fields: items, .. } => {
                    for i in items.iter().rev() {
                        work.push(DomainWork::Check(i));
                    }
                }
                VclTerm::ListCons { head, tail, .. } => {
                    work.push(DomainWork::Check(tail));
                    work.push(DomainWork::Check(head));
                }
                VclTerm::MapLit { entries, .. } => {
                    for (k, v) in entries.iter().rev() {
                        work.push(DomainWork::Check(v));
                        work.push(DomainWork::Check(k));
                    }
                }
                VclTerm::EnumLit { payload, .. } => {
                    if let Some(p) = payload {
                        work.push(DomainWork::Check(p));
                    }
                }
                VclTerm::Match {
                    scrutinee,
                    arms,
                    origin,
                } => {
                    work.push(DomainWork::MatchAfterScrut {
                        scrutinee,
                        arms,
                        origin,
                    });
                    work.push(DomainWork::Check(scrutinee));
                }
                VclTerm::Container { op, .. } => match op {
                    VclContainerOp::ListConcat { lhs, rhs } => {
                        work.push(DomainWork::Check(rhs));
                        work.push(DomainWork::Check(lhs));
                    }
                    VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                        work.push(DomainWork::Check(list));
                    }
                    VclContainerOp::ListGet { list, index } => {
                        work.push(DomainWork::Check(index));
                        work.push(DomainWork::Check(list));
                    }
                    VclContainerOp::ListContains { list, elem }
                    | VclContainerOp::ListPush { list, elem } => {
                        work.push(DomainWork::Check(elem));
                        work.push(DomainWork::Check(list));
                    }
                    VclContainerOp::MapLen { map }
                    | VclContainerOp::MapKeys { map }
                    | VclContainerOp::MapValues { map }
                    | VclContainerOp::BytesLen { bytes: map }
                    | VclContainerOp::BytesIsEmpty { bytes: map }
                    | VclContainerOp::BytesToList { bytes: map }
                    | VclContainerOp::BytesFromList { list: map } => {
                        work.push(DomainWork::Check(map));
                    }
                    VclContainerOp::MapContains { map, key }
                    | VclContainerOp::MapGet { map, key }
                    | VclContainerOp::MapRemove { map, key }
                    | VclContainerOp::BytesGet {
                        bytes: map,
                        index: key,
                    } => {
                        work.push(DomainWork::Check(key));
                        work.push(DomainWork::Check(map));
                    }
                    VclContainerOp::MapSet { map, key, val }
                    | VclContainerOp::BytesSlice {
                        bytes: map,
                        start: key,
                        end: val,
                    } => {
                        work.push(DomainWork::Check(val));
                        work.push(DomainWork::Check(key));
                        work.push(DomainWork::Check(map));
                    }
                },
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    origin,
                }
                | VclTerm::ListFold {
                    coll,
                    init,
                    step_def,
                    env_args,
                    origin,
                } => {
                    work.push(DomainWork::CheckHigherOrderReq {
                        callee_def: *step_def,
                        env_args,
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(DomainWork::Check(a));
                    }
                    work.push(DomainWork::Check(init));
                    work.push(DomainWork::Check(coll));
                }
                VclTerm::ListMap {
                    list,
                    map_def: callee_def,
                    env_args,
                    origin,
                }
                | VclTerm::ListFilter {
                    list,
                    pred_def: callee_def,
                    env_args,
                    origin,
                } => {
                    work.push(DomainWork::CheckHigherOrderReq {
                        callee_def: *callee_def,
                        env_args,
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(DomainWork::Check(a));
                    }
                    work.push(DomainWork::Check(list));
                }
                VclTerm::MapMapValues {
                    map,
                    map_def,
                    env_args,
                    origin,
                } => {
                    work.push(DomainWork::CheckHigherOrderReq {
                        callee_def: *map_def,
                        env_args,
                        origin,
                    });
                    for a in env_args.iter().rev() {
                        work.push(DomainWork::Check(a));
                    }
                    work.push(DomainWork::Check(map));
                }
                VclTerm::CheckedCheck {
                    inner_ty,
                    pred,
                    expr,
                    origin,
                } => {
                    work.push(DomainWork::CheckCheckedCheck {
                        inner_ty,
                        pred: *pred,
                        expr,
                        origin,
                    });
                    work.push(DomainWork::Check(expr));
                }
                VclTerm::CheckedFromProved {
                    site_id,
                    inner_ty,
                    pred,
                    expr,
                    origin,
                } => {
                    work.push(DomainWork::CheckCheckedFromProved {
                        site_id: *site_id,
                        inner_ty,
                        pred: *pred,
                        expr,
                        origin,
                    });
                    work.push(DomainWork::Check(expr));
                }
                VclTerm::CheckedValue { expr, origin } => {
                    work.push(DomainWork::CheckCheckedValue { expr, origin });
                    work.push(DomainWork::Check(expr));
                }
                VclTerm::IntCast { expr, .. } => {
                    work.push(DomainWork::Check(expr));
                }
            },
            DomainWork::LetAfterVal { var, ty, val, body } => {
                let val_canon = CanonTerm::from_term(val, &facts.alias_env);
                let mut shadowed = BTreeSet::new();
                shadowed.insert(var);
                let mut inner_facts = facts.without_vars(&shadowed);
                if let Some(vc) = val_canon
                    && !vc.mentions_any(&shadowed)
                {
                    inner_facts.alias_env.insert(var, vc);
                }
                if let VclType::Checked { inner, pred } = ty {
                    inject_checked_term_facts(
                        &VclTerm::var(var),
                        inner,
                        *pred,
                        reg,
                        &mut inner_facts,
                    );
                }
                set_facts_with_restore(&mut work, &mut facts, inner_facts);
                let prev = scope.insert(var, ty.clone());
                work.push(DomainWork::RestoreScope(vec![(var, prev)]));
                work.push(DomainWork::Check(body));
            }
            DomainWork::IfAfterCond {
                cond,
                then_branch,
                else_branch,
            } => {
                if facts.is_provably_true(cond) {
                    let next = facts.with_true_cond(cond);
                    set_facts_with_restore(&mut work, &mut facts, next);
                    work.push(DomainWork::Check(then_branch));
                } else if facts.is_provably_false(cond) {
                    let next = facts.with_false_cond(cond);
                    set_facts_with_restore(&mut work, &mut facts, next);
                    work.push(DomainWork::Check(else_branch));
                } else {
                    work.push(DomainWork::EnterIfBranch {
                        cond,
                        branch: else_branch,
                        assume_true: false,
                    });
                    let then_facts = facts.with_true_cond(cond);
                    set_facts_with_restore(&mut work, &mut facts, then_facts);
                    work.push(DomainWork::Check(then_branch));
                }
            }
            DomainWork::EnterIfBranch {
                cond,
                branch,
                assume_true,
            } => {
                let next = if assume_true {
                    facts.with_true_cond(cond)
                } else {
                    facts.with_false_cond(cond)
                };
                set_facts_with_restore(&mut work, &mut facts, next);
                work.push(DomainWork::Check(branch));
            }
            DomainWork::MatchAfterScrut {
                scrutinee,
                arms,
                origin,
            } => {
                let scrut_ty = typecheck_term(scrutinee, &scope, reg, def_name)?;
                if scrut_ty == VclType::Bool {
                    let mut seen_unguarded_true = false;
                    let mut seen_unguarded_false = false;
                    let bool_refinements: Vec<Option<bool>> = arms
                        .iter()
                        .map(|arm| match &arm.pattern {
                            VclPattern::Lit(VclValue::Bool(true)) => {
                                if arm.guard.is_none() {
                                    seen_unguarded_true = true;
                                }
                                Some(true)
                            }
                            VclPattern::Lit(VclValue::Bool(false)) => {
                                if arm.guard.is_none() {
                                    seen_unguarded_false = true;
                                }
                                Some(false)
                            }
                            VclPattern::Wildcard | VclPattern::Bind(_) => {
                                let refined = if seen_unguarded_true && !seen_unguarded_false {
                                    Some(false)
                                } else if seen_unguarded_false && !seen_unguarded_true {
                                    Some(true)
                                } else {
                                    None
                                };
                                if arm.guard.is_none() {
                                    seen_unguarded_true = true;
                                    seen_unguarded_false = true;
                                }
                                refined
                            }
                            _ => None,
                        })
                        .collect();
                    for (arm, bool_refinement) in arms.iter().zip(bool_refinements).rev() {
                        work.push(DomainWork::EnterMatchArm {
                            scrutinee,
                            scrut_ty: scrut_ty.clone(),
                            arm,
                            bool_refinement,
                            origin,
                        });
                    }
                } else {
                    for arm in arms.iter().rev() {
                        work.push(DomainWork::EnterMatchArm {
                            scrutinee,
                            scrut_ty: scrut_ty.clone(),
                            arm,
                            bool_refinement: None,
                            origin,
                        });
                    }
                }
            }
            DomainWork::EnterMatchArm {
                scrutinee,
                scrut_ty,
                arm,
                bool_refinement,
                origin,
            } => {
                let mut arm_bindings = BTreeMap::new();
                check_pattern(
                    &arm.pattern,
                    &scrut_ty,
                    reg,
                    def_name,
                    &mut arm_bindings,
                    origin,
                )?;
                let bound: BTreeSet<VarId> = arm_bindings.keys().copied().collect();
                let mut arm_reachable = true;

                // Refine path facts when matching on a `Bool`-typed scrutinee (`true` / `false` /
                // complementary `_` or `Bind` arms) or on `if cond then StepReturn(..) else StepContinue(..)`
                // (and its symmetric forms) emitted for partial early returns.
                // CRITICAL: evaluate `scrutinee` / `cond` strictly in the OUTER `facts` scope FIRST,
                // then strip all facts mentioning pattern-bound variables via `without_vars(&bound)`
                // so outer facts can never leak onto a shadowed pattern binder.
                let mut refined_outer_facts: Option<PathFacts> = None;
                if let Some(expected_bool) = bool_refinement {
                    if (expected_bool && facts.is_provably_false(scrutinee))
                        || (!expected_bool && facts.is_provably_true(scrutinee))
                    {
                        arm_reachable = false;
                    } else {
                        refined_outer_facts = Some(if expected_bool {
                            facts.with_true_cond(scrutinee)
                        } else {
                            facts.with_false_cond(scrutinee)
                        });
                    }
                } else if let VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } = scrutinee
                {
                    match &arm.pattern {
                        VclPattern::StepContinue(_) => {
                            let tr = always_returns_step(then_branch);
                            let er = always_returns_step(else_branch);
                            if tr && er {
                                arm_reachable = false;
                            } else if tr {
                                refined_outer_facts = Some(facts.with_false_cond(cond));
                            } else if er {
                                refined_outer_facts = Some(facts.with_true_cond(cond));
                            }
                        }
                        VclPattern::StepReturn(_) => {
                            let tc = always_continues_step(then_branch);
                            let ec = always_continues_step(else_branch);
                            if tc && ec {
                                arm_reachable = false;
                            } else if tc {
                                refined_outer_facts = Some(facts.with_false_cond(cond));
                            } else if ec {
                                refined_outer_facts = Some(facts.with_true_cond(cond));
                            }
                        }
                        _ => {}
                    }
                }
                if !arm_reachable && arm.guard.is_none() {
                    continue;
                }
                let mut arm_facts = match refined_outer_facts {
                    Some(ref outer) => outer.without_vars(&bound),
                    None => facts.without_vars(&bound),
                };
                if let (Some(expected_bool), VclPattern::Bind(vid)) =
                    (bool_refinement, &arm.pattern)
                {
                    arm_facts
                        .alias_env
                        .insert(*vid, CanonTerm::Lit(VclValue::Bool(expected_bool)));
                }
                for (vid, bty) in &arm_bindings {
                    if let VclType::Checked { inner, pred } = bty {
                        inject_checked_term_facts(
                            &VclTerm::var(*vid),
                            inner,
                            *pred,
                            reg,
                            &mut arm_facts,
                        );
                    }
                }
                set_facts_with_restore(&mut work, &mut facts, arm_facts);
                let mut saved = Vec::with_capacity(arm_bindings.len());
                for (vid, bty) in arm_bindings {
                    let prev = scope.insert(vid, bty);
                    saved.push((vid, prev));
                }
                work.push(DomainWork::RestoreScope(saved));
                if let Some(g) = &arm.guard {
                    if arm_reachable {
                        work.push(DomainWork::MatchAfterGuard {
                            guard: g,
                            body: &arm.body,
                        });
                    }
                    work.push(DomainWork::Check(g));
                } else {
                    work.push(DomainWork::Check(&arm.body));
                }
            }
            DomainWork::MatchAfterGuard { guard, body } => {
                if !facts.is_provably_false(guard) {
                    let next = facts.with_true_cond(guard);
                    set_facts_with_restore(&mut work, &mut facts, next);
                    work.push(DomainWork::Check(body));
                }
            }
            DomainWork::CheckUnaryOp { op, expr, origin } => {
                let expr_ty = typecheck_term(expr, &scope, reg, def_name)?;
                match (op, &expr_ty) {
                    (VclUnaryOp::Neg, VclType::Int) | (VclUnaryOp::Not, VclType::Bool) => {}
                    (VclUnaryOp::Neg, VclType::I64) => {
                        if !facts.is_fixed_neg_safe(expr) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "i64_neg",
                                origin: origin.clone(),
                            });
                        }
                    }
                    _ => {
                        return Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "unsupported_unary",
                            origin: origin.clone(),
                        });
                    }
                }
            }
            DomainWork::CheckBinaryOp {
                op,
                lhs,
                rhs,
                origin,
            } => {
                let lty = typecheck_term(lhs, &scope, reg, def_name)?;
                let rty = typecheck_term(rhs, &scope, reg, def_name)?;
                match (op, &lty, &rty) {
                    (VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul, VclType::Int, VclType::Int) => {
                    }
                    (VclBinOp::Div, VclType::Int, VclType::Int) => {
                        if !facts.is_nonzero(rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "div",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            });
                        }
                    }
                    (VclBinOp::Mod, VclType::Int, VclType::Int) => {
                        if !facts.is_nonzero(rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "mod",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            });
                        }
                    }
                    (VclBinOp::Eq | VclBinOp::Ne, a, b) if a == b => {}
                    (
                        VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                        VclType::Int,
                        VclType::Int,
                    ) => {}
                    (op, a, b) if a == b && FixedIntKind::from_vcl_type(a).is_some() => {
                        let kind = FixedIntKind::from_vcl_type(a).unwrap();
                        match op {
                            VclBinOp::Add => {
                                if !facts.is_fixed_add_safe(kind, lhs, rhs) {
                                    return Err(KernelError::UnresolvedDomainCheck {
                                        def: def_name.to_string(),
                                        op: kind.add_op(),
                                        origin: origin.clone(),
                                    });
                                }
                            }
                            VclBinOp::Sub => {
                                if !facts.is_fixed_sub_safe(kind, lhs, rhs) {
                                    return Err(KernelError::UnresolvedDomainCheck {
                                        def: def_name.to_string(),
                                        op: kind.sub_op(),
                                        origin: origin.clone(),
                                    });
                                }
                            }
                            VclBinOp::Mul => {
                                if !facts.is_fixed_mul_safe(kind, lhs, rhs) {
                                    return Err(KernelError::UnresolvedDomainCheck {
                                        def: def_name.to_string(),
                                        op: kind.mul_op(),
                                        origin: origin.clone(),
                                    });
                                }
                            }
                            VclBinOp::Div => {
                                if !facts.is_fixed_div_mod_safe(kind, lhs, rhs) {
                                    return Err(KernelError::UnresolvedDomainCheck {
                                        def: def_name.to_string(),
                                        op: kind.div_op(),
                                        origin: rhs.origin().cloned().or_else(|| origin.clone()),
                                    });
                                }
                            }
                            VclBinOp::Mod => {
                                if !facts.is_fixed_div_mod_safe(kind, lhs, rhs) {
                                    return Err(KernelError::UnresolvedDomainCheck {
                                        def: def_name.to_string(),
                                        op: kind.rem_op(),
                                        origin: rhs.origin().cloned().or_else(|| origin.clone()),
                                    });
                                }
                            }
                            VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge => {}
                            VclBinOp::Eq | VclBinOp::Ne => unreachable!(),
                        }
                    }
                    _ => {
                        return Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "unsupported_binop",
                            origin: origin.clone(),
                        });
                    }
                }
            }
            DomainWork::CheckCallReq {
                callee,
                args,
                origin,
            } => {
                let target = reg
                    .defs
                    .get(&callee)
                    .ok_or(KernelError::UnknownDefinition { id: callee })?;
                if let Some(req) = &target.requires
                    && !can_discharge_callee_req(req, &target.params, args, &facts)
                {
                    return Err(KernelError::UnresolvedCalleePrecondition {
                        caller: def_name.to_string(),
                        callee: target.name.clone(),
                        origin: origin.clone(),
                    });
                }
            }
            DomainWork::CheckHigherOrderReq {
                callee_def,
                env_args,
                origin,
            } => {
                check_higher_order_callee_req(def_name, callee_def, env_args, &facts, reg, origin)?;
            }
            DomainWork::CheckCheckedCheck {
                inner_ty,
                pred,
                expr,
                origin,
            } => {
                let checked_ty = VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred,
                };
                reg.validate_type(&checked_ty)?;
                let ety = typecheck_term(expr, &scope, reg, def_name)?;
                if &ety != inner_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Checked::check argument in {def_name}"),
                        expected: inner_ty.to_string(),
                        actual: ety.to_string(),
                        origin: expr.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            DomainWork::CheckCheckedValue { expr, origin } => {
                let ety = typecheck_term(expr, &scope, reg, def_name)?;
                match ety {
                    VclType::Checked { inner, pred } => {
                        inject_checked_term_facts(expr, &inner, pred, reg, &mut facts);
                    }
                    other => {
                        return Err(KernelError::TypeMismatch {
                            context: format!("Checked::value receiver in {def_name}"),
                            expected: "Checked<T, P>".to_string(),
                            actual: other.to_string(),
                            origin: expr.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
            }
            DomainWork::CheckCheckedFromProved {
                site_id,
                inner_ty,
                pred,
                expr,
                origin,
            } => {
                let checked_ty = VclType::Checked {
                    inner: Box::new(inner_ty.clone()),
                    pred,
                };
                reg.validate_type(&checked_ty)?;
                let ety = typecheck_term(expr, &scope, reg, def_name)?;
                if &ety != inner_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("Checked::from_proved argument in {def_name}"),
                        expected: inner_ty.to_string(),
                        actual: ety.to_string(),
                        origin: expr.origin().cloned().or_else(|| origin.clone()),
                    });
                }
                let pred_def = reg
                    .defs
                    .get(&pred)
                    .copied()
                    .ok_or(KernelError::UnknownDefinition { id: pred })?;
                if allow_unproved_checked_sites {
                    continue;
                }
                let active_prefix = admitted_prefix.or(reg.admitted_env);
                let pred_call = VclTerm::Call {
                    callee: pred,
                    args: vec![expr.clone()],
                    origin: None,
                };
                let discharged = current_def_id
                    .is_some_and(|did| verified_sites.contains(&(did, site_id)))
                    || facts.is_provably_true(&pred_call)
                    || can_discharge_callee_req(
                        &pred_def.body,
                        &pred_def.params,
                        std::slice::from_ref(expr),
                        &facts,
                    )
                    || (crate::proof::free_vars_term(expr).is_empty()
                        && active_prefix.is_some_and(|aenv| {
                            matches!(
                                crate::eval::eval_closed(aenv, &pred_call, 1_000),
                                Ok((VclValue::Bool(true), _))
                            )
                        }))
                    || (current_def_id.is_none()
                        && active_prefix.is_some_and(|aenv| {
                            discharged_by_admitted_checked_schema(
                                aenv, inner_ty, pred, expr, &scope, &facts, reg,
                            )
                        }))
                    || (current_def_id.is_none()
                        && reg.extra_checked_schemas.iter().any(|s| {
                            schema_discharges(s, inner_ty, pred, expr, &scope, &facts, reg)
                        }));
                if !discharged {
                    return Err(KernelError::UnresolvedCheckedConstruct {
                        def: def_name.to_string(),
                        pred: pred_def.name.clone(),
                        site_id,
                        origin: origin.clone(),
                    });
                }
            }
        }
    }
    Ok(())
}

#[derive(Debug, Clone)]
pub(crate) struct VerifiedCheckedSchema {
    params: Vec<(VarId, VclType)>,
    guards: Vec<(VclTerm, bool)>,
    inner_ty: VclType,
    pred: DefId,
    expr_pattern: VclTerm,
}

pub(crate) fn extract_verified_schemas_for_sites(
    def: &VclDef,
    allowed_sites: &BTreeSet<u32>,
    out: &mut Vec<VerifiedCheckedSchema>,
) {
    extract_verified_schemas_from_def(def, Some(allowed_sites), None, out);
}

fn extract_verified_schemas_from_def(
    def: &VclDef,
    allowed_sites: Option<&BTreeSet<u32>>,
    target_pred: Option<DefId>,
    out: &mut Vec<VerifiedCheckedSchema>,
) {
    let params: Vec<(VarId, VclType)> =
        def.params.iter().map(|(v, _, t)| (*v, t.clone())).collect();
    let param_set: BTreeSet<VarId> = params.iter().map(|(v, _)| *v).collect();
    let mut init_guards = Vec::new();
    if let Some(req) = &def.requires {
        init_guards.push((req.clone(), true));
    }

    type SchemaWork<'a> = (&'a VclTerm, Vec<(VclTerm, bool)>, BTreeMap<VarId, VclTerm>);
    let mut work: Vec<SchemaWork<'_>> = vec![(&def.body, init_guards, BTreeMap::new())];

    while let Some((term, guards, let_subst)) = work.pop() {
        match term {
            VclTerm::CheckedFromProved {
                site_id,
                inner_ty,
                pred,
                expr,
                ..
            } => {
                work.push((expr, guards.clone(), let_subst.clone()));
                if target_pred.is_none_or(|tp| *pred == tp)
                    && allowed_sites.is_none_or(|s| s.contains(site_id))
                    && let Ok(subst_expr) = crate::proof::try_subst_term_many(expr, &let_subst)
                    && crate::proof::free_vars_term(&subst_expr).is_subset(&param_set)
                    && guards
                        .iter()
                        .all(|(g, _)| crate::proof::free_vars_term(g).is_subset(&param_set))
                {
                    out.push(VerifiedCheckedSchema {
                        params: params.clone(),
                        guards,
                        inner_ty: inner_ty.clone(),
                        pred: *pred,
                        expr_pattern: subst_expr,
                    });
                }
            }
            VclTerm::Let { var, val, body, .. } => {
                work.push((val, guards.clone(), let_subst.clone()));
                if let Ok(subst_val) = crate::proof::try_subst_term_many(val, &let_subst) {
                    let mut next_subst = let_subst;
                    next_subst.insert(*var, subst_val);
                    work.push((body, guards, next_subst));
                }
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                work.push((cond, guards.clone(), let_subst.clone()));
                if let Ok(subst_cond) = crate::proof::try_subst_term_many(cond, &let_subst) {
                    let mut then_guards = guards.clone();
                    then_guards.push((subst_cond.clone(), true));
                    work.push((then_branch, then_guards, let_subst.clone()));

                    let mut else_guards = guards;
                    else_guards.push((subst_cond, false));
                    work.push((else_branch, else_guards, let_subst));
                }
            }
            VclTerm::Unary { expr, .. }
            | VclTerm::TupleProj { tuple: expr, .. }
            | VclTerm::SomeLit { value: expr, .. }
            | VclTerm::FieldProj { base: expr, .. }
            | VclTerm::StepContinue { state: expr, .. }
            | VclTerm::StepReturn { value: expr, .. }
            | VclTerm::CheckedCheck { expr, .. }
            | VclTerm::CheckedValue { expr, .. }
            | VclTerm::IntCast { expr, .. }
            | VclTerm::EnumLit {
                payload: Some(expr),
                ..
            } => {
                work.push((expr, guards, let_subst));
            }
            VclTerm::Binary { lhs, rhs, .. }
            | VclTerm::ListCons {
                head: lhs,
                tail: rhs,
                ..
            } => {
                work.push((rhs, guards.clone(), let_subst.clone()));
                work.push((lhs, guards, let_subst));
            }
            VclTerm::Call { args, .. }
            | VclTerm::TupleLit { items: args, .. }
            | VclTerm::ListLit { items: args, .. }
            | VclTerm::StructLit { fields: args, .. } => {
                for a in args {
                    work.push((a, guards.clone(), let_subst.clone()));
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries {
                    work.push((k, guards.clone(), let_subst.clone()));
                    work.push((v, guards.clone(), let_subst.clone()));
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
                    work.push((b, guards.clone(), let_subst.clone()));
                    work.push((a, guards, let_subst));
                }
                VclContainerOp::ListLen { list: a }
                | VclContainerOp::ListSumInt { list: a }
                | VclContainerOp::MapLen { map: a }
                | VclContainerOp::MapKeys { map: a }
                | VclContainerOp::MapValues { map: a }
                | VclContainerOp::BytesLen { bytes: a }
                | VclContainerOp::BytesIsEmpty { bytes: a }
                | VclContainerOp::BytesToList { bytes: a }
                | VclContainerOp::BytesFromList { list: a } => work.push((a, guards, let_subst)),
                VclContainerOp::BytesGet { bytes: a, index: b } => {
                    work.push((b, guards.clone(), let_subst.clone()));
                    work.push((a, guards, let_subst));
                }
                VclContainerOp::MapSet { map, key, val }
                | VclContainerOp::BytesSlice {
                    bytes: map,
                    start: key,
                    end: val,
                } => {
                    work.push((val, guards.clone(), let_subst.clone()));
                    work.push((key, guards.clone(), let_subst.clone()));
                    work.push((map, guards, let_subst));
                }
            },
            _ => {}
        }
    }
}

fn match_schema_pattern(
    pat: &VclTerm,
    actual: &VclTerm,
    schema_vars: &BTreeSet<VarId>,
    subst: &mut BTreeMap<VarId, VclTerm>,
) -> bool {
    if let VclTerm::Var { id, .. } = pat
        && schema_vars.contains(id)
    {
        if let Some(prev) = subst.get(id) {
            return crate::proof::terms_alpha_eq(prev, actual);
        }
        subst.insert(*id, actual.clone());
        return true;
    }

    match (pat, actual) {
        (VclTerm::Lit { value: va, .. }, VclTerm::Lit { value: vb, .. }) => va == vb,
        (VclTerm::Var { id: ia, .. }, VclTerm::Var { id: ib, .. }) => {
            !schema_vars.contains(ia) && ia == ib
        }
        (
            VclTerm::Unary {
                op: oa, expr: ea, ..
            },
            VclTerm::Unary {
                op: ob, expr: eb, ..
            },
        ) => oa == ob && match_schema_pattern(ea, eb, schema_vars, subst),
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
                && match_schema_pattern(la, lb, schema_vars, subst)
                && match_schema_pattern(ra, rb, schema_vars, subst)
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
                    .all(|(x, y)| match_schema_pattern(x, y, schema_vars, subst))
        }
        (VclTerm::TupleLit { items: ia, .. }, VclTerm::TupleLit { items: ib, .. }) => {
            ia.len() == ib.len()
                && ia
                    .iter()
                    .zip(ib)
                    .all(|(x, y)| match_schema_pattern(x, y, schema_vars, subst))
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
        ) => ia == ib && match_schema_pattern(ta, tb, schema_vars, subst),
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
        ) => ta == tb && match_schema_pattern(va, vb, schema_vars, subst),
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
                    .all(|(x, y)| match_schema_pattern(x, y, schema_vars, subst))
        }
        (
            VclTerm::ListCons {
                head: ha, tail: ta, ..
            },
            VclTerm::ListCons {
                head: hb, tail: tb, ..
            },
        ) => {
            match_schema_pattern(ha, hb, schema_vars, subst)
                && match_schema_pattern(ta, tb, schema_vars, subst)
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
                    .all(|(x, y)| match_schema_pattern(x, y, schema_vars, subst))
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
        ) => fa == fb && match_schema_pattern(ba, bb, schema_vars, subst),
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
                    (Some(x), Some(y)) => match_schema_pattern(x, y, schema_vars, subst),
                    _ => false,
                }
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
        ) => ta == tb && pa == pb && match_schema_pattern(ea, eb, schema_vars, subst),
        (VclTerm::CheckedValue { expr: ea, .. }, VclTerm::CheckedValue { expr: eb, .. }) => {
            match_schema_pattern(ea, eb, schema_vars, subst)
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
        ) => fa == fb && ta == tb && ca == cb && match_schema_pattern(ea, eb, schema_vars, subst),
        (VclTerm::Container { op: oa, .. }, VclTerm::Container { op: ob, .. }) => match (oa, ob) {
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
                match_schema_pattern(a1, b1, schema_vars, subst)
                    && match_schema_pattern(a2, b2, schema_vars, subst)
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
            | (
                VclContainerOp::BytesToList { bytes: a1 },
                VclContainerOp::BytesToList { bytes: b1 },
            )
            | (
                VclContainerOp::BytesFromList { list: a1 },
                VclContainerOp::BytesFromList { list: b1 },
            ) => match_schema_pattern(a1, b1, schema_vars, subst),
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
                match_schema_pattern(a1, b1, schema_vars, subst)
                    && match_schema_pattern(a2, b2, schema_vars, subst)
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
                match_schema_pattern(a1, b1, schema_vars, subst)
                    && match_schema_pattern(a2, b2, schema_vars, subst)
                    && match_schema_pattern(a3, b3, schema_vars, subst)
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_trivially_inhabited_type(ty: &VclType) -> bool {
    matches!(
        ty,
        VclType::Unit
            | VclType::Bool
            | VclType::Int
            | VclType::I64
            | VclType::U64
            | VclType::U32
            | VclType::U8
            | VclType::Bytes
            | VclType::Option(_)
            | VclType::List(_)
            | VclType::Map(_, _)
    )
}

fn schema_discharges(
    schema: &VerifiedCheckedSchema,
    inner_ty: &VclType,
    pred: DefId,
    expr: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> bool {
    if &schema.inner_ty != inner_ty || schema.pred != pred {
        return false;
    }
    let schema_vars: BTreeSet<VarId> = schema.params.iter().map(|(v, _)| *v).collect();
    let mut subst = BTreeMap::new();
    if !match_schema_pattern(&schema.expr_pattern, expr, &schema_vars, &mut subst) {
        return false;
    }
    for (pvar, pty) in &schema.params {
        if let Some(bound_term) = subst.get(pvar) {
            if typecheck_term(bound_term, scope, reg, "checked schema")
                .ok()
                .as_ref()
                != Some(pty)
            {
                return false;
            }
        } else {
            let used_in_guard = schema
                .guards
                .iter()
                .any(|(g, _)| crate::proof::free_vars_term(g).contains(pvar));
            if used_in_guard || !is_trivially_inhabited_type(pty) {
                return false;
            }
        }
    }
    let mut sub_alias = BTreeMap::new();
    for (pvar, _) in &schema.params {
        let mapped = subst
            .get(pvar)
            .and_then(|t| CanonTerm::from_term(t, &facts.alias_env));
        sub_alias.insert(*pvar, mapped);
    }
    let callee_env = CanonEnv::Callee(&sub_alias);
    schema
        .guards
        .iter()
        .all(|(g, expected)| is_provably_bool(g, *expected, &callee_env, facts))
}

fn discharged_by_admitted_checked_schema(
    admitted_env: &AdmittedEnv,
    inner_ty: &VclType,
    pred: DefId,
    expr: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> bool {
    let mut schemas = Vec::new();
    for adef in admitted_env.defs.values() {
        extract_verified_schemas_from_def(&adef.def, None, Some(pred), &mut schemas);
    }
    schemas
        .iter()
        .any(|s| schema_discharges(s, inner_ty, pred, expr, scope, facts, reg))
}

fn always_returns_step(root: &VclTerm) -> bool {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::StepReturn { .. } => {}
            VclTerm::Let { body, .. } => stack.push(body),
            VclTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
            }
            _ => return false,
        }
    }
    true
}

fn always_continues_step(root: &VclTerm) -> bool {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
            VclTerm::StepContinue { .. } => {}
            VclTerm::Let { body, .. } => stack.push(body),
            VclTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
            }
            _ => return false,
        }
    }
    true
}

/// Fail-closed check for higher-order callbacks (`FoldUntil`, `ListFold`, `ListMap`,
/// `ListFilter`, `MapMapValues`): `env_args` are mapped from caller context, while
/// dynamic iteration parameters (state/key/element) remain opaque (`None`).
#[inline(never)]
fn check_higher_order_callee_req(
    caller_name: &str,
    callee: DefId,
    env_args: &[VclTerm],
    caller_facts: &PathFacts,
    reg: &TypeRegistry<'_>,
    origin: &Option<SourceOrigin>,
) -> Result<(), KernelError> {
    let target = reg
        .defs
        .get(&callee)
        .ok_or(KernelError::UnknownDefinition { id: callee })?;
    let Some(req) = &target.requires else {
        return Ok(());
    };
    let mut sub_alias = BTreeMap::new();
    for (idx, (vid, _, _)) in target.params.iter().enumerate() {
        let mapped = env_args
            .get(idx)
            .and_then(|arg| CanonTerm::from_term(arg, &caller_facts.alias_env));
        sub_alias.insert(*vid, mapped);
    }
    if !is_provably_bool(req, true, &CanonEnv::Callee(&sub_alias), caller_facts) {
        return Err(KernelError::UnresolvedCalleePrecondition {
            caller: caller_name.to_string(),
            callee: target.name.clone(),
            origin: origin.clone(),
        });
    }
    Ok(())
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
    is_provably_bool(req, true, &CanonEnv::Callee(&sub_alias), caller_facts)
}

fn is_provably_bool_canon(canon: &CanonTerm, expected: bool, facts: &PathFacts) -> bool {
    if let CanonTerm::Lit(VclValue::Bool(b)) = canon {
        return *b == expected;
    }
    if expected && facts.known_true.contains(canon) {
        return true;
    }
    if !expected && facts.known_false.contains(canon) {
        return true;
    }
    match canon {
        CanonTerm::Unary(VclUnaryOp::Not, inner) => is_provably_bool_canon(inner, !expected, facts),
        CanonTerm::Binary(op, cl, cr) => {
            if let (CanonTerm::Lit(lv), CanonTerm::Lit(rv)) = (cl.as_ref(), cr.as_ref())
                && let Some(res) = eval_lit_binop(*op, lv, rv)
            {
                return res == expected;
            }
            match (op, expected) {
                (VclBinOp::Ne, true) | (VclBinOp::Eq, false) => {
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cr.as_ref()
                        && is_provably_bool_canon(cl, !*b, facts)
                    {
                        return true;
                    }
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cl.as_ref()
                        && is_provably_bool_canon(cr, !*b, facts)
                    {
                        return true;
                    }
                    if is_zero_num_term(cr) && facts.is_nonzero_canon(cl) {
                        return true;
                    }
                    if is_zero_num_term(cl) && facts.is_nonzero_canon(cr) {
                        return true;
                    }
                    let ne_lr = CanonTerm::Binary(VclBinOp::Ne, cl.clone(), cr.clone());
                    let ne_rl = CanonTerm::Binary(VclBinOp::Ne, cr.clone(), cl.clone());
                    let eq_lr = CanonTerm::Binary(VclBinOp::Eq, cl.clone(), cr.clone());
                    let eq_rl = CanonTerm::Binary(VclBinOp::Eq, cr.clone(), cl.clone());
                    facts.known_true.contains(&ne_lr)
                        || facts.known_true.contains(&ne_rl)
                        || facts.known_false.contains(&eq_lr)
                        || facts.known_false.contains(&eq_rl)
                }
                (VclBinOp::Eq, true) | (VclBinOp::Ne, false) => {
                    if cl == cr {
                        return true;
                    }
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cr.as_ref()
                        && is_provably_bool_canon(cl, *b, facts)
                    {
                        return true;
                    }
                    if let CanonTerm::Lit(VclValue::Bool(b)) = cl.as_ref()
                        && is_provably_bool_canon(cr, *b, facts)
                    {
                        return true;
                    }
                    let eq_lr = CanonTerm::Binary(VclBinOp::Eq, cl.clone(), cr.clone());
                    let eq_rl = CanonTerm::Binary(VclBinOp::Eq, cr.clone(), cl.clone());
                    let ne_lr = CanonTerm::Binary(VclBinOp::Ne, cl.clone(), cr.clone());
                    let ne_rl = CanonTerm::Binary(VclBinOp::Ne, cr.clone(), cl.clone());
                    facts.known_true.contains(&eq_lr)
                        || facts.known_true.contains(&eq_rl)
                        || facts.known_false.contains(&ne_lr)
                        || facts.known_false.contains(&ne_rl)
                }
                (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => {
                    if cl == cr || facts.ge_pairs.contains(&((**cl).clone(), (**cr).clone())) {
                        return true;
                    }
                    if facts.has_fixed_bound(cl) || facts.has_fixed_bound(cr) {
                        let kind = facts
                            .infer_fixed_kind(cl)
                            .or_else(|| facts.infer_fixed_kind(cr));
                        let (l_lo, _) = facts.fixed_bounds_with_kind(cl, kind);
                        let (_, r_hi) = facts.fixed_bounds_with_kind(cr, kind);
                        return l_lo >= r_hi;
                    }
                    false
                }
                (VclBinOp::Gt, true) | (VclBinOp::Le, false) => {
                    if facts.has_fixed_bound(cl) || facts.has_fixed_bound(cr) {
                        let kind = facts
                            .infer_fixed_kind(cl)
                            .or_else(|| facts.infer_fixed_kind(cr));
                        let (l_lo, _) = facts.fixed_bounds_with_kind(cl, kind);
                        let (_, r_hi) = facts.fixed_bounds_with_kind(cr, kind);
                        return l_lo > r_hi;
                    }
                    false
                }
                (VclBinOp::Le, true) | (VclBinOp::Gt, false) => {
                    if cl == cr || facts.ge_pairs.contains(&((**cr).clone(), (**cl).clone())) {
                        return true;
                    }
                    if facts.has_fixed_bound(cl) || facts.has_fixed_bound(cr) {
                        let kind = facts
                            .infer_fixed_kind(cl)
                            .or_else(|| facts.infer_fixed_kind(cr));
                        let (_, l_hi) = facts.fixed_bounds_with_kind(cl, kind);
                        let (r_lo, _) = facts.fixed_bounds_with_kind(cr, kind);
                        return l_hi <= r_lo;
                    }
                    false
                }
                (VclBinOp::Lt, true) | (VclBinOp::Ge, false) => {
                    if facts.has_fixed_bound(cl) || facts.has_fixed_bound(cr) {
                        let kind = facts
                            .infer_fixed_kind(cl)
                            .or_else(|| facts.infer_fixed_kind(cr));
                        let (_, l_hi) = facts.fixed_bounds_with_kind(cl, kind);
                        let (r_lo, _) = facts.fixed_bounds_with_kind(cr, kind);
                        return l_hi < r_lo;
                    }
                    false
                }
                _ => false,
            }
        }
        CanonTerm::If(c, then_b, else_b) => {
            if is_provably_bool_canon(c, true, facts) {
                return is_provably_bool_canon(then_b, expected, facts);
            }
            if is_provably_bool_canon(c, false, facts) {
                return is_provably_bool_canon(else_b, expected, facts);
            }
            let then_is_true = **then_b == CanonTerm::Lit(VclValue::Bool(true));
            let then_is_false = **then_b == CanonTerm::Lit(VclValue::Bool(false));
            let else_is_true = **else_b == CanonTerm::Lit(VclValue::Bool(true));
            let else_is_false = **else_b == CanonTerm::Lit(VclValue::Bool(false));
            if else_is_false {
                if expected {
                    is_provably_bool_canon(c, true, facts)
                        && is_provably_bool_canon(then_b, true, facts)
                } else {
                    is_provably_bool_canon(c, false, facts)
                        || is_provably_bool_canon(then_b, false, facts)
                }
            } else if then_is_true {
                if expected {
                    is_provably_bool_canon(c, true, facts)
                        || is_provably_bool_canon(else_b, true, facts)
                } else {
                    is_provably_bool_canon(c, false, facts)
                        && is_provably_bool_canon(else_b, false, facts)
                }
            } else if then_is_false && else_is_true {
                is_provably_bool_canon(c, !expected, facts)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn is_provably_bool(cond: &VclTerm, expected: bool, env: &CanonEnv<'_>, facts: &PathFacts) -> bool {
    if let Some(canon) = CanonTerm::from_term_env(cond, env) {
        return is_provably_bool_canon(&canon, expected, facts);
    }
    match cond {
        VclTerm::Lit {
            value: VclValue::Bool(b),
            ..
        } => *b == expected,
        VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr,
            ..
        } => is_provably_bool(expr, !expected, env, facts),
        VclTerm::If {
            cond: c,
            then_branch,
            else_branch,
            ..
        } => {
            if is_provably_bool(c, true, env, facts) {
                return is_provably_bool(then_branch, expected, env, facts);
            }
            if is_provably_bool(c, false, env, facts) {
                return is_provably_bool(else_branch, expected, env, facts);
            }
            let then_is_true = is_term_bool_lit(then_branch, true, env);
            let then_is_false = is_term_bool_lit(then_branch, false, env);
            let else_is_true = is_term_bool_lit(else_branch, true, env);
            let else_is_false = is_term_bool_lit(else_branch, false, env);
            if else_is_false {
                if expected {
                    is_provably_bool(c, true, env, facts)
                        && is_provably_bool(then_branch, true, env, facts)
                } else {
                    is_provably_bool(c, false, env, facts)
                        || is_provably_bool(then_branch, false, env, facts)
                }
            } else if then_is_true {
                if expected {
                    is_provably_bool(c, true, env, facts)
                        || is_provably_bool(else_branch, true, env, facts)
                } else {
                    is_provably_bool(c, false, env, facts)
                        && is_provably_bool(else_branch, false, env, facts)
                }
            } else if then_is_false && else_is_true {
                is_provably_bool(c, !expected, env, facts)
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(crate) fn compute_env_digest(
    env: &VclEnv,
    reg: &TypeRegistry<'_>,
    def_digests: &BTreeMap<DefId, String>,
) -> String {
    let mut env_hasher = Sha256::new();
    env_hasher.update(VCL_VERSION.as_bytes());
    if let Some(policy) = &env.source_policy_digest {
        env_hasher.update(b":source-policy:");
        env_hasher.update((policy.len() as u64).to_le_bytes());
        env_hasher.update(policy.as_bytes());
    }
    for (sid, s) in &reg.structs {
        env_hasher.update(b":S:");
        env_hasher.update(sid.0.to_le_bytes());
        for (fname, fty) in &s.fields {
            env_hasher.update(fname.as_bytes());
            env_hasher.update(b":");
            hash_type(fty, def_digests, reg, &mut env_hasher);
            env_hasher.update(b",");
        }
    }
    for (eid, e) in &reg.enums {
        env_hasher.update(b":E:");
        env_hasher.update(eid.0.to_le_bytes());
        for (vname, pty) in &e.variants {
            env_hasher.update(vname.as_bytes());
            env_hasher.update(b":");
            if let Some(t) = pty {
                hash_type(t, def_digests, reg, &mut env_hasher);
            }
            env_hasher.update(b",");
        }
    }
    for (id, digest) in def_digests {
        env_hasher.update(b":D:");
        env_hasher.update(id.0.to_le_bytes());
        env_hasher.update(digest.as_bytes());
    }
    hex_encode(&env_hasher.finalize())
}

pub(crate) fn compute_def_digest(
    def: &VclDef,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
) -> String {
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
        hash_type(ty, def_digests, reg, &mut hasher);
        hasher.update(b",");
    }
    hasher.update(b"->");
    hash_type(&def.ret_ty, def_digests, reg, &mut hasher);
    let mut next_idx = def.params.len() as u32;
    if let Some(req) = &def.requires {
        hasher.update(b":req:");
        hash_term(
            req,
            &var_indices,
            &mut next_idx,
            def_digests,
            reg,
            &mut hasher,
        );
    }
    hasher.update(b":body:");
    hash_term(
        &def.body,
        &var_indices,
        &mut next_idx,
        def_digests,
        reg,
        &mut hasher,
    );
    hex_encode(&hasher.finalize())
}

fn hash_type(
    ty: &VclType,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
    hasher: &mut Sha256,
) {
    hash_type_inner(
        ty,
        def_digests,
        reg,
        &mut BTreeSet::new(),
        &mut BTreeSet::new(),
        hasher,
    );
}

fn hash_type_inner(
    ty: &VclType,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
    visited_structs: &mut BTreeSet<StructId>,
    visited_enums: &mut BTreeSet<EnumId>,
    hasher: &mut Sha256,
) {
    match ty {
        VclType::Unit => hasher.update(b"()"),
        VclType::Bool => hasher.update(b"Bool"),
        VclType::Int => hasher.update(b"Int"),
        VclType::I64 => hasher.update(b"i64"),
        VclType::U64 => hasher.update(b"u64"),
        VclType::U32 => hasher.update(b"u32"),
        VclType::U8 => hasher.update(b"u8"),
        VclType::Bytes => hasher.update(b"Bytes"),
        VclType::Tuple(ts) => {
            hasher.update(b"Tup(");
            for t in ts {
                hash_type_inner(t, def_digests, reg, visited_structs, visited_enums, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclType::Option(t) => {
            hasher.update(b"Option<");
            hash_type_inner(t, def_digests, reg, visited_structs, visited_enums, hasher);
            hasher.update(b">");
        }
        VclType::List(t) => {
            hasher.update(b"List<");
            hash_type_inner(t, def_digests, reg, visited_structs, visited_enums, hasher);
            hasher.update(b">");
        }
        VclType::Map(k, v) => {
            hasher.update(b"Map<");
            hash_type_inner(k, def_digests, reg, visited_structs, visited_enums, hasher);
            hasher.update(b",");
            hash_type_inner(v, def_digests, reg, visited_structs, visited_enums, hasher);
            hasher.update(b">");
        }
        VclType::Struct(sid) => {
            hasher.update(b"Struct#");
            hasher.update(sid.0.to_le_bytes());
            if visited_structs.insert(*sid) {
                if let Some(s) = reg.structs.get(sid) {
                    hasher.update(b"{");
                    for (fname, fty) in &s.fields {
                        hasher.update(fname.as_bytes());
                        hasher.update(b":");
                        hash_type_inner(
                            fty,
                            def_digests,
                            reg,
                            visited_structs,
                            visited_enums,
                            hasher,
                        );
                        hasher.update(b",");
                    }
                    hasher.update(b"}");
                }
                visited_structs.remove(sid);
            }
        }
        VclType::Enum(eid) => {
            hasher.update(b"Enum#");
            hasher.update(eid.0.to_le_bytes());
            if visited_enums.insert(*eid) {
                if let Some(e) = reg.enums.get(eid) {
                    hasher.update(b"{");
                    for (vname, pty) in &e.variants {
                        hasher.update(vname.as_bytes());
                        hasher.update(b":");
                        if let Some(t) = pty {
                            hash_type_inner(
                                t,
                                def_digests,
                                reg,
                                visited_structs,
                                visited_enums,
                                hasher,
                            );
                        }
                        hasher.update(b",");
                    }
                    hasher.update(b"}");
                }
                visited_enums.remove(eid);
            }
        }
        VclType::Step { ret_ty, state_ty } => {
            hasher.update(b"Step<");
            hash_type_inner(
                ret_ty,
                def_digests,
                reg,
                visited_structs,
                visited_enums,
                hasher,
            );
            hasher.update(b",");
            hash_type_inner(
                state_ty,
                def_digests,
                reg,
                visited_structs,
                visited_enums,
                hasher,
            );
            hasher.update(b">");
        }
        VclType::Checked { inner, pred } => {
            hasher.update(b"Checked<");
            hash_type_inner(
                inner,
                def_digests,
                reg,
                visited_structs,
                visited_enums,
                hasher,
            );
            hasher.update(b",");
            hash_callee_ref(*pred, def_digests, hasher);
            hasher.update(b">");
        }
    }
}

fn hash_value(
    val: &VclValue,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
    hasher: &mut Sha256,
) {
    match val {
        VclValue::Unit => hasher.update(b"()"),
        VclValue::Bool(b) => {
            hasher.update(b"B:");
            hasher.update([u8::from(*b)]);
        }
        VclValue::Int(n) => {
            hasher.update(b"I:");
            hasher.update(n.to_string().as_bytes());
        }
        VclValue::U64(u) => {
            hasher.update(b"U:");
            hasher.update(u.to_le_bytes());
        }
        VclValue::I64(i) => {
            hasher.update(b"I64:");
            hasher.update(i.to_le_bytes());
        }
        VclValue::U32(u) => {
            hasher.update(b"U32:");
            hasher.update(u.to_le_bytes());
        }
        VclValue::U8(u) => {
            hasher.update(b"U8:");
            hasher.update([*u]);
        }
        VclValue::Bytes(bs) => {
            hasher.update(b"Bytes:");
            hasher.update((bs.len() as u64).to_le_bytes());
            hasher.update(bs);
        }
        VclValue::Tuple(vs) => {
            hasher.update(b"T(");
            for v in vs {
                hash_value(v, def_digests, reg, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclValue::Option { elem_ty, value } => {
            hasher.update(b"O(");
            hash_type(elem_ty, def_digests, reg, hasher);
            match value {
                None => hasher.update(b":None)"),
                Some(v) => {
                    hasher.update(b":Some(");
                    hash_value(v, def_digests, reg, hasher);
                    hasher.update(b"))");
                }
            }
        }
        VclValue::List { elem_ty, items } => {
            hasher.update(b"L(");
            hash_type(elem_ty, def_digests, reg, hasher);
            hasher.update(b":[");
            for i in items {
                hash_value(i, def_digests, reg, hasher);
                hasher.update(b",");
            }
            hasher.update(b"])");
        }
        VclValue::Map {
            key_ty,
            val_ty,
            entries,
        } => {
            hasher.update(b"M(");
            hash_type(key_ty, def_digests, reg, hasher);
            hasher.update(b",");
            hash_type(val_ty, def_digests, reg, hasher);
            hasher.update(b":{");
            for (k, v) in entries {
                hash_value(k, def_digests, reg, hasher);
                hasher.update(b":");
                hash_value(v, def_digests, reg, hasher);
                hasher.update(b",");
            }
            hasher.update(b"})");
        }
        VclValue::Struct { id, fields } => {
            hasher.update(b"S(");
            hash_type(&VclType::Struct(*id), def_digests, reg, hasher);
            hasher.update(b":[");
            for f in fields {
                hash_value(f, def_digests, reg, hasher);
                hasher.update(b",");
            }
            hasher.update(b"])");
        }
        VclValue::Enum {
            id,
            variant_idx,
            payload,
        } => {
            hasher.update(b"E(");
            hash_type(&VclType::Enum(*id), def_digests, reg, hasher);
            hasher.update(b":");
            hasher.update((*variant_idx as u64).to_le_bytes());
            if let Some(p) = payload {
                hasher.update(b":");
                hash_value(p, def_digests, reg, hasher);
            }
            hasher.update(b")");
        }
        VclValue::Step {
            ret_ty,
            state_ty,
            is_return,
            payload,
        } => {
            hasher.update(b"St(");
            hash_type(ret_ty, def_digests, reg, hasher);
            hasher.update(b",");
            hash_type(state_ty, def_digests, reg, hasher);
            hasher.update([u8::from(*is_return)]);
            hash_value(payload, def_digests, reg, hasher);
            hasher.update(b")");
        }
        VclValue::Checked {
            inner_ty,
            pred,
            value,
        } => {
            hasher.update(b"Ch(");
            hash_type(inner_ty, def_digests, reg, hasher);
            hasher.update(b",");
            hash_callee_ref(*pred, def_digests, hasher);
            hasher.update(b",");
            hash_value(value, def_digests, reg, hasher);
            hasher.update(b")");
        }
    }
}

fn hash_pattern_tracked(
    pat: &VclPattern,
    var_indices: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
    hasher: &mut Sha256,
    saved: &mut Vec<(VarId, Option<u32>)>,
) {
    match pat {
        VclPattern::Wildcard => hasher.update(b"PW"),
        VclPattern::Bind(vid) => {
            let idx = *next_idx;
            *next_idx += 1;
            let prev = var_indices.insert(*vid, idx);
            saved.push((*vid, prev));
            hasher.update(b"PB(");
            hasher.update(idx.to_le_bytes());
            hasher.update(b")");
        }
        VclPattern::Lit(v) => {
            hasher.update(b"PL(");
            hash_value(v, def_digests, reg, hasher);
            hasher.update(b")");
        }
        VclPattern::Tuple(ps) => {
            hasher.update(b"PT(");
            for p in ps {
                hash_pattern_tracked(p, var_indices, next_idx, def_digests, reg, hasher, saved);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclPattern::OptionSome(p) => {
            hasher.update(b"PSome(");
            hash_pattern_tracked(p, var_indices, next_idx, def_digests, reg, hasher, saved);
            hasher.update(b")");
        }
        VclPattern::OptionNone => hasher.update(b"PNone"),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            hasher.update(b"PE(");
            hash_type(&VclType::Enum(*enum_id), def_digests, reg, hasher);
            hasher.update(b":");
            hasher.update((*variant_idx as u64).to_le_bytes());
            if let Some(p) = payload {
                hash_pattern_tracked(p, var_indices, next_idx, def_digests, reg, hasher, saved);
            }
            hasher.update(b")");
        }
        VclPattern::StepContinue(p) => {
            hasher.update(b"PCont(");
            hash_pattern_tracked(p, var_indices, next_idx, def_digests, reg, hasher, saved);
            hasher.update(b")");
        }
        VclPattern::StepReturn(p) => {
            hasher.update(b"PRet(");
            hash_pattern_tracked(p, var_indices, next_idx, def_digests, reg, hasher, saved);
            hasher.update(b")");
        }
    }
}

fn hash_callee_ref(callee: DefId, def_digests: &BTreeMap<DefId, String>, hasher: &mut Sha256) {
    if let Some(digest) = def_digests.get(&callee) {
        hasher.update(digest.as_bytes());
    } else {
        hasher.update(callee.0.to_le_bytes());
    }
}

pub(crate) fn hash_term(
    root: &VclTerm,
    initial_var_indices: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    def_digests: &BTreeMap<DefId, String>,
    reg: &TypeRegistry<'_>,
    hasher: &mut Sha256,
) {
    enum HashWork<'a> {
        Term(&'a VclTerm),
        Bytes(&'static [u8]),
        LetEnterBody { var: VarId, body: &'a VclTerm },
        EnterMatchArm(&'a VclMatchArm),
        RestoreVars(Vec<(VarId, Option<u32>)>),
    }

    let mut vars = initial_var_indices.clone();
    let mut work: Vec<HashWork<'_>> = vec![HashWork::Term(root)];

    while let Some(item) = work.pop() {
        match item {
            HashWork::Bytes(b) => hasher.update(b),
            HashWork::RestoreVars(saved) => {
                for (vid, prev) in saved.into_iter().rev() {
                    match prev {
                        Some(idx) => {
                            vars.insert(vid, idx);
                        }
                        None => {
                            vars.remove(&vid);
                        }
                    }
                }
            }
            HashWork::LetEnterBody { var, body } => {
                let idx = *next_idx;
                *next_idx += 1;
                let prev = vars.insert(var, idx);
                work.push(HashWork::RestoreVars(vec![(var, prev)]));
                work.push(HashWork::Term(body));
            }
            HashWork::EnterMatchArm(arm) => {
                hasher.update(b"|");
                let mut saved = Vec::new();
                hash_pattern_tracked(
                    &arm.pattern,
                    &mut vars,
                    next_idx,
                    def_digests,
                    reg,
                    hasher,
                    &mut saved,
                );
                work.push(HashWork::RestoreVars(saved));
                work.push(HashWork::Term(&arm.body));
                work.push(HashWork::Bytes(b"=>"));
                if let Some(g) = &arm.guard {
                    work.push(HashWork::Term(g));
                    work.push(HashWork::Bytes(b"?"));
                }
            }
            HashWork::Term(term) => match term {
                VclTerm::Lit { value, .. } => {
                    hasher.update(b"L(");
                    hash_value(value, def_digests, reg, hasher);
                    hasher.update(b")");
                }
                VclTerm::Var { id, .. } => {
                    hasher.update(b"V(");
                    let idx = vars.get(id).copied().unwrap_or(u32::MAX);
                    hasher.update(idx.to_le_bytes());
                    hasher.update(b")");
                }
                VclTerm::Let {
                    var, ty, val, body, ..
                } => {
                    hasher.update(b"Let(");
                    hash_type(ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::LetEnterBody { var: *var, body });
                    work.push(HashWork::Term(val));
                }
                VclTerm::Unary { op, expr, .. } => {
                    hasher.update(format!("U({op:?},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(expr));
                }
                VclTerm::Binary { op, lhs, rhs, .. } => {
                    hasher.update(format!("B({op:?},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(rhs));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(lhs));
                }
                VclTerm::If {
                    cond,
                    then_branch,
                    else_branch,
                    ..
                } => {
                    hasher.update(b"If(");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(else_branch));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(then_branch));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(cond));
                }
                VclTerm::Call { callee, args, .. } => {
                    hasher.update(b"Call(");
                    hash_callee_ref(*callee, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                }
                VclTerm::TupleLit { items, .. } => {
                    hasher.update(b"Tup(");
                    work.push(HashWork::Bytes(b")"));
                    for i in items.iter().rev() {
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(i));
                    }
                }
                VclTerm::TupleProj { tuple, index, .. } => {
                    hasher.update(format!("TProj({index},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(tuple));
                }
                VclTerm::SomeLit { elem_ty, value, .. } => {
                    hasher.update(b"Some(");
                    hash_type(elem_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(value));
                }
                VclTerm::NoneLit { elem_ty, .. } => {
                    hasher.update(b"None(");
                    hash_type(elem_ty, def_digests, reg, hasher);
                    hasher.update(b")");
                }
                VclTerm::ListLit { elem_ty, items, .. } => {
                    hasher.update(b"List(");
                    hash_type(elem_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    for i in items.iter().rev() {
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(i));
                    }
                }
                VclTerm::ListCons { head, tail, .. } => {
                    hasher.update(b"LCons(");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(tail));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(head));
                }
                VclTerm::MapLit {
                    key_ty,
                    val_ty,
                    entries,
                    ..
                } => {
                    hasher.update(b"Map(");
                    hash_type(key_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    hash_type(val_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    for (k, v) in entries.iter().rev() {
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(v));
                        work.push(HashWork::Bytes(b":"));
                        work.push(HashWork::Term(k));
                    }
                }
                VclTerm::StructLit { id, fields, .. } => {
                    hasher.update(b"SLit(");
                    hash_type(&VclType::Struct(*id), def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    for f in fields.iter().rev() {
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(f));
                    }
                }
                VclTerm::FieldProj {
                    base, field_idx, ..
                } => {
                    hasher.update(format!("FProj({field_idx},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(base));
                }
                VclTerm::EnumLit {
                    id,
                    variant_idx,
                    payload,
                    ..
                } => {
                    hasher.update(b"ELit(");
                    hash_type(&VclType::Enum(*id), def_digests, reg, hasher);
                    hasher.update(format!(":{variant_idx},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    if let Some(p) = payload {
                        work.push(HashWork::Term(p));
                    }
                }
                VclTerm::StepContinue {
                    ret_ty,
                    state_ty,
                    state,
                    ..
                } => {
                    hasher.update(b"SCont(");
                    hash_type(ret_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    hash_type(state_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(state));
                }
                VclTerm::StepReturn {
                    ret_ty,
                    state_ty,
                    value,
                    ..
                } => {
                    hasher.update(b"SRet(");
                    hash_type(ret_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    hash_type(state_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(value));
                }
                VclTerm::Match {
                    scrutinee, arms, ..
                } => {
                    hasher.update(b"Match(");
                    work.push(HashWork::Bytes(b")"));
                    for arm in arms.iter().rev() {
                        work.push(HashWork::EnterMatchArm(arm));
                    }
                    work.push(HashWork::Term(scrutinee));
                }
                VclTerm::Container { op, .. } => match op {
                    VclContainerOp::ListConcat { lhs, rhs } => {
                        hasher.update(b"LConcat(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(rhs));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(lhs));
                    }
                    VclContainerOp::ListLen { list } => {
                        hasher.update(b"LLen(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(list));
                    }
                    VclContainerOp::ListGet { list, index } => {
                        hasher.update(b"LGet(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(index));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(list));
                    }
                    VclContainerOp::ListContains { list, elem } => {
                        hasher.update(b"LHas(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(elem));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(list));
                    }
                    VclContainerOp::ListPush { list, elem } => {
                        hasher.update(b"LPush(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(elem));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(list));
                    }
                    VclContainerOp::ListSumInt { list } => {
                        hasher.update(b"LSum(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(list));
                    }
                    VclContainerOp::MapLen { map } => {
                        hasher.update(b"MLen(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapContains { map, key } => {
                        hasher.update(b"MHas(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(key));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapGet { map, key } => {
                        hasher.update(b"MGet(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(key));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapSet { map, key, val } => {
                        hasher.update(b"MSet(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(val));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(key));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapRemove { map, key } => {
                        hasher.update(b"MRem(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(key));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapKeys { map } => {
                        hasher.update(b"MKeys(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::MapValues { map } => {
                        hasher.update(b"MVals(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(map));
                    }
                    VclContainerOp::BytesLen { bytes } => {
                        hasher.update(b"BLen(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(bytes));
                    }
                    VclContainerOp::BytesIsEmpty { bytes } => {
                        hasher.update(b"BEmpty(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(bytes));
                    }
                    VclContainerOp::BytesGet { bytes, index } => {
                        hasher.update(b"BGet(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(index));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(bytes));
                    }
                    VclContainerOp::BytesSlice { bytes, start, end } => {
                        hasher.update(b"BSlice(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(end));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(start));
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(bytes));
                    }
                    VclContainerOp::BytesToList { bytes } => {
                        hasher.update(b"BToList(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(bytes));
                    }
                    VclContainerOp::BytesFromList { list } => {
                        hasher.update(b"BFromList(");
                        work.push(HashWork::Bytes(b")"));
                        work.push(HashWork::Term(list));
                    }
                },
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"FoldUntil(");
                    hash_callee_ref(*step_def, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(init));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(coll));
                    work.push(HashWork::Bytes(b","));
                }
                VclTerm::ListFold {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"ListFold(");
                    hash_callee_ref(*step_def, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(init));
                    work.push(HashWork::Bytes(b","));
                    work.push(HashWork::Term(coll));
                    work.push(HashWork::Bytes(b","));
                }
                VclTerm::ListMap {
                    list,
                    map_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"ListMap(");
                    hash_callee_ref(*map_def, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(list));
                    work.push(HashWork::Bytes(b","));
                }
                VclTerm::ListFilter {
                    list,
                    pred_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"ListFilter(");
                    hash_callee_ref(*pred_def, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(list));
                    work.push(HashWork::Bytes(b","));
                }
                VclTerm::MapMapValues {
                    map,
                    map_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"MapValues(");
                    hash_callee_ref(*map_def, def_digests, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(map));
                    work.push(HashWork::Bytes(b","));
                }
                VclTerm::CheckedCheck {
                    inner_ty,
                    pred,
                    expr,
                    ..
                } => {
                    hasher.update(b"CCheck(");
                    hash_type(inner_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    hash_callee_ref(*pred, def_digests, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(expr));
                }
                VclTerm::CheckedFromProved {
                    site_id,
                    inner_ty,
                    pred,
                    expr,
                    ..
                } => {
                    hasher.update(b"CFromProved(");
                    hasher.update(site_id.to_le_bytes());
                    hasher.update(b",");
                    hash_type(inner_ty, def_digests, reg, hasher);
                    hasher.update(b",");
                    hash_callee_ref(*pred, def_digests, hasher);
                    hasher.update(b",");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(expr));
                }
                VclTerm::CheckedValue { expr, .. } => {
                    hasher.update(b"CVal(");
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(expr));
                }
                VclTerm::IntCast {
                    expr,
                    from_ty,
                    to_ty,
                    checked,
                    ..
                } => {
                    hasher.update(b"ICast(");
                    hash_type(from_ty, def_digests, reg, hasher);
                    hasher.update(b"->");
                    hash_type(to_ty, def_digests, reg, hasher);
                    hasher.update([u8::from(*checked), b',']);
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(expr));
                }
            },
        }
    }
}

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

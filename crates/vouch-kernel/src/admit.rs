use std::collections::{BTreeMap, BTreeSet};

use num_traits::Zero;
use sha2::{Digest, Sha256};

use crate::types::*;

pub(crate) struct TypeRegistry<'a> {
    pub structs: BTreeMap<StructId, &'a VclStructDecl>,
    pub enums: BTreeMap<EnumId, &'a VclEnumDecl>,
    pub defs: BTreeMap<DefId, &'a VclDef>,
}

impl<'a> TypeRegistry<'a> {
    pub(crate) fn from_admitted(env: &'a AdmittedEnv) -> Self {
        Self {
            structs: env.structs.iter().map(|(&k, v)| (k, v)).collect(),
            enums: env.enums.iter().map(|(&k, v)| (k, v)).collect(),
            defs: env.defs.iter().map(|(&k, v)| (k, &v.def)).collect(),
        }
    }

    pub(crate) fn validate_type(&self, ty: &VclType) -> Result<(), KernelError> {
        match ty {
            VclType::Unit | VclType::Bool | VclType::Int | VclType::U64 => Ok(()),
            VclType::Tuple(ts) => {
                for t in ts {
                    self.validate_type(t)?;
                }
                Ok(())
            }
            VclType::Option(t) | VclType::List(t) => self.validate_type(t),
            VclType::Map(k, v) => {
                self.validate_type(k)?;
                if !k.is_valid_map_key() {
                    return Err(KernelError::InvalidMapKeyType { ty: k.to_string() });
                }
                self.validate_type(v)
            }
            VclType::Struct(id) => {
                if !self.structs.contains_key(id) {
                    return Err(KernelError::UnknownTypeDecl {
                        kind: "struct",
                        id: id.0,
                    });
                }
                Ok(())
            }
            VclType::Enum(id) => {
                if !self.enums.contains_key(id) {
                    return Err(KernelError::UnknownTypeDecl {
                        kind: "enum",
                        id: id.0,
                    });
                }
                Ok(())
            }
            VclType::Step { ret_ty, state_ty } => {
                self.validate_type(ret_ty)?;
                self.validate_type(state_ty)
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
            VclValue::U64(_) => VclType::U64,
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
                    (
                        VclBinOp::Add,
                        CanonTerm::Lit(VclValue::U64(a)),
                        CanonTerm::Lit(VclValue::U64(b)),
                    ) if a.checked_add(*b).is_some() => Some(CanonTerm::Lit(VclValue::U64(a + b))),
                    (
                        VclBinOp::Sub,
                        CanonTerm::Lit(VclValue::U64(a)),
                        CanonTerm::Lit(VclValue::U64(b)),
                    ) if a.checked_sub(*b).is_some() => Some(CanonTerm::Lit(VclValue::U64(a - b))),
                    (
                        VclBinOp::Mul,
                        CanonTerm::Lit(VclValue::U64(a)),
                        CanonTerm::Lit(VclValue::U64(b)),
                    ) if a.checked_mul(*b).is_some() => Some(CanonTerm::Lit(VclValue::U64(a * b))),
                    (_, CanonTerm::Lit(lv), CanonTerm::Lit(rv)) => {
                        if let Some(res) = eval_lit_binop(*op, lv, rv) {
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
                };
                Some(CanonTerm::Container(tag, args))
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
            | CanonTerm::StepReturn(_, _, e) => e.mentions_any(vars),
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

#[derive(Debug, Clone, Default)]
pub(crate) struct PathFacts {
    pub(crate) nonzero: BTreeSet<CanonTerm>,
    pub(crate) known_true: BTreeSet<CanonTerm>,
    pub(crate) known_false: BTreeSet<CanonTerm>,
    pub(crate) alias_env: BTreeMap<VarId, CanonTerm>,
    /// Sound mathematical lower bounds `t >= lo` for `u64`-typed canonical terms `t`.
    pub(crate) u64_lower: BTreeMap<CanonTerm, u64>,
    /// Sound mathematical upper bounds `t <= hi` for `u64`-typed canonical terms `t`.
    pub(crate) u64_upper: BTreeMap<CanonTerm, u64>,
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
            u64_lower: self
                .u64_lower
                .iter()
                .filter(|(k, _)| !k.mentions_any(shadowed))
                .map(|(k, v)| (k.clone(), *v))
                .collect(),
            u64_upper: self
                .u64_upper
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

    fn tighten_u64_lower(&mut self, term: CanonTerm, lo: u64) {
        if !matches!(term, CanonTerm::Lit(_)) {
            self.u64_lower
                .entry(term)
                .and_modify(|cur| *cur = (*cur).max(lo))
                .or_insert(lo);
        }
    }

    fn tighten_u64_upper(&mut self, term: CanonTerm, hi: u64) {
        if !matches!(term, CanonTerm::Lit(_)) {
            self.u64_upper
                .entry(term)
                .and_modify(|cur| *cur = (*cur).min(hi))
                .or_insert(hi);
        }
    }

    fn has_u64_bound(&self, term: &CanonTerm) -> bool {
        matches!(term, CanonTerm::Lit(VclValue::U64(_)))
            || self.u64_lower.contains_key(term)
            || self.u64_upper.contains_key(term)
    }

    /// Derive a sound mathematical `[lo, hi]` interval for a `u64`-typed canonical term.
    pub(crate) fn u64_bounds(&self, canon: &CanonTerm) -> (u64, u64) {
        let (mut lo, mut hi) = match canon {
            CanonTerm::Lit(VclValue::U64(k)) => (*k, *k),
            CanonTerm::Binary(op, a, b) => {
                let (a_lo, a_hi) = self.u64_bounds(a);
                let (b_lo, b_hi) = self.u64_bounds(b);
                match op {
                    VclBinOp::Add => (
                        a_lo.saturating_add(b_lo),
                        (u128::from(a_hi) + u128::from(b_hi)).min(u128::from(u64::MAX)) as u64,
                    ),
                    VclBinOp::Sub => (a_lo.saturating_sub(b_hi), a_hi.saturating_sub(b_lo)),
                    VclBinOp::Mul => (
                        a_lo.saturating_mul(b_lo),
                        (u128::from(a_hi) * u128::from(b_hi)).min(u128::from(u64::MAX)) as u64,
                    ),
                    VclBinOp::Div => {
                        let d_lo = a_lo.checked_div(b_hi).unwrap_or(0);
                        let d_hi = a_hi.checked_div(b_lo).unwrap_or(a_hi);
                        (d_lo, d_hi)
                    }
                    VclBinOp::Mod => {
                        let m_hi = b_hi.checked_sub(1).map_or(0, |b1| a_hi.min(b1));
                        (0, m_hi)
                    }
                    _ => (0, u64::MAX),
                }
            }
            _ => (0, u64::MAX),
        };
        if let Some(&fact_lo) = self.u64_lower.get(canon) {
            lo = lo.max(fact_lo);
        }
        if let Some(&fact_hi) = self.u64_upper.get(canon) {
            hi = hi.min(fact_hi);
        }
        (lo, hi)
    }

    /// Fail-closed domain obligation for `u64` addition: must prove `lhs + rhs <= u64::MAX`.
    pub(crate) fn is_u64_add_safe(&self, lhs: &VclTerm, rhs: &VclTerm) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (_, lhs_hi) = l_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        let (_, rhs_hi) = r_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        if u128::from(lhs_hi) + u128::from(rhs_hi) <= u128::from(u64::MAX) {
            return true;
        }
        if let (Some(cl), Some(cr)) = (&l_canon, &r_canon) {
            let max_minus_r = CanonTerm::Binary(
                VclBinOp::Sub,
                Box::new(CanonTerm::Lit(VclValue::U64(u64::MAX))),
                Box::new(cr.clone()),
            );
            let max_minus_l = CanonTerm::Binary(
                VclBinOp::Sub,
                Box::new(CanonTerm::Lit(VclValue::U64(u64::MAX))),
                Box::new(cl.clone()),
            );
            if self.ge_pairs.contains(&(max_minus_r, cl.clone()))
                || self.ge_pairs.contains(&(max_minus_l, cr.clone()))
            {
                return true;
            }
        }
        false
    }

    /// Fail-closed domain obligation for `u64` subtraction: must prove `lhs >= rhs`.
    pub(crate) fn is_u64_sub_safe(&self, lhs: &VclTerm, rhs: &VclTerm) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (lhs_lo, _) = l_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        let (_, rhs_hi) = r_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        if lhs_lo >= rhs_hi {
            return true;
        }
        if let (Some(cl), Some(cr)) = (&l_canon, &r_canon)
            && (cl == cr || self.ge_pairs.contains(&(cl.clone(), cr.clone())))
        {
            return true;
        }
        false
    }

    /// Fail-closed domain obligation for `u64` multiplication: must prove `lhs * rhs <= u64::MAX`.
    pub(crate) fn is_u64_mul_safe(&self, lhs: &VclTerm, rhs: &VclTerm) -> bool {
        let l_canon = CanonTerm::from_term(lhs, &self.alias_env);
        let r_canon = CanonTerm::from_term(rhs, &self.alias_env);
        let (_, lhs_hi) = l_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        let (_, rhs_hi) = r_canon
            .as_ref()
            .map_or((0, u64::MAX), |c| self.u64_bounds(c));
        u128::from(lhs_hi) * u128::from(rhs_hi) <= u128::from(u64::MAX)
    }

    pub(crate) fn is_nonzero_canon(&self, canon: &CanonTerm) -> bool {
        match canon {
            CanonTerm::Lit(VclValue::Int(n)) => !n.is_zero(),
            CanonTerm::Lit(VclValue::U64(u)) => *u != 0,
            CanonTerm::Lit(_) => false,
            other => {
                self.nonzero.contains(other) || self.u64_lower.get(other).is_some_and(|&lo| lo >= 1)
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
        || matches!(term, CanonTerm::Lit(VclValue::U64(0)))
}

fn eval_lit_binop(op: VclBinOp, lv: &VclValue, rv: &VclValue) -> Option<bool> {
    match (op, lv, rv) {
        (VclBinOp::Eq, a, b) if a.ty() == b.ty() => Some(a == b),
        (VclBinOp::Ne, a, b) if a.ty() == b.ty() => Some(a != b),
        (VclBinOp::Lt, VclValue::Int(a), VclValue::Int(b)) => Some(a < b),
        (VclBinOp::Le, VclValue::Int(a), VclValue::Int(b)) => Some(a <= b),
        (VclBinOp::Gt, VclValue::Int(a), VclValue::Int(b)) => Some(a > b),
        (VclBinOp::Ge, VclValue::Int(a), VclValue::Int(b)) => Some(a >= b),
        (VclBinOp::Lt, VclValue::U64(a), VclValue::U64(b)) => Some(a < b),
        (VclBinOp::Le, VclValue::U64(a), VclValue::U64(b)) => Some(a <= b),
        (VclBinOp::Gt, VclValue::U64(a), VclValue::U64(b)) => Some(a > b),
        (VclBinOp::Ge, VclValue::U64(a), VclValue::U64(b)) => Some(a >= b),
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
                    if let CanonTerm::Lit(VclValue::U64(0)) = cr.as_ref() {
                        facts.tighten_u64_lower((**cl).clone(), 1);
                    }
                    if let CanonTerm::Lit(VclValue::U64(0)) = cl.as_ref() {
                        facts.tighten_u64_lower((**cr).clone(), 1);
                    }
                    if let CanonTerm::Lit(VclValue::U64(u64::MAX)) = cr.as_ref() {
                        facts.tighten_u64_upper((**cl).clone(), u64::MAX - 1);
                    }
                    if let CanonTerm::Lit(VclValue::U64(u64::MAX)) = cl.as_ref() {
                        facts.tighten_u64_upper((**cr).clone(), u64::MAX - 1);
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
                    if let CanonTerm::Lit(VclValue::U64(k)) = cr.as_ref() {
                        facts.tighten_u64_lower((**cl).clone(), *k);
                        facts.tighten_u64_upper((**cl).clone(), *k);
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cl.as_ref() {
                        facts.tighten_u64_lower((**cr).clone(), *k);
                        facts.tighten_u64_upper((**cr).clone(), *k);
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
                    if let CanonTerm::Lit(VclValue::U64(k)) = cr.as_ref() {
                        facts.tighten_u64_lower((**cl).clone(), *k);
                        if *k >= 1 {
                            insert_nonzero(facts, (**cl).clone());
                        }
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cl.as_ref() {
                        facts.tighten_u64_upper((**cr).clone(), *k);
                    }
                }
                Some(VclBinOp::Gt) => {
                    facts.ge_pairs.insert(((**cl).clone(), (**cr).clone()));
                    if is_zero_num_term(cr) {
                        insert_nonzero(facts, (**cl).clone());
                    } else if is_zero_num_term(cl) {
                        insert_nonzero(facts, (**cr).clone());
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cr.as_ref()
                        && let Some(lo) = k.checked_add(1)
                    {
                        facts.tighten_u64_lower((**cl).clone(), lo);
                        insert_nonzero(facts, (**cl).clone());
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cl.as_ref()
                        && let Some(hi) = k.checked_sub(1)
                    {
                        facts.tighten_u64_upper((**cr).clone(), hi);
                    }
                }
                Some(VclBinOp::Le) => {
                    facts.ge_pairs.insert(((**cr).clone(), (**cl).clone()));
                    if let CanonTerm::Lit(VclValue::U64(k)) = cr.as_ref() {
                        facts.tighten_u64_upper((**cl).clone(), *k);
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cl.as_ref() {
                        facts.tighten_u64_lower((**cr).clone(), *k);
                        if *k >= 1 {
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
                    if let CanonTerm::Lit(VclValue::U64(k)) = cr.as_ref()
                        && let Some(hi) = k.checked_sub(1)
                    {
                        facts.tighten_u64_upper((**cl).clone(), hi);
                    }
                    if let CanonTerm::Lit(VclValue::U64(k)) = cl.as_ref()
                        && let Some(lo) = k.checked_add(1)
                    {
                        facts.tighten_u64_lower((**cr).clone(), lo);
                        insert_nonzero(facts, (**cr).clone());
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

/// Independently validate types, call-graph acyclicity, pattern exhaustiveness, domain obligations, and digests.
pub fn admit_env(env: &VclEnv) -> Result<AdmittedEnv, KernelError> {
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

    // 1. Check call-graph acyclicity (including combinator `DefId` targets!) via 3-color DFS.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        White,
        Gray,
        Black,
    }
    let mut colors: BTreeMap<DefId, Color> = reg.defs.keys().map(|&k| (k, Color::White)).collect();
    let mut stack: Vec<DefId> = Vec::new();
    let mut topo_order: Vec<DefId> = Vec::with_capacity(reg.defs.len());

    fn dfs(
        u: DefId,
        defs: &BTreeMap<DefId, &VclDef>,
        colors: &mut BTreeMap<DefId, Color>,
        stack: &mut Vec<DefId>,
        topo_order: &mut Vec<DefId>,
    ) -> Result<(), KernelError> {
        colors.insert(u, Color::Gray);
        stack.push(u);
        let def = defs
            .get(&u)
            .ok_or(KernelError::UnknownDefinition { id: u })?;
        let mut callees = Vec::new();
        if let Some(req) = &def.requires {
            collect_callees(req, &mut callees);
        }
        collect_callees(&def.body, &mut callees);
        for v in callees {
            if !defs.contains_key(&v) {
                return Err(KernelError::UnknownDefinition { id: v });
            }
            match colors[&v] {
                Color::White => dfs(v, defs, colors, stack, topo_order)?,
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
            dfs(id, &reg.defs, &mut colors, &mut stack, &mut topo_order)?;
        }
    }

    // 2. Typecheck, check exhaustiveness & domain obligations, and compute transitive digests.
    let mut admitted = BTreeMap::new();
    for id in topo_order {
        let def = reg.defs[&id];
        reg.validate_type(&def.ret_ty)?;
        let mut scope = BTreeMap::new();
        for (var_id, _, ty) in &def.params {
            reg.validate_type(ty)?;
            if scope.insert(*var_id, ty.clone()).is_some() {
                return Err(KernelError::DuplicateParamVar {
                    def: def.name.clone(),
                    var: *var_id,
                });
            }
        }

        let mut base_facts = PathFacts::default();
        if let Some(req) = &def.requires {
            let req_ty = typecheck_term(req, &scope, &reg, &def.name)?;
            if req_ty != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("requires of '{}'", def.name),
                    expected: "Bool".to_string(),
                    actual: req_ty.to_string(),
                    origin: req.origin().cloned(),
                });
            }
            check_domain(&def.name, req, &scope, &base_facts, &reg)?;
            base_facts = base_facts.with_true_cond(req);
        }

        let body_ty = typecheck_term(&def.body, &scope, &reg, &def.name)?;
        if body_ty != def.ret_ty {
            return Err(KernelError::TypeMismatch {
                context: format!("body of '{}'", def.name),
                expected: def.ret_ty.to_string(),
                actual: body_ty.to_string(),
                origin: def.body.origin().cloned(),
            });
        }
        check_domain(&def.name, &def.body, &scope, &base_facts, &reg)?;

        let digest = compute_def_digest(def, &admitted, &reg);
        admitted.insert(
            id,
            AdmittedDef {
                def: (*def).clone(),
                digest,
            },
        );
    }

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
        for (_, fty) in &s.fields {
            env_hasher.update(fty.to_string().as_bytes());
            env_hasher.update(b",");
        }
    }
    for (eid, e) in &reg.enums {
        env_hasher.update(b":E:");
        env_hasher.update(eid.0.to_le_bytes());
        for (_, pty) in &e.variants {
            env_hasher.update(format!("{pty:?},").as_bytes());
        }
    }
    for (id, adef) in &admitted {
        env_hasher.update(b":D:");
        env_hasher.update(id.0.to_le_bytes());
        env_hasher.update(adef.digest.as_bytes());
    }
    let env_digest = hex_encode(&env_hasher.finalize());

    Ok(AdmittedEnv {
        source_policy_digest: env.source_policy_digest.clone(),
        structs: reg
            .structs
            .into_iter()
            .map(|(k, v)| (k, v.clone()))
            .collect(),
        enums: reg.enums.into_iter().map(|(k, v)| (k, v.clone())).collect(),
        defs: admitted,
        env_digest,
    })
}

pub(crate) fn collect_callees(root: &VclTerm, out: &mut Vec<DefId>) {
    let mut stack = vec![root];
    while let Some(term) = stack.pop() {
        match term {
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
            | VclTerm::StepReturn { value: expr, .. } => stack.push(expr),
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
            VclTerm::TupleLit { items, .. }
            | VclTerm::ListLit { items, .. }
            | VclTerm::StructLit { fields: items, .. } => {
                for i in items.iter().rev() {
                    stack.push(i);
                }
            }
            VclTerm::MapLit { entries, .. } => {
                for (k, v) in entries.iter().rev() {
                    stack.push(v);
                    stack.push(k);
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
                for arm in arms.iter().rev() {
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
                | VclContainerOp::MapValues { map } => stack.push(map),
                VclContainerOp::MapContains { map, key }
                | VclContainerOp::MapGet { map, key }
                | VclContainerOp::MapRemove { map, key } => {
                    stack.push(key);
                    stack.push(map);
                }
                VclContainerOp::MapSet { map, key, val } => {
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
                        | VclContainerOp::MapValues { map } => {
                            work.push(TcWork::Eval(map));
                        }
                        VclContainerOp::MapContains { map, key }
                        | VclContainerOp::MapGet { map, key }
                        | VclContainerOp::MapRemove { map, key } => {
                            work.push(TcWork::Eval(key));
                            work.push(TcWork::Eval(map));
                        }
                        VclContainerOp::MapSet { map, key, val } => {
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
                        if inner != VclType::Int {
                            return Err(KernelError::TypeMismatch {
                                context: format!("unary '-' in {context}"),
                                expected: "Int".to_string(),
                                actual: inner.to_string(),
                                origin: origin.clone(),
                            });
                        }
                        vals.push(VclType::Int);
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
                        if (lt == VclType::Int && rt == VclType::Int)
                            || (lt == VclType::U64 && rt == VclType::U64)
                        {
                            lt
                        } else {
                            return Err(KernelError::TypeMismatch {
                                context: format!("arithmetic op in {context}"),
                                expected: "(Int, Int) or (u64, u64)".to_string(),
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
                        let valid = (lt == VclType::Int && rt == VclType::Int)
                            || (lt == VclType::U64 && rt == VclType::U64);
                        if !valid {
                            return Err(KernelError::TypeMismatch {
                                context: format!("ordering comparison in {context}"),
                                expected: "(Int, Int) or (u64, u64)".to_string(),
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
        other => Err(KernelError::TypeMismatch {
            context: format!("foldable collection in {context}"),
            expected: "List<E> or Map<K, V>".to_string(),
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
                    | VclContainerOp::MapValues { map } => {
                        work.push(DomainWork::Check(map));
                    }
                    VclContainerOp::MapContains { map, key }
                    | VclContainerOp::MapGet { map, key }
                    | VclContainerOp::MapRemove { map, key } => {
                        work.push(DomainWork::Check(key));
                        work.push(DomainWork::Check(map));
                    }
                    VclContainerOp::MapSet { map, key, val } => {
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
                    (VclBinOp::Add, VclType::U64, VclType::U64) => {
                        if !facts.is_u64_add_safe(lhs, rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "u64_add",
                                origin: origin.clone(),
                            });
                        }
                    }
                    (VclBinOp::Sub, VclType::U64, VclType::U64) => {
                        if !facts.is_u64_sub_safe(lhs, rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "u64_sub",
                                origin: origin.clone(),
                            });
                        }
                    }
                    (VclBinOp::Mul, VclType::U64, VclType::U64) => {
                        if !facts.is_u64_mul_safe(lhs, rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "u64_mul",
                                origin: origin.clone(),
                            });
                        }
                    }
                    (VclBinOp::Div, VclType::U64, VclType::U64) => {
                        if !facts.is_nonzero(rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "u64_div",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            });
                        }
                    }
                    (VclBinOp::Mod, VclType::U64, VclType::U64) => {
                        if !facts.is_nonzero(rhs) {
                            return Err(KernelError::UnresolvedDomainCheck {
                                def: def_name.to_string(),
                                op: "u64_rem",
                                origin: rhs.origin().cloned().or_else(|| origin.clone()),
                            });
                        }
                    }
                    (VclBinOp::Eq | VclBinOp::Ne, a, b) if a == b => {}
                    (
                        VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                        VclType::Int,
                        VclType::Int,
                    )
                    | (
                        VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                        VclType::U64,
                        VclType::U64,
                    ) => {}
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
        }
    }
    Ok(())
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
                    if facts.has_u64_bound(cl) || facts.has_u64_bound(cr) {
                        let (l_lo, _) = facts.u64_bounds(cl);
                        let (_, r_hi) = facts.u64_bounds(cr);
                        return l_lo >= r_hi;
                    }
                    false
                }
                (VclBinOp::Gt, true) | (VclBinOp::Le, false) => {
                    if facts.has_u64_bound(cl) || facts.has_u64_bound(cr) {
                        let (l_lo, _) = facts.u64_bounds(cl);
                        let (_, r_hi) = facts.u64_bounds(cr);
                        return l_lo > r_hi;
                    }
                    false
                }
                (VclBinOp::Le, true) | (VclBinOp::Gt, false) => {
                    if cl == cr || facts.ge_pairs.contains(&((**cr).clone(), (**cl).clone())) {
                        return true;
                    }
                    if facts.has_u64_bound(cl) || facts.has_u64_bound(cr) {
                        let (_, l_hi) = facts.u64_bounds(cl);
                        let (r_lo, _) = facts.u64_bounds(cr);
                        return l_hi <= r_lo;
                    }
                    false
                }
                (VclBinOp::Lt, true) | (VclBinOp::Ge, false) => {
                    if facts.has_u64_bound(cl) || facts.has_u64_bound(cr) {
                        let (_, l_hi) = facts.u64_bounds(cl);
                        let (r_lo, _) = facts.u64_bounds(cr);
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

fn compute_def_digest(
    def: &VclDef,
    admitted: &BTreeMap<DefId, AdmittedDef>,
    _reg: &TypeRegistry<'_>,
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
        hasher.update(ty.to_string().as_bytes());
        hasher.update(b",");
    }
    hasher.update(b"->");
    hasher.update(def.ret_ty.to_string().as_bytes());
    let mut next_idx = def.params.len() as u32;
    if let Some(req) = &def.requires {
        hasher.update(b":req:");
        hash_term(req, &var_indices, &mut next_idx, admitted, &mut hasher);
    }
    hasher.update(b":body:");
    hash_term(
        &def.body,
        &var_indices,
        &mut next_idx,
        admitted,
        &mut hasher,
    );
    hex_encode(&hasher.finalize())
}

fn hash_pattern_tracked(
    pat: &VclPattern,
    var_indices: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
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
            hasher.update(v.to_string().as_bytes());
            hasher.update(b")");
        }
        VclPattern::Tuple(ps) => {
            hasher.update(b"PT(");
            for p in ps {
                hash_pattern_tracked(p, var_indices, next_idx, hasher, saved);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclPattern::OptionSome(p) => {
            hasher.update(b"PSome(");
            hash_pattern_tracked(p, var_indices, next_idx, hasher, saved);
            hasher.update(b")");
        }
        VclPattern::OptionNone => hasher.update(b"PNone"),
        VclPattern::EnumVariant {
            enum_id,
            variant_idx,
            payload,
        } => {
            hasher.update(format!("PE({}:{},", enum_id.0, variant_idx).as_bytes());
            if let Some(p) = payload {
                hash_pattern_tracked(p, var_indices, next_idx, hasher, saved);
            }
            hasher.update(b")");
        }
        VclPattern::StepContinue(p) => {
            hasher.update(b"PCont(");
            hash_pattern_tracked(p, var_indices, next_idx, hasher, saved);
            hasher.update(b")");
        }
        VclPattern::StepReturn(p) => {
            hasher.update(b"PRet(");
            hash_pattern_tracked(p, var_indices, next_idx, hasher, saved);
            hasher.update(b")");
        }
    }
}

fn hash_callee_ref(callee: DefId, admitted: &BTreeMap<DefId, AdmittedDef>, hasher: &mut Sha256) {
    if let Some(adef) = admitted.get(&callee) {
        hasher.update(adef.digest.as_bytes());
    } else {
        hasher.update(callee.0.to_le_bytes());
    }
}

pub(crate) fn hash_term(
    root: &VclTerm,
    initial_var_indices: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    admitted: &BTreeMap<DefId, AdmittedDef>,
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
                hash_pattern_tracked(&arm.pattern, &mut vars, next_idx, hasher, &mut saved);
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
                    hasher.update(value.to_string().as_bytes());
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
                    hasher.update(ty.to_string().as_bytes());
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
                    hash_callee_ref(*callee, admitted, hasher);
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
                    hasher.update(format!("Some({elem_ty},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(value));
                }
                VclTerm::NoneLit { elem_ty, .. } => {
                    hasher.update(format!("None({elem_ty})").as_bytes());
                }
                VclTerm::ListLit { elem_ty, items, .. } => {
                    hasher.update(format!("List({elem_ty},").as_bytes());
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
                    hasher.update(format!("Map({key_ty},{val_ty},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    for (k, v) in entries.iter().rev() {
                        work.push(HashWork::Bytes(b","));
                        work.push(HashWork::Term(v));
                        work.push(HashWork::Bytes(b":"));
                        work.push(HashWork::Term(k));
                    }
                }
                VclTerm::StructLit { id, fields, .. } => {
                    hasher.update(format!("SLit({},", id.0).as_bytes());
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
                    hasher.update(format!("ELit({}:{variant_idx},", id.0).as_bytes());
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
                    hasher.update(format!("SCont({ret_ty},{state_ty},").as_bytes());
                    work.push(HashWork::Bytes(b")"));
                    work.push(HashWork::Term(state));
                }
                VclTerm::StepReturn {
                    ret_ty,
                    state_ty,
                    value,
                    ..
                } => {
                    hasher.update(format!("SRet({ret_ty},{state_ty},").as_bytes());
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
                },
                VclTerm::FoldUntil {
                    coll,
                    init,
                    step_def,
                    env_args,
                    ..
                } => {
                    hasher.update(b"FoldUntil(");
                    hash_callee_ref(*step_def, admitted, hasher);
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
                    hash_callee_ref(*step_def, admitted, hasher);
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
                    hash_callee_ref(*map_def, admitted, hasher);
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
                    hash_callee_ref(*pred_def, admitted, hasher);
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
                    hash_callee_ref(*map_def, admitted, hasher);
                    work.push(HashWork::Bytes(b")"));
                    for a in env_args.iter().rev() {
                        work.push(HashWork::Term(a));
                        work.push(HashWork::Bytes(b","));
                    }
                    work.push(HashWork::Term(map));
                    work.push(HashWork::Bytes(b","));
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

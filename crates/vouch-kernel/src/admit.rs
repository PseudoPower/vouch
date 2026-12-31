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
            if when_true && **else_b == CanonTerm::Lit(VclValue::Bool(false)) {
                extract_canon_facts(inner_c, true, facts);
                extract_canon_facts(then_b, true, facts);
            } else if !when_true && **then_b == CanonTerm::Lit(VclValue::Bool(true)) {
                extract_canon_facts(inner_c, false, facts);
                extract_canon_facts(else_b, false, facts);
            } else if **then_b == CanonTerm::Lit(VclValue::Bool(false))
                && **else_b == CanonTerm::Lit(VclValue::Bool(true))
            {
                extract_canon_facts(inner_c, !when_true, facts);
            }
        }
        _ => {}
    }
}

fn extract_facts(cond: &VclTerm, when_true: bool, facts: &mut PathFacts) {
    if let Some(canon) = CanonTerm::from_term(cond, &facts.alias_env) {
        extract_canon_facts(&canon, when_true, facts);
        return;
    }
    match cond {
        VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr,
            ..
        } => extract_facts(expr, !when_true, facts),
        VclTerm::If {
            cond: inner_c,
            then_branch,
            else_branch,
            ..
        } => {
            let t_canon = CanonTerm::from_term(then_branch, &facts.alias_env);
            let e_canon = CanonTerm::from_term(else_branch, &facts.alias_env);
            if when_true && e_canon == Some(CanonTerm::Lit(VclValue::Bool(false))) {
                extract_facts(inner_c, true, facts);
                extract_facts(then_branch, true, facts);
            } else if !when_true && t_canon == Some(CanonTerm::Lit(VclValue::Bool(true))) {
                extract_facts(inner_c, false, facts);
                extract_facts(else_branch, false, facts);
            } else if t_canon == Some(CanonTerm::Lit(VclValue::Bool(false)))
                && e_canon == Some(CanonTerm::Lit(VclValue::Bool(true)))
            {
                extract_facts(inner_c, !when_true, facts);
            }
        }
        _ => {}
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

pub(crate) fn collect_callees(term: &VclTerm, out: &mut Vec<DefId>) {
    match term {
        VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => {}
        VclTerm::Let { val, body, .. } => {
            collect_callees(val, out);
            collect_callees(body, out);
        }
        VclTerm::Unary { expr, .. }
        | VclTerm::TupleProj { tuple: expr, .. }
        | VclTerm::SomeLit { value: expr, .. }
        | VclTerm::FieldProj { base: expr, .. }
        | VclTerm::StepContinue { state: expr, .. }
        | VclTerm::StepReturn { value: expr, .. } => collect_callees(expr, out),
        VclTerm::Binary { lhs, rhs, .. }
        | VclTerm::ListCons {
            head: lhs,
            tail: rhs,
            ..
        } => {
            collect_callees(lhs, out);
            collect_callees(rhs, out);
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_callees(cond, out);
            collect_callees(then_branch, out);
            collect_callees(else_branch, out);
        }
        VclTerm::Call { callee, args, .. } => {
            out.push(*callee);
            for a in args {
                collect_callees(a, out);
            }
        }
        VclTerm::TupleLit { items, .. }
        | VclTerm::ListLit { items, .. }
        | VclTerm::StructLit { fields: items, .. } => {
            for i in items {
                collect_callees(i, out);
            }
        }
        VclTerm::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_callees(k, out);
                collect_callees(v, out);
            }
        }
        VclTerm::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                collect_callees(p, out);
            }
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            collect_callees(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_callees(g, out);
                }
                collect_callees(&arm.body, out);
            }
        }
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, rhs } => {
                collect_callees(lhs, out);
                collect_callees(rhs, out);
            }
            VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                collect_callees(list, out)
            }
            VclContainerOp::ListGet { list, index } => {
                collect_callees(list, out);
                collect_callees(index, out);
            }
            VclContainerOp::ListContains { list, elem }
            | VclContainerOp::ListPush { list, elem } => {
                collect_callees(list, out);
                collect_callees(elem, out);
            }
            VclContainerOp::MapLen { map }
            | VclContainerOp::MapKeys { map }
            | VclContainerOp::MapValues { map } => collect_callees(map, out),
            VclContainerOp::MapContains { map, key }
            | VclContainerOp::MapGet { map, key }
            | VclContainerOp::MapRemove { map, key } => {
                collect_callees(map, out);
                collect_callees(key, out);
            }
            VclContainerOp::MapSet { map, key, val } => {
                collect_callees(map, out);
                collect_callees(key, out);
                collect_callees(val, out);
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
            collect_callees(coll, out);
            collect_callees(init, out);
            for a in env_args {
                collect_callees(a, out);
            }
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
            collect_callees(list, out);
            for a in env_args {
                collect_callees(a, out);
            }
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            out.push(*map_def);
            collect_callees(map, out);
            for a in env_args {
                collect_callees(a, out);
            }
        }
    }
}

pub(crate) fn typecheck_term(
    term: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    reg: &TypeRegistry<'_>,
    context: &str,
) -> Result<VclType, KernelError> {
    match term {
        VclTerm::Lit { value, origin } => {
            reg.check_value(value, None, &format!("literal in {context}"), origin)
        }
        VclTerm::Var { id, .. } => {
            scope
                .get(id)
                .cloned()
                .ok_or_else(|| KernelError::UnboundVariable {
                    context: context.to_string(),
                    var: *id,
                })
        }
        VclTerm::Let {
            var,
            ty,
            val,
            body,
            origin,
        } => {
            reg.validate_type(ty)?;
            let val_ty = typecheck_term(val, scope, reg, context)?;
            if &val_ty != ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("let binding in {context}"),
                    expected: ty.to_string(),
                    actual: val_ty.to_string(),
                    origin: origin.clone(),
                });
            }
            let mut next_scope = scope.clone();
            next_scope.insert(*var, ty.clone());
            typecheck_term(body, &next_scope, reg, context)
        }
        VclTerm::Unary { op, expr, origin } => {
            let inner = typecheck_term(expr, scope, reg, context)?;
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
                    Ok(VclType::Int)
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
                    Ok(VclType::Bool)
                }
            }
        }
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            let lt = typecheck_term(lhs, scope, reg, context)?;
            let rt = typecheck_term(rhs, scope, reg, context)?;
            match op {
                VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul | VclBinOp::Div | VclBinOp::Mod => {
                    if (lt == VclType::Int && rt == VclType::Int)
                        || (lt == VclType::U64 && rt == VclType::U64)
                    {
                        Ok(lt)
                    } else {
                        Err(KernelError::TypeMismatch {
                            context: format!("arithmetic op in {context}"),
                            expected: "(Int, Int) or (u64, u64)".to_string(),
                            actual: format!("({lt}, {rt})"),
                            origin: origin.clone(),
                        })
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
                    Ok(VclType::Bool)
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
                    Ok(VclType::Bool)
                }
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            origin,
        } => {
            let ct = typecheck_term(cond, scope, reg, context)?;
            if ct != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("if condition in {context}"),
                    expected: "Bool".to_string(),
                    actual: ct.to_string(),
                    origin: cond.origin().cloned().or_else(|| origin.clone()),
                });
            }
            let tt = typecheck_term(then_branch, scope, reg, context)?;
            let et = typecheck_term(else_branch, scope, reg, context)?;
            if tt != et {
                return Err(KernelError::TypeMismatch {
                    context: format!("if branches in {context}"),
                    expected: tt.to_string(),
                    actual: et.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(tt)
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
            for (arg, (_, pname, pty)) in args.iter().zip(&def.params) {
                let aty = typecheck_term(arg, scope, reg, context)?;
                if &aty != pty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("argument '{}' to '{}' in {}", pname, def.name, context),
                        expected: pty.to_string(),
                        actual: aty.to_string(),
                        origin: arg.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            Ok(def.ret_ty.clone())
        }
        VclTerm::TupleLit { items, .. } => {
            let mut tys = Vec::with_capacity(items.len());
            for i in items {
                tys.push(typecheck_term(i, scope, reg, context)?);
            }
            Ok(VclType::Tuple(tys))
        }
        VclTerm::TupleProj {
            tuple,
            index,
            origin,
        } => {
            let tty = typecheck_term(tuple, scope, reg, context)?;
            match tty {
                VclType::Tuple(ts) if *index < ts.len() => Ok(ts[*index].clone()),
                other => Err(KernelError::TypeMismatch {
                    context: format!("tuple projection .{index} in {context}"),
                    expected: format!("tuple of length > {index}"),
                    actual: other.to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::SomeLit {
            elem_ty,
            value,
            origin,
        } => {
            reg.validate_type(elem_ty)?;
            let vty = typecheck_term(value, scope, reg, context)?;
            if &vty != elem_ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("Some(...) in {context}"),
                    expected: elem_ty.to_string(),
                    actual: vty.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Option(Box::new(elem_ty.clone())))
        }
        VclTerm::NoneLit { elem_ty, .. } => {
            reg.validate_type(elem_ty)?;
            Ok(VclType::Option(Box::new(elem_ty.clone())))
        }
        VclTerm::ListLit {
            elem_ty,
            items,
            origin,
        } => {
            reg.validate_type(elem_ty)?;
            for item in items {
                let ity = typecheck_term(item, scope, reg, context)?;
                if &ity != elem_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("list literal element in {context}"),
                        expected: elem_ty.to_string(),
                        actual: ity.to_string(),
                        origin: item.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            Ok(VclType::List(Box::new(elem_ty.clone())))
        }
        VclTerm::ListCons { head, tail, origin } => {
            let tail_ty = typecheck_term(tail, scope, reg, context)?;
            let VclType::List(elem_ty) = tail_ty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("cons tail in {context}"),
                    expected: "List<T>".to_string(),
                    actual: tail_ty.to_string(),
                    origin: tail.origin().cloned().or_else(|| origin.clone()),
                });
            };
            let head_ty = typecheck_term(head, scope, reg, context)?;
            if head_ty != *elem_ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("cons head in {context}"),
                    expected: elem_ty.to_string(),
                    actual: head_ty.to_string(),
                    origin: head.origin().cloned().or_else(|| origin.clone()),
                });
            }
            Ok(VclType::List(elem_ty))
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            origin,
        } => {
            let mty = VclType::Map(Box::new(key_ty.clone()), Box::new(val_ty.clone()));
            reg.validate_type(&mty)?;
            for (k, v) in entries {
                let kt = typecheck_term(k, scope, reg, context)?;
                if &kt != key_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("map literal key in {context}"),
                        expected: key_ty.to_string(),
                        actual: kt.to_string(),
                        origin: k.origin().cloned().or_else(|| origin.clone()),
                    });
                }
                let vt = typecheck_term(v, scope, reg, context)?;
                if &vt != val_ty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("map literal value in {context}"),
                        expected: val_ty.to_string(),
                        actual: vt.to_string(),
                        origin: v.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            Ok(mty)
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
            for (fexpr, (fname, fty)) in fields.iter().zip(&sdecl.fields) {
                let ety = typecheck_term(fexpr, scope, reg, context)?;
                if &ety != fty {
                    return Err(KernelError::TypeMismatch {
                        context: format!("field '{}' of '{}' in {context}", fname, sdecl.name),
                        expected: fty.to_string(),
                        actual: ety.to_string(),
                        origin: fexpr.origin().cloned().or_else(|| origin.clone()),
                    });
                }
            }
            Ok(VclType::Struct(*id))
        }
        VclTerm::FieldProj {
            base,
            field_idx,
            origin,
        } => {
            let bty = typecheck_term(base, scope, reg, context)?;
            match bty {
                VclType::Struct(sid) => {
                    let sdecl = reg.structs.get(&sid).ok_or(KernelError::UnknownTypeDecl {
                        kind: "struct",
                        id: sid.0,
                    })?;
                    if *field_idx >= sdecl.fields.len() {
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
                    Ok(sdecl.fields[*field_idx].1.clone())
                }
                other => Err(KernelError::TypeMismatch {
                    context: format!("field projection in {context}"),
                    expected: "Struct".to_string(),
                    actual: other.to_string(),
                    origin: origin.clone(),
                }),
            }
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
                (None, None) => {}
                (Some(ept), Some(pexpr)) => {
                    let pty = typecheck_term(pexpr, scope, reg, context)?;
                    if &pty != ept {
                        return Err(KernelError::TypeMismatch {
                            context: format!("variant '{}::{}' in {context}", edecl.name, vname),
                            expected: ept.to_string(),
                            actual: pty.to_string(),
                            origin: origin.clone(),
                        });
                    }
                }
                (exp, act) => {
                    return Err(KernelError::ArityMismatch {
                        callee: format!("{}::{}", edecl.name, vname),
                        expected: usize::from(exp.is_some()),
                        actual: usize::from(act.is_some()),
                    });
                }
            }
            Ok(VclType::Enum(*id))
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            origin,
        } => {
            reg.validate_type(ret_ty)?;
            reg.validate_type(state_ty)?;
            let sty = typecheck_term(state, scope, reg, context)?;
            if &sty != state_ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("Step::Continue in {context}"),
                    expected: state_ty.to_string(),
                    actual: sty.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Step {
                ret_ty: Box::new(ret_ty.clone()),
                state_ty: Box::new(state_ty.clone()),
            })
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            origin,
        } => {
            reg.validate_type(ret_ty)?;
            reg.validate_type(state_ty)?;
            let rty = typecheck_term(value, scope, reg, context)?;
            if &rty != ret_ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("Step::Return in {context}"),
                    expected: ret_ty.to_string(),
                    actual: rty.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Step {
                ret_ty: Box::new(ret_ty.clone()),
                state_ty: Box::new(state_ty.clone()),
            })
        }
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => {
            let sty = typecheck_term(scrutinee, scope, reg, context)?;
            if arms.is_empty() {
                return Err(KernelError::NonExhaustiveMatch {
                    context: context.to_string(),
                    origin: origin.clone(),
                });
            }
            let mut result_ty: Option<VclType> = None;
            for arm in arms {
                let mut arm_bindings = BTreeMap::new();
                check_pattern(&arm.pattern, &sty, reg, context, &mut arm_bindings, origin)?;
                let mut arm_scope = scope.clone();
                for (vid, bty) in arm_bindings {
                    arm_scope.insert(vid, bty);
                }
                if let Some(g) = &arm.guard {
                    let gty = typecheck_term(g, &arm_scope, reg, context)?;
                    if gty != VclType::Bool {
                        return Err(KernelError::TypeMismatch {
                            context: format!("match guard in {context}"),
                            expected: "Bool".to_string(),
                            actual: gty.to_string(),
                            origin: g.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                }
                let bty = typecheck_term(&arm.body, &arm_scope, reg, context)?;
                if let Some(prev) = &result_ty {
                    if prev != &bty {
                        return Err(KernelError::TypeMismatch {
                            context: format!("match arms in {context}"),
                            expected: prev.to_string(),
                            actual: bty.to_string(),
                            origin: arm.body.origin().cloned().or_else(|| origin.clone()),
                        });
                    }
                } else {
                    result_ty = Some(bty);
                }
            }
            if !is_match_exhaustive(&sty, arms, reg) {
                return Err(KernelError::NonExhaustiveMatch {
                    context: context.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(result_ty.unwrap())
        }
        VclTerm::Container { op, origin } => {
            typecheck_container_op(op, scope, reg, context, origin)
        }
        VclTerm::FoldUntil {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let cty = typecheck_term(coll, scope, reg, context)?;
            let elem_ty = collection_elem_type(&cty, context, origin)?;
            let state_ty = typecheck_term(init, scope, reg, context)?;
            let env_tys = typecheck_args(env_args, scope, reg, context)?;
            let sdef = reg
                .defs
                .get(step_def)
                .ok_or(KernelError::UnknownDefinition { id: *step_def })?;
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
                } if ret_state.as_ref() == &state_ty => Ok(sdef.ret_ty.clone()),
                other => Err(KernelError::TypeMismatch {
                    context: format!("fold_until step '{}' return type in {context}", sdef.name),
                    expected: format!("Step<R, {state_ty}>"),
                    actual: other.to_string(),
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::ListFold {
            coll,
            init,
            step_def,
            env_args,
            origin,
        } => {
            let cty = typecheck_term(coll, scope, reg, context)?;
            let elem_ty = collection_elem_type(&cty, context, origin)?;
            let acc_ty = typecheck_term(init, scope, reg, context)?;
            let env_tys = typecheck_args(env_args, scope, reg, context)?;
            let sdef = reg
                .defs
                .get(step_def)
                .ok_or(KernelError::UnknownDefinition { id: *step_def })?;
            check_combinator_params(sdef, &env_tys, &[acc_ty.clone(), elem_ty], context, origin)?;
            if sdef.ret_ty != acc_ty {
                return Err(KernelError::TypeMismatch {
                    context: format!("fold step '{}' return type in {context}", sdef.name),
                    expected: acc_ty.to_string(),
                    actual: sdef.ret_ty.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(acc_ty)
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            origin,
        } => {
            let lty = typecheck_term(list, scope, reg, context)?;
            let VclType::List(elem_ty) = lty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("list_map receiver in {context}"),
                    expected: "List<T>".to_string(),
                    actual: lty.to_string(),
                    origin: origin.clone(),
                });
            };
            let env_tys = typecheck_args(env_args, scope, reg, context)?;
            let mdef = reg
                .defs
                .get(map_def)
                .ok_or(KernelError::UnknownDefinition { id: *map_def })?;
            check_combinator_params(mdef, &env_tys, &[*elem_ty], context, origin)?;
            Ok(VclType::List(Box::new(mdef.ret_ty.clone())))
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            origin,
        } => {
            let lty = typecheck_term(list, scope, reg, context)?;
            let VclType::List(elem_ty) = &lty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("list_filter receiver in {context}"),
                    expected: "List<T>".to_string(),
                    actual: lty.to_string(),
                    origin: origin.clone(),
                });
            };
            let env_tys = typecheck_args(env_args, scope, reg, context)?;
            let pdef = reg
                .defs
                .get(pred_def)
                .ok_or(KernelError::UnknownDefinition { id: *pred_def })?;
            check_combinator_params(pdef, &env_tys, &[(**elem_ty).clone()], context, origin)?;
            if pdef.ret_ty != VclType::Bool {
                return Err(KernelError::TypeMismatch {
                    context: format!("list_filter predicate '{}' in {context}", pdef.name),
                    expected: "Bool".to_string(),
                    actual: pdef.ret_ty.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(lty)
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => {
            let mty = typecheck_term(map, scope, reg, context)?;
            let VclType::Map(kty, vty) = mty else {
                return Err(KernelError::TypeMismatch {
                    context: format!("map_values receiver in {context}"),
                    expected: "Map<K, V>".to_string(),
                    actual: mty.to_string(),
                    origin: origin.clone(),
                });
            };
            let env_tys = typecheck_args(env_args, scope, reg, context)?;
            let mdef = reg
                .defs
                .get(map_def)
                .ok_or(KernelError::UnknownDefinition { id: *map_def })?;
            check_combinator_params(mdef, &env_tys, &[*kty.clone(), *vty], context, origin)?;
            Ok(VclType::Map(kty, Box::new(mdef.ret_ty.clone())))
        }
    }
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

fn typecheck_args(
    args: &[VclTerm],
    scope: &BTreeMap<VarId, VclType>,
    reg: &TypeRegistry<'_>,
    context: &str,
) -> Result<Vec<VclType>, KernelError> {
    let mut out = Vec::with_capacity(args.len());
    for a in args {
        out.push(typecheck_term(a, scope, reg, context)?);
    }
    Ok(out)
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

fn typecheck_container_op(
    op: &VclContainerOp,
    scope: &BTreeMap<VarId, VclType>,
    reg: &TypeRegistry<'_>,
    context: &str,
    origin: &Option<SourceOrigin>,
) -> Result<VclType, KernelError> {
    match op {
        VclContainerOp::ListConcat { lhs, rhs } => {
            let lt = typecheck_term(lhs, scope, reg, context)?;
            let rt = typecheck_term(rhs, scope, reg, context)?;
            if !matches!(lt, VclType::List(_)) || lt != rt {
                return Err(KernelError::TypeMismatch {
                    context: format!("list '++' in {context}"),
                    expected: "matching List<T>".to_string(),
                    actual: format!("({lt}, {rt})"),
                    origin: origin.clone(),
                });
            }
            Ok(lt)
        }
        VclContainerOp::ListLen { list } => {
            let lt = typecheck_term(list, scope, reg, context)?;
            if !matches!(lt, VclType::List(_)) {
                return Err(KernelError::TypeMismatch {
                    context: format!("List::len in {context}"),
                    expected: "List<T>".to_string(),
                    actual: lt.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Int)
        }
        VclContainerOp::ListGet { list, index } => {
            let lt = typecheck_term(list, scope, reg, context)?;
            let it = typecheck_term(index, scope, reg, context)?;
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
            Ok(VclType::Option(elem))
        }
        VclContainerOp::ListContains { list, elem } => {
            let lt = typecheck_term(list, scope, reg, context)?;
            let et = typecheck_term(elem, scope, reg, context)?;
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
            Ok(VclType::Bool)
        }
        VclContainerOp::ListPush { list, elem } => {
            let lt = typecheck_term(list, scope, reg, context)?;
            let et = typecheck_term(elem, scope, reg, context)?;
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
            Ok(lt)
        }
        VclContainerOp::ListSumInt { list } => {
            let lt = typecheck_term(list, scope, reg, context)?;
            if lt != VclType::List(Box::new(VclType::Int)) {
                return Err(KernelError::TypeMismatch {
                    context: format!("List::sum in {context}"),
                    expected: "List<Int>".to_string(),
                    actual: lt.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Int)
        }
        VclContainerOp::MapLen { map } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            if !matches!(mt, VclType::Map(_, _)) {
                return Err(KernelError::TypeMismatch {
                    context: format!("Map::len in {context}"),
                    expected: "Map<K, V>".to_string(),
                    actual: mt.to_string(),
                    origin: origin.clone(),
                });
            }
            Ok(VclType::Int)
        }
        VclContainerOp::MapContains { map, key } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let kt = typecheck_term(key, scope, reg, context)?;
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
            Ok(VclType::Bool)
        }
        VclContainerOp::MapGet { map, key } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let kt = typecheck_term(key, scope, reg, context)?;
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
            Ok(VclType::Option(mv))
        }
        VclContainerOp::MapSet { map, key, val } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let kt = typecheck_term(key, scope, reg, context)?;
            let vt = typecheck_term(val, scope, reg, context)?;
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
            Ok(mt)
        }
        VclContainerOp::MapRemove { map, key } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let kt = typecheck_term(key, scope, reg, context)?;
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
            Ok(mt)
        }
        VclContainerOp::MapKeys { map } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let VclType::Map(mk, _) = mt else {
                return Err(KernelError::TypeMismatch {
                    context: format!("Map::keys in {context}"),
                    expected: "Map<K, V>".to_string(),
                    actual: mt.to_string(),
                    origin: origin.clone(),
                });
            };
            Ok(VclType::List(mk))
        }
        VclContainerOp::MapValues { map } => {
            let mt = typecheck_term(map, scope, reg, context)?;
            let VclType::Map(_, mv) = mt else {
                return Err(KernelError::TypeMismatch {
                    context: format!("Map::values in {context}"),
                    expected: "Map<K, V>".to_string(),
                    actual: mt.to_string(),
                    origin: origin.clone(),
                });
            };
            Ok(VclType::List(mv))
        }
    }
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
#[inline(never)]
pub(crate) fn check_domain(
    def_name: &str,
    term: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> Result<(), KernelError> {
    match term {
        VclTerm::Lit { .. } | VclTerm::Var { .. } | VclTerm::NoneLit { .. } => Ok(()),
        VclTerm::Let {
            var, ty, val, body, ..
        } => check_domain_let(def_name, *var, ty, val, body, scope, facts, reg),
        VclTerm::Unary { op, expr, origin } => {
            check_domain(def_name, expr, scope, facts, reg)?;
            let expr_ty = typecheck_term(expr, scope, reg, def_name)?;
            match (op, &expr_ty) {
                (VclUnaryOp::Neg, VclType::Int) | (VclUnaryOp::Not, VclType::Bool) => Ok(()),
                _ => Err(KernelError::UnresolvedDomainCheck {
                    def: def_name.to_string(),
                    op: "unsupported_unary",
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::TupleProj { tuple: expr, .. }
        | VclTerm::SomeLit { value: expr, .. }
        | VclTerm::FieldProj { base: expr, .. }
        | VclTerm::StepContinue { state: expr, .. }
        | VclTerm::StepReturn { value: expr, .. } => {
            check_domain(def_name, expr, scope, facts, reg)
        }
        VclTerm::Binary {
            op,
            lhs,
            rhs,
            origin,
        } => {
            check_domain(def_name, lhs, scope, facts, reg)?;
            check_domain(def_name, rhs, scope, facts, reg)?;
            let lty = typecheck_term(lhs, scope, reg, def_name)?;
            let rty = typecheck_term(rhs, scope, reg, def_name)?;
            match (op, &lty, &rty) {
                // Mathematical `BigInt`: +, -, * are total; /, % require rhs != 0.
                (VclBinOp::Add | VclBinOp::Sub | VclBinOp::Mul, VclType::Int, VclType::Int) => {
                    Ok(())
                }
                (VclBinOp::Div, VclType::Int, VclType::Int) => {
                    if facts.is_nonzero(rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "div",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        })
                    }
                }
                (VclBinOp::Mod, VclType::Int, VclType::Int) => {
                    if facts.is_nonzero(rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "mod",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        })
                    }
                }
                // Machine `u64`: fail-closed checked arithmetic matching `eval.rs`!
                (VclBinOp::Add, VclType::U64, VclType::U64) => {
                    if facts.is_u64_add_safe(lhs, rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "u64_add",
                            origin: origin.clone(),
                        })
                    }
                }
                (VclBinOp::Sub, VclType::U64, VclType::U64) => {
                    if facts.is_u64_sub_safe(lhs, rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "u64_sub",
                            origin: origin.clone(),
                        })
                    }
                }
                (VclBinOp::Mul, VclType::U64, VclType::U64) => {
                    if facts.is_u64_mul_safe(lhs, rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "u64_mul",
                            origin: origin.clone(),
                        })
                    }
                }
                (VclBinOp::Div, VclType::U64, VclType::U64) => {
                    if facts.is_nonzero(rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "u64_div",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        })
                    }
                }
                (VclBinOp::Mod, VclType::U64, VclType::U64) => {
                    if facts.is_nonzero(rhs) {
                        Ok(())
                    } else {
                        Err(KernelError::UnresolvedDomainCheck {
                            def: def_name.to_string(),
                            op: "u64_rem",
                            origin: rhs.origin().cloned().or_else(|| origin.clone()),
                        })
                    }
                }
                // Total structural equality and numeric ordering.
                (VclBinOp::Eq | VclBinOp::Ne, a, b) if a == b => Ok(()),
                (
                    VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                    VclType::Int,
                    VclType::Int,
                )
                | (
                    VclBinOp::Lt | VclBinOp::Le | VclBinOp::Gt | VclBinOp::Ge,
                    VclType::U64,
                    VclType::U64,
                ) => Ok(()),
                // Fail-closed default for any unhandled operator/type pair.
                _ => Err(KernelError::UnresolvedDomainCheck {
                    def: def_name.to_string(),
                    op: "unsupported_binop",
                    origin: origin.clone(),
                }),
            }
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => check_domain_if(def_name, cond, then_branch, else_branch, scope, facts, reg),
        VclTerm::Call {
            callee,
            args,
            origin,
        } => {
            for a in args {
                check_domain(def_name, a, scope, facts, reg)?;
            }
            let target = reg
                .defs
                .get(callee)
                .ok_or(KernelError::UnknownDefinition { id: *callee })?;
            if let Some(req) = &target.requires
                && !can_discharge_callee_req(req, &target.params, args, facts)
            {
                return Err(KernelError::UnresolvedCalleePrecondition {
                    caller: def_name.to_string(),
                    callee: target.name.clone(),
                    origin: origin.clone(),
                });
            }
            Ok(())
        }
        VclTerm::TupleLit { items, .. }
        | VclTerm::ListLit { items, .. }
        | VclTerm::StructLit { fields: items, .. } => {
            for i in items {
                check_domain(def_name, i, scope, facts, reg)?;
            }
            Ok(())
        }
        VclTerm::ListCons { head, tail, .. } => {
            check_domain(def_name, head, scope, facts, reg)?;
            check_domain(def_name, tail, scope, facts, reg)
        }
        VclTerm::MapLit { entries, .. } => {
            for (k, v) in entries {
                check_domain(def_name, k, scope, facts, reg)?;
                check_domain(def_name, v, scope, facts, reg)?;
            }
            Ok(())
        }
        VclTerm::EnumLit { payload, .. } => {
            if let Some(p) = payload {
                check_domain(def_name, p, scope, facts, reg)?;
            }
            Ok(())
        }
        VclTerm::Match {
            scrutinee,
            arms,
            origin,
        } => check_domain_match(def_name, scrutinee, arms, origin, scope, facts, reg),
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, rhs } => {
                check_domain(def_name, lhs, scope, facts, reg)?;
                check_domain(def_name, rhs, scope, facts, reg)
            }
            VclContainerOp::ListLen { list } | VclContainerOp::ListSumInt { list } => {
                check_domain(def_name, list, scope, facts, reg)
            }
            VclContainerOp::ListGet { list, index } => {
                check_domain(def_name, list, scope, facts, reg)?;
                check_domain(def_name, index, scope, facts, reg)
            }
            VclContainerOp::ListContains { list, elem }
            | VclContainerOp::ListPush { list, elem } => {
                check_domain(def_name, list, scope, facts, reg)?;
                check_domain(def_name, elem, scope, facts, reg)
            }
            VclContainerOp::MapLen { map }
            | VclContainerOp::MapKeys { map }
            | VclContainerOp::MapValues { map } => check_domain(def_name, map, scope, facts, reg),
            VclContainerOp::MapContains { map, key }
            | VclContainerOp::MapGet { map, key }
            | VclContainerOp::MapRemove { map, key } => {
                check_domain(def_name, map, scope, facts, reg)?;
                check_domain(def_name, key, scope, facts, reg)
            }
            VclContainerOp::MapSet { map, key, val } => {
                check_domain(def_name, map, scope, facts, reg)?;
                check_domain(def_name, key, scope, facts, reg)?;
                check_domain(def_name, val, scope, facts, reg)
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
            check_domain(def_name, coll, scope, facts, reg)?;
            check_domain(def_name, init, scope, facts, reg)?;
            for a in env_args {
                check_domain(def_name, a, scope, facts, reg)?;
            }
            check_higher_order_callee_req(def_name, *step_def, env_args, facts, reg, origin)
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
            check_domain(def_name, list, scope, facts, reg)?;
            for a in env_args {
                check_domain(def_name, a, scope, facts, reg)?;
            }
            check_higher_order_callee_req(def_name, *callee_def, env_args, facts, reg, origin)
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            origin,
        } => {
            check_domain(def_name, map, scope, facts, reg)?;
            for a in env_args {
                check_domain(def_name, a, scope, facts, reg)?;
            }
            check_higher_order_callee_req(def_name, *map_def, env_args, facts, reg, origin)
        }
    }
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn check_domain_let(
    def_name: &str,
    var: VarId,
    ty: &VclType,
    val: &VclTerm,
    body: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> Result<(), KernelError> {
    check_domain(def_name, val, scope, facts, reg)?;
    let val_canon = CanonTerm::from_term(val, &facts.alias_env);
    let mut shadowed = BTreeSet::new();
    shadowed.insert(var);
    let mut inner_facts = facts.without_vars(&shadowed);
    if let Some(vc) = val_canon
        && !vc.mentions_any(&shadowed)
    {
        inner_facts.alias_env.insert(var, vc);
    }
    let mut inner_scope = scope.clone();
    inner_scope.insert(var, ty.clone());
    check_domain(def_name, body, &inner_scope, &inner_facts, reg)
}

#[inline(never)]
fn check_domain_if(
    def_name: &str,
    cond: &VclTerm,
    then_branch: &VclTerm,
    else_branch: &VclTerm,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> Result<(), KernelError> {
    check_domain(def_name, cond, scope, facts, reg)?;
    if facts.is_provably_true(cond) {
        let then_facts = facts.with_true_cond(cond);
        check_domain(def_name, then_branch, scope, &then_facts, reg)
    } else if facts.is_provably_false(cond) {
        let else_facts = facts.with_false_cond(cond);
        check_domain(def_name, else_branch, scope, &else_facts, reg)
    } else {
        let then_facts = facts.with_true_cond(cond);
        check_domain(def_name, then_branch, scope, &then_facts, reg)?;
        drop(then_facts);
        let else_facts = facts.with_false_cond(cond);
        check_domain(def_name, else_branch, scope, &else_facts, reg)
    }
}

fn always_returns_step(term: &VclTerm) -> bool {
    match term {
        VclTerm::StepReturn { .. } => true,
        VclTerm::Let { body, .. } => always_returns_step(body),
        VclTerm::If {
            then_branch,
            else_branch,
            ..
        } => always_returns_step(then_branch) && always_returns_step(else_branch),
        _ => false,
    }
}

fn always_continues_step(term: &VclTerm) -> bool {
    match term {
        VclTerm::StepContinue { .. } => true,
        VclTerm::Let { body, .. } => always_continues_step(body),
        VclTerm::If {
            then_branch,
            else_branch,
            ..
        } => always_continues_step(then_branch) && always_continues_step(else_branch),
        _ => false,
    }
}

#[inline(never)]
fn check_domain_match(
    def_name: &str,
    scrutinee: &VclTerm,
    arms: &[VclMatchArm],
    origin: &Option<SourceOrigin>,
    scope: &BTreeMap<VarId, VclType>,
    facts: &PathFacts,
    reg: &TypeRegistry<'_>,
) -> Result<(), KernelError> {
    check_domain(def_name, scrutinee, scope, facts, reg)?;
    let scrut_ty = typecheck_term(scrutinee, scope, reg, def_name)?;
    for arm in arms {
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
        let mut arm_scope = scope.clone();
        arm_scope.extend(arm_bindings);
        let mut arm_reachable = true;

        // Refine path facts when matching on `if cond then StepReturn(..) else StepContinue(..)`
        // (and its symmetric forms) emitted for partial early returns.
        // CRITICAL: evaluate `cond` strictly in the OUTER `facts` scope FIRST, then strip all
        // facts mentioning pattern-bound variables via `without_vars(&bound)` so outer facts can
        // never leak onto a shadowed pattern binder (even when `cond` is non-canonical).
        let mut refined_outer_facts: Option<PathFacts> = None;
        if let VclTerm::If {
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
        let mut arm_facts = match refined_outer_facts {
            Some(ref outer) => outer.without_vars(&bound),
            None => facts.without_vars(&bound),
        };

        if let Some(g) = &arm.guard {
            check_domain(def_name, g, &arm_scope, &arm_facts, reg)?;
            if arm_facts.is_provably_false(g) {
                arm_reachable = false;
            } else {
                arm_facts = arm_facts.with_true_cond(g);
            }
        }
        if arm_reachable {
            check_domain(def_name, &arm.body, &arm_scope, &arm_facts, reg)?;
        }
    }
    Ok(())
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

fn is_provably_bool(cond: &VclTerm, expected: bool, env: &CanonEnv<'_>, facts: &PathFacts) -> bool {
    if let Some(canon) = CanonTerm::from_term_env(cond, env) {
        if let CanonTerm::Lit(VclValue::Bool(b)) = canon {
            return b == expected;
        }
        if expected && facts.known_true.contains(&canon) {
            return true;
        }
        if !expected && facts.known_false.contains(&canon) {
            return true;
        }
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
        VclTerm::Binary { op, lhs, rhs, .. } => {
            let (Some(cl), Some(cr)) = (
                CanonTerm::from_term_env(lhs, env),
                CanonTerm::from_term_env(rhs, env),
            ) else {
                return false;
            };
            if let (CanonTerm::Lit(lv), CanonTerm::Lit(rv)) = (&cl, &cr)
                && let Some(res) = eval_lit_binop(*op, lv, rv)
            {
                return res == expected;
            }
            match (op, expected) {
                (VclBinOp::Ne, true) | (VclBinOp::Eq, false) => {
                    if is_zero_num_term(&cr) && facts.is_nonzero_canon(&cl) {
                        return true;
                    }
                    if is_zero_num_term(&cl) && facts.is_nonzero_canon(&cr) {
                        return true;
                    }
                    let ne_lr =
                        CanonTerm::Binary(VclBinOp::Ne, Box::new(cl.clone()), Box::new(cr.clone()));
                    let ne_rl =
                        CanonTerm::Binary(VclBinOp::Ne, Box::new(cr.clone()), Box::new(cl.clone()));
                    let eq_lr = CanonTerm::Binary(VclBinOp::Eq, Box::new(cl), Box::new(cr));
                    let eq_rl = match &eq_lr {
                        CanonTerm::Binary(_, l, r) => {
                            CanonTerm::Binary(VclBinOp::Eq, r.clone(), l.clone())
                        }
                        _ => unreachable!(),
                    };
                    facts.known_true.contains(&ne_lr)
                        || facts.known_true.contains(&ne_rl)
                        || facts.known_false.contains(&eq_lr)
                        || facts.known_false.contains(&eq_rl)
                }
                (VclBinOp::Eq, true) | (VclBinOp::Ne, false) => {
                    if cl == cr {
                        return true;
                    }
                    let eq_lr =
                        CanonTerm::Binary(VclBinOp::Eq, Box::new(cl.clone()), Box::new(cr.clone()));
                    let eq_rl =
                        CanonTerm::Binary(VclBinOp::Eq, Box::new(cr.clone()), Box::new(cl.clone()));
                    let ne_lr = CanonTerm::Binary(VclBinOp::Ne, Box::new(cl), Box::new(cr));
                    let ne_rl = match &ne_lr {
                        CanonTerm::Binary(_, l, r) => {
                            CanonTerm::Binary(VclBinOp::Ne, r.clone(), l.clone())
                        }
                        _ => unreachable!(),
                    };
                    facts.known_true.contains(&eq_lr)
                        || facts.known_true.contains(&eq_rl)
                        || facts.known_false.contains(&ne_lr)
                        || facts.known_false.contains(&ne_rl)
                }
                (VclBinOp::Ge, true) | (VclBinOp::Lt, false) => {
                    if cl == cr || facts.ge_pairs.contains(&(cl.clone(), cr.clone())) {
                        return true;
                    }
                    if facts.has_u64_bound(&cl) || facts.has_u64_bound(&cr) {
                        let (l_lo, _) = facts.u64_bounds(&cl);
                        let (_, r_hi) = facts.u64_bounds(&cr);
                        return l_lo >= r_hi;
                    }
                    false
                }
                (VclBinOp::Gt, true) | (VclBinOp::Le, false) => {
                    if facts.has_u64_bound(&cl) || facts.has_u64_bound(&cr) {
                        let (l_lo, _) = facts.u64_bounds(&cl);
                        let (_, r_hi) = facts.u64_bounds(&cr);
                        return l_lo > r_hi;
                    }
                    false
                }
                (VclBinOp::Le, true) | (VclBinOp::Gt, false) => {
                    if cl == cr || facts.ge_pairs.contains(&(cr.clone(), cl.clone())) {
                        return true;
                    }
                    if facts.has_u64_bound(&cl) || facts.has_u64_bound(&cr) {
                        let (_, l_hi) = facts.u64_bounds(&cl);
                        let (r_lo, _) = facts.u64_bounds(&cr);
                        return l_hi <= r_lo;
                    }
                    false
                }
                (VclBinOp::Lt, true) | (VclBinOp::Ge, false) => {
                    if facts.has_u64_bound(&cl) || facts.has_u64_bound(&cr) {
                        let (_, l_hi) = facts.u64_bounds(&cl);
                        let (r_lo, _) = facts.u64_bounds(&cr);
                        return l_hi < r_lo;
                    }
                    false
                }
                _ => false,
            }
        }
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
            let t_canon = CanonTerm::from_term_env(then_branch, env);
            let e_canon = CanonTerm::from_term_env(else_branch, env);
            if e_canon == Some(CanonTerm::Lit(VclValue::Bool(false))) {
                if expected {
                    is_provably_bool(c, true, env, facts)
                        && is_provably_bool(then_branch, true, env, facts)
                } else {
                    is_provably_bool(c, false, env, facts)
                        || is_provably_bool(then_branch, false, env, facts)
                }
            } else if t_canon == Some(CanonTerm::Lit(VclValue::Bool(true))) {
                if expected {
                    is_provably_bool(c, true, env, facts)
                        || is_provably_bool(else_branch, true, env, facts)
                } else {
                    is_provably_bool(c, false, env, facts)
                        && is_provably_bool(else_branch, false, env, facts)
                }
            } else if t_canon == Some(CanonTerm::Lit(VclValue::Bool(false)))
                && e_canon == Some(CanonTerm::Lit(VclValue::Bool(true)))
            {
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

pub(crate) fn hash_pattern(
    pat: &VclPattern,
    var_indices: &mut BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    hasher: &mut Sha256,
) {
    match pat {
        VclPattern::Wildcard => hasher.update(b"PW"),
        VclPattern::Bind(vid) => {
            let idx = *next_idx;
            *next_idx += 1;
            var_indices.insert(*vid, idx);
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
                hash_pattern(p, var_indices, next_idx, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclPattern::OptionSome(p) => {
            hasher.update(b"PSome(");
            hash_pattern(p, var_indices, next_idx, hasher);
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
                hash_pattern(p, var_indices, next_idx, hasher);
            }
            hasher.update(b")");
        }
        VclPattern::StepContinue(p) => {
            hasher.update(b"PCont(");
            hash_pattern(p, var_indices, next_idx, hasher);
            hasher.update(b")");
        }
        VclPattern::StepReturn(p) => {
            hasher.update(b"PRet(");
            hash_pattern(p, var_indices, next_idx, hasher);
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
    term: &VclTerm,
    var_indices: &BTreeMap<VarId, u32>,
    next_idx: &mut u32,
    admitted: &BTreeMap<DefId, AdmittedDef>,
    hasher: &mut Sha256,
) {
    match term {
        VclTerm::Lit { value, .. } => {
            hasher.update(b"L(");
            hasher.update(value.to_string().as_bytes());
            hasher.update(b")");
        }
        VclTerm::Var { id, .. } => {
            hasher.update(b"V(");
            let idx = var_indices.get(id).copied().unwrap_or(u32::MAX);
            hasher.update(idx.to_le_bytes());
            hasher.update(b")");
        }
        VclTerm::Let {
            var, ty, val, body, ..
        } => {
            hasher.update(b"Let(");
            hasher.update(ty.to_string().as_bytes());
            hash_term(val, var_indices, next_idx, admitted, hasher);
            let idx = *next_idx;
            *next_idx += 1;
            let mut inner = var_indices.clone();
            inner.insert(*var, idx);
            hash_term(body, &inner, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Unary { op, expr, .. } => {
            hasher.update(format!("U({op:?},").as_bytes());
            hash_term(expr, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Binary { op, lhs, rhs, .. } => {
            hasher.update(format!("B({op:?},").as_bytes());
            hash_term(lhs, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(rhs, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            hasher.update(b"If(");
            hash_term(cond, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(then_branch, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(else_branch, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Call { callee, args, .. } => {
            hasher.update(b"Call(");
            hash_callee_ref(*callee, admitted, hasher);
            for a in args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::TupleLit { items, .. } => {
            hasher.update(b"Tup(");
            for i in items {
                hash_term(i, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclTerm::TupleProj { tuple, index, .. } => {
            hasher.update(format!("TProj({index},").as_bytes());
            hash_term(tuple, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::SomeLit { elem_ty, value, .. } => {
            hasher.update(format!("Some({elem_ty},").as_bytes());
            hash_term(value, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::NoneLit { elem_ty, .. } => {
            hasher.update(format!("None({elem_ty})").as_bytes());
        }
        VclTerm::ListLit { elem_ty, items, .. } => {
            hasher.update(format!("List({elem_ty},").as_bytes());
            for i in items {
                hash_term(i, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclTerm::ListCons { head, tail, .. } => {
            hasher.update(b"LCons(");
            hash_term(head, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(tail, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::MapLit {
            key_ty,
            val_ty,
            entries,
            ..
        } => {
            hasher.update(format!("Map({key_ty},{val_ty},").as_bytes());
            for (k, v) in entries {
                hash_term(k, var_indices, next_idx, admitted, hasher);
                hasher.update(b":");
                hash_term(v, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclTerm::StructLit { id, fields, .. } => {
            hasher.update(format!("SLit({},", id.0).as_bytes());
            for f in fields {
                hash_term(f, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
            }
            hasher.update(b")");
        }
        VclTerm::FieldProj {
            base, field_idx, ..
        } => {
            hasher.update(format!("FProj({field_idx},").as_bytes());
            hash_term(base, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::EnumLit {
            id,
            variant_idx,
            payload,
            ..
        } => {
            hasher.update(format!("ELit({}:{variant_idx},", id.0).as_bytes());
            if let Some(p) = payload {
                hash_term(p, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::StepContinue {
            ret_ty,
            state_ty,
            state,
            ..
        } => {
            hasher.update(format!("SCont({ret_ty},{state_ty},").as_bytes());
            hash_term(state, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::StepReturn {
            ret_ty,
            state_ty,
            value,
            ..
        } => {
            hasher.update(format!("SRet({ret_ty},{state_ty},").as_bytes());
            hash_term(value, var_indices, next_idx, admitted, hasher);
            hasher.update(b")");
        }
        VclTerm::Match {
            scrutinee, arms, ..
        } => {
            hasher.update(b"Match(");
            hash_term(scrutinee, var_indices, next_idx, admitted, hasher);
            for arm in arms {
                let mut inner = var_indices.clone();
                hasher.update(b"|");
                hash_pattern(&arm.pattern, &mut inner, next_idx, hasher);
                if let Some(g) = &arm.guard {
                    hasher.update(b"?");
                    hash_term(g, &inner, next_idx, admitted, hasher);
                }
                hasher.update(b"=>");
                hash_term(&arm.body, &inner, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::Container { op, .. } => match op {
            VclContainerOp::ListConcat { lhs, rhs } => {
                hasher.update(b"LConcat(");
                hash_term(lhs, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(rhs, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::ListLen { list } => {
                hasher.update(b"LLen(");
                hash_term(list, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::ListGet { list, index } => {
                hasher.update(b"LGet(");
                hash_term(list, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(index, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::ListContains { list, elem } => {
                hasher.update(b"LHas(");
                hash_term(list, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(elem, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::ListPush { list, elem } => {
                hasher.update(b"LPush(");
                hash_term(list, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(elem, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::ListSumInt { list } => {
                hasher.update(b"LSum(");
                hash_term(list, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapLen { map } => {
                hasher.update(b"MLen(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapContains { map, key } => {
                hasher.update(b"MHas(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(key, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapGet { map, key } => {
                hasher.update(b"MGet(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(key, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapSet { map, key, val } => {
                hasher.update(b"MSet(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(key, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(val, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapRemove { map, key } => {
                hasher.update(b"MRem(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b",");
                hash_term(key, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapKeys { map } => {
                hasher.update(b"MKeys(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
            }
            VclContainerOp::MapValues { map } => {
                hasher.update(b"MVals(");
                hash_term(map, var_indices, next_idx, admitted, hasher);
                hasher.update(b")");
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
            hasher.update(b",");
            hash_term(coll, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(init, var_indices, next_idx, admitted, hasher);
            for a in env_args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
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
            hasher.update(b",");
            hash_term(coll, var_indices, next_idx, admitted, hasher);
            hasher.update(b",");
            hash_term(init, var_indices, next_idx, admitted, hasher);
            for a in env_args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::ListMap {
            list,
            map_def,
            env_args,
            ..
        } => {
            hasher.update(b"ListMap(");
            hash_callee_ref(*map_def, admitted, hasher);
            hasher.update(b",");
            hash_term(list, var_indices, next_idx, admitted, hasher);
            for a in env_args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::ListFilter {
            list,
            pred_def,
            env_args,
            ..
        } => {
            hasher.update(b"ListFilter(");
            hash_callee_ref(*pred_def, admitted, hasher);
            hasher.update(b",");
            hash_term(list, var_indices, next_idx, admitted, hasher);
            for a in env_args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
        }
        VclTerm::MapMapValues {
            map,
            map_def,
            env_args,
            ..
        } => {
            hasher.update(b"MapValues(");
            hash_callee_ref(*map_def, admitted, hasher);
            hasher.update(b",");
            hash_term(map, var_indices, next_idx, admitted, hasher);
            for a in env_args {
                hasher.update(b",");
                hash_term(a, var_indices, next_idx, admitted, hasher);
            }
            hasher.update(b")");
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

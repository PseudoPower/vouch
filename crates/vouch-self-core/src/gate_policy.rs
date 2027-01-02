#![forbid(unsafe_code)]
#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]

use alloc::vec;
use alloc::vec::Vec;
use vouch_rt::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LayerKind {
    Specs,
    Witnesses,
    Src,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum EvidenceKind {
    Proved,
    ProvedClosed,
    RuntimeCheckedProvedChecker,
    RuntimeCheckedAdapterOk,
    RuntimeCheckedUnproved,
    BoundedVerified,
    Tested,
    Falsified,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum AllowEvidence {
    Proved,
    ProvedClosed,
    RuntimeCheckedProvedChecker,
    RuntimeCheckedAdapterOk,
    RuntimeCheckedUnproved,
    BoundedVerified,
    Tested,
    UnknownAllowed,
}

pub fn is_forbidden_dep(from_layer: &LayerKind, to_layer: &LayerKind) -> bool {
    match (*from_layer).clone() {
        LayerKind::Specs => match (*to_layer).clone() {
            LayerKind::Src => true,
            LayerKind::Witnesses => true,
            _ => false,
        },
        LayerKind::Witnesses => match (*to_layer).clone() {
            LayerKind::Src => true,
            _ => false,
        },
        LayerKind::Src => false,
        LayerKind::Other => false,
    }
}

pub fn allow_matches(allow: &AllowEvidence, observed: &EvidenceKind) -> bool {
    match ((*allow).clone(), (*observed).clone()) {
        (AllowEvidence::Proved, EvidenceKind::Proved) => true,
        (AllowEvidence::ProvedClosed, EvidenceKind::ProvedClosed) => true,
        (AllowEvidence::RuntimeCheckedProvedChecker, EvidenceKind::RuntimeCheckedProvedChecker) => true,
        (AllowEvidence::RuntimeCheckedAdapterOk, EvidenceKind::RuntimeCheckedAdapterOk) => true,
        (AllowEvidence::RuntimeCheckedUnproved, EvidenceKind::RuntimeCheckedUnproved) => true,
        (AllowEvidence::BoundedVerified, EvidenceKind::BoundedVerified) => true,
        (AllowEvidence::Tested, EvidenceKind::Tested) => true,
        (AllowEvidence::UnknownAllowed, EvidenceKind::Unknown) => true,
        _ => false,
    }
}

pub fn gate_satisfied(globally_blocked_by_falsified: bool, observed: &Vec<EvidenceKind>, allowed: &Vec<AllowEvidence>) -> bool {
    if globally_blocked_by_falsified {
        return false;
    };
    for ev in ((*observed).clone()).into_iter() {
        for al in ((*allowed).clone()).into_iter() {
            if allow_matches(&al, &ev) {
                return true;
            };
        }
    }
    false
}

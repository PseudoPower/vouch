#![forbid(unsafe_code)]
#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]

use alloc::vec;
use alloc::vec::Vec;
use vouch_rt::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct WitnessAbortReason {
    pub candidate_reason: WitnessFailureKind,
    pub final_reason: WitnessFailureKind,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum WitnessFailureKind {
    AdapterOkFailed,
    WitnessRejected,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum WitnessDecision {
    CommitCandidate,
    CommitFallbackAfterCandidateFail(WitnessFailureKind),
    AbortBothFailed(WitnessAbortReason),
}

pub fn arbitrate_witness(cand_adapter_ok: bool, cand_witness_ok: bool, fb_adapter_ok: bool, fb_witness_ok: bool) -> WitnessDecision {
    if (!(cand_adapter_ok)) {
        if (!(fb_adapter_ok)) {
            WitnessDecision::AbortBothFailed(WitnessAbortReason { candidate_reason: WitnessFailureKind::AdapterOkFailed, final_reason: WitnessFailureKind::AdapterOkFailed })
        } else {
            if (!(fb_witness_ok)) {
                WitnessDecision::AbortBothFailed(WitnessAbortReason { candidate_reason: WitnessFailureKind::AdapterOkFailed, final_reason: WitnessFailureKind::WitnessRejected })
            } else {
                WitnessDecision::CommitFallbackAfterCandidateFail(WitnessFailureKind::AdapterOkFailed)
            }
        }
    } else {
        if (!(cand_witness_ok)) {
            if (!(fb_adapter_ok)) {
                WitnessDecision::AbortBothFailed(WitnessAbortReason { candidate_reason: WitnessFailureKind::WitnessRejected, final_reason: WitnessFailureKind::AdapterOkFailed })
            } else {
                if (!(fb_witness_ok)) {
                    WitnessDecision::AbortBothFailed(WitnessAbortReason { candidate_reason: WitnessFailureKind::WitnessRejected, final_reason: WitnessFailureKind::WitnessRejected })
                } else {
                    WitnessDecision::CommitFallbackAfterCandidateFail(WitnessFailureKind::WitnessRejected)
                }
            }
        } else {
            WitnessDecision::CommitCandidate
        }
    }
}

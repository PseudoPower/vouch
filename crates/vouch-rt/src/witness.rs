//! Runtime witness observation and failure reporting primitives for Vouch
//! `@verify(witness = ..., fallback = ...)` generated wrappers.

use alloc::vec::Vec;
use core::fmt;

/// Cause of a candidate or fallback rejection inside a witness wrapper.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WitnessFailureReason {
    /// The `via` adapter obligation (`AdapterOk`, e.g. `delta.equals_base()` on
    /// a `PreservedByFrame` branch) failed.
    AdapterOkFailed,
    /// The user-supplied `witness` predicate returned `false`.
    WitnessRejected,
}

impl fmt::Display for WitnessFailureReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AdapterOkFailed => f.write_str("AdapterOk failed"),
            Self::WitnessRejected => f.write_str("witness rejected"),
        }
    }
}

/// Structured lifecycle event emitted by a generated `@verify` wrapper.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WitnessEvent {
    /// Candidate passed `AdapterOk` (if applicable) and `witness`, and its
    /// staged write-set was committed.
    CandidateAccepted {
        candidate: &'static str,
        touched_keys: usize,
    },
    /// Candidate failed validation; its staged write-set was discarded without
    /// modifying caller state.
    CandidateFailed {
        candidate: &'static str,
        reason: WitnessFailureReason,
        touched_keys: usize,
    },
    /// Fallback executed from the clean original state, passed validation, and
    /// its write-set was committed.
    FallbackSucceeded {
        candidate: &'static str,
        fallback: &'static str,
        touched_keys: usize,
    },
    /// Fallback also failed validation; caller state remains completely
    /// unmodified.
    FallbackFailed {
        candidate: &'static str,
        fallback: &'static str,
        reason: WitnessFailureReason,
    },
}

/// Observer sink receiving [`WitnessEvent`]s from `@verify` wrappers.
pub trait WitnessObserver {
    fn on_event(&mut self, event: WitnessEvent);
}

impl<O: WitnessObserver + ?Sized> WitnessObserver for &mut O {
    #[inline]
    fn on_event(&mut self, event: WitnessEvent) {
        (**self).on_event(event);
    }
}

/// Zero-overhead default observer that discards all events.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct NoopObserver;

impl WitnessObserver for NoopObserver {
    #[inline]
    fn on_event(&mut self, _event: WitnessEvent) {}
}

/// In-memory observer that records all [`WitnessEvent`]s in emission order.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct RecordingObserver {
    events: Vec<WitnessEvent>,
}

impl RecordingObserver {
    #[inline]
    pub fn new() -> Self {
        Self { events: Vec::new() }
    }

    #[inline]
    pub fn events(&self) -> &[WitnessEvent] {
        &self.events
    }

    #[inline]
    pub fn into_events(self) -> Vec<WitnessEvent> {
        self.events
    }

    #[inline]
    pub fn clear(&mut self) {
        self.events.clear();
    }
}

impl WitnessObserver for RecordingObserver {
    #[inline]
    fn on_event(&mut self, event: WitnessEvent) {
        self.events.push(event);
    }
}

/// Error returned by `_checked` witness wrappers when both the candidate and
/// its fallback fail validation (leaving all caller `inout` state untouched).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WitnessRuntimeError {
    pub candidate: &'static str,
    pub fallback: &'static str,
    pub reason: WitnessFailureReason,
}

impl WitnessRuntimeError {
    #[inline]
    pub const fn new(
        candidate: &'static str,
        fallback: &'static str,
        reason: WitnessFailureReason,
    ) -> Self {
        Self {
            candidate,
            fallback,
            reason,
        }
    }
}

impl fmt::Display for WitnessRuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "vouch_rt: witness and fallback both failed for candidate '{}' (fallback '{}'): {}",
            self.candidate, self.fallback, self.reason
        )
    }
}

impl core::error::Error for WitnessRuntimeError {}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::string::ToString;

    use super::*;
    use crate::{DeltaMap, Int, int};

    #[test]
    fn noop_and_recording_observer_events() {
        let mut noop = NoopObserver;
        noop.on_event(WitnessEvent::CandidateAccepted {
            candidate: "cand",
            touched_keys: 2,
        });
        noop.on_event(WitnessEvent::CandidateFailed {
            candidate: "cand",
            reason: WitnessFailureReason::AdapterOkFailed,
            touched_keys: 2,
        });
        noop.on_event(WitnessEvent::FallbackSucceeded {
            candidate: "cand",
            fallback: "fb",
            touched_keys: 0,
        });
        noop.on_event(WitnessEvent::FallbackFailed {
            candidate: "cand",
            fallback: "fb",
            reason: WitnessFailureReason::WitnessRejected,
        });

        let mut rec = RecordingObserver::new();
        assert!(rec.events().is_empty());

        // Exercise `&mut O: WitnessObserver` forwarding impl as well.
        fn emit_all<O: WitnessObserver>(obs: &mut O) {
            obs.on_event(WitnessEvent::CandidateFailed {
                candidate: "settle_batch_guarded",
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: 2,
            });
            obs.on_event(WitnessEvent::FallbackSucceeded {
                candidate: "settle_batch_guarded",
                fallback: "settle_batch",
                touched_keys: 0,
            });
        }
        emit_all(&mut rec);

        assert_eq!(
            rec.events(),
            &[
                WitnessEvent::CandidateFailed {
                    candidate: "settle_batch_guarded",
                    reason: WitnessFailureReason::AdapterOkFailed,
                    touched_keys: 2,
                },
                WitnessEvent::FallbackSucceeded {
                    candidate: "settle_batch_guarded",
                    fallback: "settle_batch",
                    touched_keys: 0,
                },
            ]
        );

        let cloned = rec.clone();
        assert_eq!(cloned.into_events(), rec.events());

        rec.clear();
        assert!(rec.events().is_empty());
    }

    #[test]
    fn witness_runtime_error_display_and_error_trait() {
        let err_adapter = WitnessRuntimeError::new(
            "settle_batch_guarded",
            "settle_batch",
            WitnessFailureReason::AdapterOkFailed,
        );
        assert_eq!(err_adapter.candidate, "settle_batch_guarded");
        assert_eq!(err_adapter.fallback, "settle_batch");
        assert_eq!(err_adapter.reason, WitnessFailureReason::AdapterOkFailed);
        let msg = err_adapter.to_string();
        assert!(msg.contains("vouch_rt: witness and fallback both failed"));
        assert!(msg.contains("settle_batch_guarded"));
        assert!(msg.contains("settle_batch"));
        assert!(msg.contains("AdapterOk failed"));

        let err_witness = WitnessRuntimeError::new(
            "plan_buggy_overdraft",
            "plan_canonical",
            WitnessFailureReason::WitnessRejected,
        );
        let as_dyn: &dyn core::error::Error = &err_witness;
        assert!(as_dyn.to_string().contains("witness rejected"));
        assert_ne!(err_adapter, err_witness);
    }

    #[test]
    fn guarded_fallback_and_double_failure_leave_no_dirty_state() {
        let mut ledger: BTreeMap<u64, Int> = [(1, int(100)), (2, int(50))].into_iter().collect();
        let original = ledger.clone();
        let mut obs = RecordingObserver::new();

        // Simulate DEC-003: candidate leaves dirty writes on a Rejected branch,
        // `AdapterOk` (`equals_base()`) rejects it, write-set is dropped, and fallback succeeds.
        let mut staged = DeltaMap::new(&ledger);
        staged.set(1, int(40));
        staged.set(2, int(110));
        let touched = staged.touched_keys();
        assert!(!staged.equals_base());
        obs.on_event(WitnessEvent::CandidateFailed {
            candidate: "settle_batch_guarded",
            reason: WitnessFailureReason::AdapterOkFailed,
            touched_keys: touched,
        });
        drop(staged);
        assert_eq!(ledger, original);

        let fb_staged = DeltaMap::new(&ledger);
        assert!(fb_staged.equals_base());
        let fb_touched = fb_staged.touched_keys();
        let fb_patch = fb_staged.into_patch();
        fb_patch.apply_to(&mut ledger);
        obs.on_event(WitnessEvent::FallbackSucceeded {
            candidate: "settle_batch_guarded",
            fallback: "settle_batch",
            touched_keys: fb_touched,
        });
        assert_eq!(ledger, original);
        assert_eq!(
            obs.events(),
            &[
                WitnessEvent::CandidateFailed {
                    candidate: "settle_batch_guarded",
                    reason: WitnessFailureReason::AdapterOkFailed,
                    touched_keys: 2,
                },
                WitnessEvent::FallbackSucceeded {
                    candidate: "settle_batch_guarded",
                    fallback: "settle_batch",
                    touched_keys: 0,
                },
            ]
        );

        // Simulate double failure: both candidate and fallback fail witness ->
        // returns `WitnessRuntimeError` and caller ledger stays byte-for-byte unchanged.
        obs.clear();
        let res: Result<(), WitnessRuntimeError> = {
            let mut cand = DeltaMap::new(&ledger);
            cand.set(1, int(0));
            let cand_touched = cand.touched_keys();
            obs.on_event(WitnessEvent::CandidateFailed {
                candidate: "bad_cand",
                reason: WitnessFailureReason::WitnessRejected,
                touched_keys: cand_touched,
            });
            drop(cand);

            let mut fb = DeltaMap::new(&ledger);
            fb.set(2, int(0));
            obs.on_event(WitnessEvent::FallbackFailed {
                candidate: "bad_cand",
                fallback: "bad_fb",
                reason: WitnessFailureReason::WitnessRejected,
            });
            drop(fb);

            Err(WitnessRuntimeError::new(
                "bad_cand",
                "bad_fb",
                WitnessFailureReason::WitnessRejected,
            ))
        };

        assert_eq!(
            res,
            Err(WitnessRuntimeError::new(
                "bad_cand",
                "bad_fb",
                WitnessFailureReason::WitnessRejected,
            ))
        );
        assert_eq!(ledger, original);
        assert_eq!(
            obs.events(),
            &[
                WitnessEvent::CandidateFailed {
                    candidate: "bad_cand",
                    reason: WitnessFailureReason::WitnessRejected,
                    touched_keys: 1,
                },
                WitnessEvent::FallbackFailed {
                    candidate: "bad_cand",
                    fallback: "bad_fb",
                    reason: WitnessFailureReason::WitnessRejected,
                },
            ]
        );
    }
}

#![forbid(unsafe_code)]
#![no_std]
#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case)]

extern crate alloc;

use alloc::vec;
use alloc::vec::Vec;
use vouch_rt::*;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Status {
    Committed,
    Rejected,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChargeOutcome {
    Committed(BTreeMap<u64, vouch_rt::Int>),
    Rejected,
}

fn grant_u64_spec__body(app_pool: u64, max_host: u64, retiring: u64, min_req: u64, pref_req: u64) -> u64 {
    if (retiring > app_pool) {
        0u64
    } else {
        if ((pref_req != 0u64) && (pref_req < min_req)) {
            0u64
        } else {
            let avail: u64 = vouch_rt::u64_checked_sub(app_pool, retiring);
            let cap: u64 = if (max_host < avail) {
                max_host
            } else {
                avail
            };
            if (cap < min_req) {
                0u64
            } else {
                if (pref_req == 0u64) {
                    cap
                } else {
                    if (pref_req < cap) {
                        pref_req
                    } else {
                        cap
                    }
                }
            }
        }
    }
}

pub fn calc_grant_u64(app_pool: u64, max_host: u64, retiring: u64, min_req: u64, pref_req: u64) -> u64 {
    if (retiring > app_pool) {
        return 0u64;
    };
    if ((pref_req != 0u64) && (pref_req < min_req)) {
        return 0u64;
    };
    let avail: u64 = vouch_rt::u64_checked_sub(app_pool, retiring);
    let cap: u64 = if (max_host < avail) {
        max_host
    } else {
        avail
    };
    if (cap < min_req) {
        return 0u64;
    };
    if (pref_req == 0u64) {
        cap
    } else {
        if (pref_req < cap) {
            pref_req
        } else {
            cap
        }
    }
}

fn calc_grant_int__body(app_pool: &vouch_rt::Int, max_host: &vouch_rt::Int, retiring: &vouch_rt::Int, min_req: &vouch_rt::Int, pref_req: &vouch_rt::Int) -> vouch_rt::Int {
    if (((((app_pool < &vouch_rt::int(0)) || (max_host < &vouch_rt::int(0))) || (retiring < &vouch_rt::int(0))) || (min_req < &vouch_rt::int(0))) || (pref_req < &vouch_rt::int(0))) {
        vouch_rt::int(0)
    } else {
        if (retiring > app_pool) {
            vouch_rt::int(0)
        } else {
            if ((pref_req != &vouch_rt::int(0)) && (pref_req < min_req)) {
                vouch_rt::int(0)
            } else {
                let avail: vouch_rt::Int = (app_pool - retiring);
                let cap: vouch_rt::Int = if (max_host < &avail) {
                    (*max_host).clone()
                } else {
                    avail.clone()
                };
                if (&cap < min_req) {
                    vouch_rt::int(0)
                } else {
                    if (pref_req == &vouch_rt::int(0)) {
                        cap.clone()
                    } else {
                        if (pref_req < &cap) {
                            (*pref_req).clone()
                        } else {
                            cap.clone()
                        }
                    }
                }
            }
        }
    }
}

pub fn calc_grant_bigint(app_pool: &vouch_rt::Int, max_host: &vouch_rt::Int, retiring: &vouch_rt::Int, min_req: &vouch_rt::Int, pref_req: &vouch_rt::Int) -> vouch_rt::Int {
    if (((((app_pool < &vouch_rt::int(0)) || (max_host < &vouch_rt::int(0))) || (retiring < &vouch_rt::int(0))) || (min_req < &vouch_rt::int(0))) || (pref_req < &vouch_rt::int(0))) {
        return vouch_rt::int(0);
    };
    if (retiring > app_pool) {
        return vouch_rt::int(0);
    };
    if ((pref_req != &vouch_rt::int(0)) && (pref_req < min_req)) {
        return vouch_rt::int(0);
    };
    let avail: vouch_rt::Int = (app_pool - retiring);
    let cap: vouch_rt::Int = if (max_host < &avail) {
        (*max_host).clone()
    } else {
        avail.clone()
    };
    if (&cap < min_req) {
        return vouch_rt::int(0);
    };
    if (pref_req == &vouch_rt::int(0)) {
        cap.clone()
    } else {
        if (pref_req < &cap) {
            (*pref_req).clone()
        } else {
            cap.clone()
        }
    }
}

pub fn charges_ref_eval(before: &BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int) -> ChargeOutcome {
    if ((svc == 99u64) || (delta <= &vouch_rt::int(0))) {
        return ChargeOutcome::Rejected;
    };
    match vouch_rt::map_get(before, &svc) {
        Some(bal) => {
            let next: vouch_rt::Int = (&bal + delta);
            if (&next > cap) {
                ChargeOutcome::Rejected
            } else {
                let mut after: BTreeMap<u64, vouch_rt::Int> = (*before).clone();
                after.insert(svc, next.clone());
                ChargeOutcome::Committed(after.clone())
            }
        },
        None => ChargeOutcome::Rejected,
    }
}

pub fn apply_charges_witness(before: &BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int, out: &ChargeOutcome) -> bool {
    (out == &charges_ref_eval(before, svc, delta, cap))
}

pub fn apply_charges_safe(accounts: &mut BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int) -> Status {
    if ((svc == 99u64) || (delta <= &vouch_rt::int(0))) {
        return Status::Rejected;
    };
    match vouch_rt::map_get(&*accounts, &svc) {
        Some(bal) => {
            let next: vouch_rt::Int = (&bal + delta);
            if (&next > cap) {
                Status::Rejected
            } else {
                accounts.insert(svc, next.clone());
                Status::Committed
            }
        },
        None => Status::Rejected,
    }
}

fn apply_charges_fast__raw(accounts: &mut vouch_rt::DeltaMap<'_, u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int) -> Status {
    if (svc == 99u64) {
        accounts.set(1u64, (*delta).clone());
        return Status::Rejected;
    };
    if (delta <= &vouch_rt::int(0)) {
        return Status::Rejected;
    };
    match vouch_rt::delta_map_get(&*accounts, &svc) {
        Some(bal) => {
            let next: vouch_rt::Int = (&bal + delta);
            if (&next > cap) {
                Status::Rejected
            } else {
                accounts.set(svc, next.clone());
                Status::Committed
            }
        },
        None => Status::Rejected,
    }
}

fn apply_charges_safe__staged(accounts: &mut vouch_rt::DeltaMap<'_, u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int) -> Status {
    if ((svc == 99u64) || (delta <= &vouch_rt::int(0))) {
        return Status::Rejected;
    };
    match vouch_rt::delta_map_get(&*accounts, &svc) {
        Some(bal) => {
            let next: vouch_rt::Int = (&bal + delta);
            if (&next > cap) {
                Status::Rejected
            } else {
                accounts.set(svc, next.clone());
                Status::Committed
            }
        },
        None => Status::Rejected,
    }
}

pub fn apply_charges_fast_checked<__VouchObs: vouch_rt::WitnessObserver>(accounts: &mut BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int, observer: &mut __VouchObs) -> Result<Status, vouch_rt::WitnessRuntimeError> {
    let __vouch_cand_res: Result<_, (vouch_rt::WitnessFailureReason, usize)> = {
        let mut __vouch_stage_accounts = vouch_rt::DeltaMap::new(&*accounts);
        let __vouch_ret = apply_charges_fast__raw(&mut __vouch_stage_accounts, svc, delta, cap);
        let __vouch_touched: usize = __vouch_stage_accounts.touched_keys();
        let __vouch_via_opt = match __vouch_ret.clone() {
            Status::Committed => Some((ChargeOutcome::Committed(__vouch_stage_accounts.to_btree_map()), (true,))),
            Status::Rejected => {
                if __vouch_stage_accounts.equals_base() {
                    Some((ChargeOutcome::Rejected, (false,)))
                } else {
                    None
                }
            },
            #[allow(unreachable_patterns)]
            _ => None,
        };
        match __vouch_via_opt {
            None => Err((vouch_rt::WitnessFailureReason::AdapterOkFailed, __vouch_touched)),
            Some((__vouch_obs, __vouch_commit_flags)) => {
                if apply_charges_witness(__vouch_stage_accounts.base(), svc, delta, cap, &__vouch_obs) {
                    Ok((__vouch_ret, (__vouch_stage_accounts.into_patch(),), __vouch_commit_flags, __vouch_touched))
                } else {
                    Err((vouch_rt::WitnessFailureReason::WitnessRejected, __vouch_touched))
                }
            }
        }
    };
    match __vouch_cand_res {
        Ok((__vouch_ret, (__vouch_patch_0,), (__vouch_commit_0,), __vouch_touched)) => {
            if __vouch_commit_0 {
                __vouch_patch_0.apply_to(accounts);
            }
            observer.on_event(vouch_rt::WitnessEvent::CandidateAccepted {
                candidate: "apply_charges_fast",
                touched_keys: __vouch_touched,
            });
            return Ok(__vouch_ret);
        }
        Err((__vouch_reason, __vouch_touched)) => {
            observer.on_event(vouch_rt::WitnessEvent::CandidateFailed {
                candidate: "apply_charges_fast",
                reason: __vouch_reason,
                touched_keys: __vouch_touched,
            });
        }
    }
    let __vouch_fb_res: Result<_, vouch_rt::WitnessFailureReason> = {
        let mut __vouch_stage_accounts = vouch_rt::DeltaMap::new(&*accounts);
        let __vouch_ret = apply_charges_safe__staged(&mut __vouch_stage_accounts, svc, delta, cap);
        let __vouch_touched: usize = __vouch_stage_accounts.touched_keys();
        let __vouch_via_opt = match __vouch_ret.clone() {
            Status::Committed => Some((ChargeOutcome::Committed(__vouch_stage_accounts.to_btree_map()), (true,))),
            Status::Rejected => {
                if __vouch_stage_accounts.equals_base() {
                    Some((ChargeOutcome::Rejected, (false,)))
                } else {
                    None
                }
            },
            #[allow(unreachable_patterns)]
            _ => None,
        };
        match __vouch_via_opt {
            None => Err(vouch_rt::WitnessFailureReason::AdapterOkFailed),
            Some((__vouch_obs, __vouch_commit_flags)) => {
                if apply_charges_witness(__vouch_stage_accounts.base(), svc, delta, cap, &__vouch_obs) {
                    Ok((__vouch_ret, (__vouch_stage_accounts.into_patch(),), __vouch_commit_flags, __vouch_touched))
                } else {
                    Err(vouch_rt::WitnessFailureReason::WitnessRejected)
                }
            }
        }
    };
    match __vouch_fb_res {
        Ok((__vouch_ret, (__vouch_patch_0,), (__vouch_commit_0,), __vouch_touched)) => {
            if __vouch_commit_0 {
                __vouch_patch_0.apply_to(accounts);
            }
            observer.on_event(vouch_rt::WitnessEvent::FallbackSucceeded {
                candidate: "apply_charges_fast",
                fallback: "apply_charges_safe",
                touched_keys: __vouch_touched,
            });
            Ok(__vouch_ret)
        }
        Err(__vouch_fb_reason) => {
            observer.on_event(vouch_rt::WitnessEvent::FallbackFailed {
                candidate: "apply_charges_fast",
                fallback: "apply_charges_safe",
                reason: __vouch_fb_reason,
            });
            Err(vouch_rt::WitnessRuntimeError::new("apply_charges_fast", "apply_charges_safe", __vouch_fb_reason))
        }
    }
}

pub fn apply_charges_fast_with_observer<__VouchObs: vouch_rt::WitnessObserver>(accounts: &mut BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int, observer: &mut __VouchObs) -> Status {
    match apply_charges_fast_checked(accounts, svc, delta, cap, observer) {
        Ok(__vouch_ok) => __vouch_ok,
        Err(__vouch_err) => panic!("{__vouch_err}"),
    }
}

pub fn apply_charges_fast(accounts: &mut BTreeMap<u64, vouch_rt::Int>, svc: u64, delta: &vouch_rt::Int, cap: &vouch_rt::Int) -> Status {
    apply_charges_fast_with_observer(accounts, svc, delta, cap, &mut vouch_rt::NoopObserver)
}

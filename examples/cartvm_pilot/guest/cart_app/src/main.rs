#![no_std]
#![no_main]

extern crate alloc;

use core::alloc::{GlobalAlloc, Layout};
use core::arch::{asm, global_asm};
use core::hint::black_box;
use core::panic::PanicInfo;
use core::ptr;

use vouch_gen::{Status, apply_charges_fast_checked, calc_grant_bigint, calc_grant_u64};
use vouch_rt::{
    BTreeMap, Int, RecordingObserver, ToPrimitive, WitnessEvent, WitnessFailureReason, int,
};

pub const ARENA_BYTES: usize = 65536;
pub const PILOT_STATE_MAGIC: u32 = 0x5643_4831; // "VCH1"

pub const CART_APP_WAIT: i32 = 0;
pub const CART_APP_FAIL: i32 = 3;

#[repr(C)]
pub struct CartEvent {
    pub ev_type: u16,
    pub source_svc_id: u16,
    pub target_app_gen: u32,
    pub coalesce_key: u32,
    pub arg0: u32,
    pub arg1: i32,
    pub handle: u32,
    pub payload_len: u16,
    pub flags: u16,
    pub payload: [u8; 64],
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct PilotObserverEvent {
    pub kind: u32,
    pub reason: u32,
    pub touched_keys: u32,
}

#[repr(C, align(16))]
pub struct PilotState {
    pub magic: u32,
    pub scenario: u32,
    pub status: u32,
    pub result_code: u32,
    pub result_val_lo: u32,
    pub result_val_hi: u32,
    pub observer_count: u32,
    pub observer_events: [PilotObserverEvent; 4],
    pub acc1_lo: u32,
    pub acc2_lo: u32,
    pub acc3_lo: u32,
    pub alloc_count: u32,
    pub dealloc_count: u32,
    pub used_bytes: u32,
    pub peak_bytes: u32,
    pub bump_cursor: u32,
    pub arena_cap: u32,
    pub peak_live_bytes: u32,
    pub oom_count: u32,
    pub _pad: [u32; 2],
    pub arena: [u8; ARENA_BYTES],
}

#[repr(C)]
pub struct CartAppEntry {
    pub state_bytes: u32,
    pub on_event: unsafe extern "C" fn(*mut PilotState, *const CartEvent) -> i32,
}

unsafe extern "C" {
    static mut __cart_state: u8;
}

struct ArenaAlloc;

#[global_allocator]
static ALLOC: ArenaAlloc = ArenaAlloc;

#[inline]
unsafe fn state_ptr() -> *mut PilotState {
    (&raw mut __cart_state).cast::<PilotState>()
}

unsafe impl GlobalAlloc for ArenaAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let state = unsafe { state_ptr() };
        let align = layout.align().max(1);
        let size = layout.size();

        let cursor = unsafe { (*state).bump_cursor as usize };
        let aligned = (cursor + (align - 1)) & !(align - 1);
        let Some(new_cursor) = aligned.checked_add(size) else {
            unsafe { (*state).oom_count += 1 };
            return ptr::null_mut();
        };
        if new_cursor > ARENA_BYTES {
            unsafe { (*state).oom_count += 1 };
            return ptr::null_mut();
        }

        unsafe {
            (*state).bump_cursor = new_cursor as u32;
            (*state).alloc_count += 1;
            (*state).used_bytes += size as u32;
            if (*state).used_bytes > (*state).peak_live_bytes {
                (*state).peak_live_bytes = (*state).used_bytes;
            }
            if (*state).bump_cursor > (*state).peak_bytes {
                (*state).peak_bytes = (*state).bump_cursor;
            }
            (&raw mut (*state).arena).cast::<u8>().add(aligned)
        }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        let state = unsafe { state_ptr() };
        let arena_base = unsafe { (&raw mut (*state).arena).cast::<u8>() as usize };
        let size = layout.size();
        unsafe {
            (*state).dealloc_count += 1;
            (*state).used_bytes = (*state).used_bytes.saturating_sub(size as u32);
            let end_addr = (ptr as usize).wrapping_add(size);
            if end_addr == arena_base + ((*state).bump_cursor as usize) {
                (*state).bump_cursor = ((ptr as usize) - arena_base) as u32;
            }
        }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let state = unsafe { state_ptr() };
        let arena_base = unsafe { (&raw mut (*state).arena).cast::<u8>() as usize };
        let old_size = layout.size();
        let end_addr = (ptr as usize).wrapping_add(old_size);
        let cur_top = arena_base + unsafe { (*state).bump_cursor as usize };
        if end_addr == cur_top {
            let offset = (ptr as usize) - arena_base;
            if let Some(new_cursor) = offset.checked_add(new_size)
                && new_cursor <= ARENA_BYTES
            {
                unsafe {
                    (*state).bump_cursor = new_cursor as u32;
                    (*state).alloc_count += 1;
                    if new_size >= old_size {
                        (*state).used_bytes += (new_size - old_size) as u32;
                    } else {
                        (*state).used_bytes = (*state)
                            .used_bytes
                            .saturating_sub((old_size - new_size) as u32);
                    }
                    if (*state).used_bytes > (*state).peak_live_bytes {
                        (*state).peak_live_bytes = (*state).used_bytes;
                    }
                    if (*state).bump_cursor > (*state).peak_bytes {
                        (*state).peak_bytes = (*state).bump_cursor;
                    }
                }
                return ptr;
            }
        }
        let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
            return ptr::null_mut();
        };
        let new_ptr = unsafe { self.alloc(new_layout) };
        if !new_ptr.is_null() {
            unsafe {
                ptr::copy_nonoverlapping(ptr, new_ptr, old_size.min(new_size));
                self.dealloc(ptr, layout);
            }
        }
        new_ptr
    }
}

fn map_reason(r: WitnessFailureReason) -> u32 {
    match r {
        WitnessFailureReason::AdapterOkFailed => 1,
        WitnessFailureReason::WitnessRejected => 2,
    }
}

fn encode_observer_event(event: &WitnessEvent) -> PilotObserverEvent {
    match *event {
        WitnessEvent::CandidateAccepted { touched_keys, .. } => PilotObserverEvent {
            kind: 1,
            reason: 0,
            touched_keys: touched_keys as u32,
        },
        WitnessEvent::CandidateFailed {
            reason,
            touched_keys,
            ..
        } => PilotObserverEvent {
            kind: 2,
            reason: map_reason(reason),
            touched_keys: touched_keys as u32,
        },
        WitnessEvent::FallbackSucceeded { touched_keys, .. } => PilotObserverEvent {
            kind: 3,
            reason: 0,
            touched_keys: touched_keys as u32,
        },
        WitnessEvent::FallbackFailed { reason, .. } => PilotObserverEvent {
            kind: 4,
            reason: map_reason(reason),
            touched_keys: 0,
        },
    }
}

#[inline]
fn reset_state_for_event(state: *mut PilotState, scenario: u32) {
    unsafe {
        (*state).magic = PILOT_STATE_MAGIC;
        (*state).scenario = scenario;
        (*state).status = 0;
        (*state).result_code = 0;
        (*state).result_val_lo = 0;
        (*state).result_val_hi = 0;
        (*state).observer_count = 0;
        (*state).observer_events = [PilotObserverEvent {
            kind: 0,
            reason: 0,
            touched_keys: 0,
        }; 4];
        (*state).acc1_lo = 0;
        (*state).acc2_lo = 0;
        (*state).acc3_lo = 0;
        (*state).alloc_count = 0;
        (*state).dealloc_count = 0;
        (*state).used_bytes = 0;
        (*state).peak_bytes = 0;
        (*state).bump_cursor = 0;
        (*state).arena_cap = ARENA_BYTES as u32;
        (*state).peak_live_bytes = 0;
        (*state).oom_count = 0;
    }
}

fn run_tier_c(state: *mut PilotState, svc: u64) -> i32 {
    let mut accounts: BTreeMap<u64, Int> = BTreeMap::new();
    accounts.insert(black_box(1), int(black_box(1024)));
    accounts.insert(black_box(2), int(black_box(512)));
    accounts.insert(black_box(3), int(black_box(256)));

    let delta = int(black_box(128));
    let cap = int(black_box(2048));
    let mut obs = RecordingObserver::new();
    let res = apply_charges_fast_checked(
        black_box(&mut accounts),
        black_box(svc),
        black_box(&delta),
        black_box(&cap),
        &mut obs,
    );

    let acc1 = accounts.get(&1).and_then(ToPrimitive::to_u32).unwrap_or(0);
    let acc2 = accounts.get(&2).and_then(ToPrimitive::to_u32).unwrap_or(0);
    let acc3 = accounts.get(&3).and_then(ToPrimitive::to_u32).unwrap_or(0);
    let events = obs.events();
    let obs_count = events.len().min(4);

    unsafe {
        (*state).acc1_lo = acc1;
        (*state).acc2_lo = acc2;
        (*state).acc3_lo = acc3;
        (*state).observer_count = obs_count as u32;
        for (idx, ev) in events.iter().take(4).enumerate() {
            (*state).observer_events[idx] = encode_observer_event(ev);
        }
    }

    match res {
        Ok(Status::Committed) => {
            unsafe {
                (*state).result_code = 1;
                (*state).result_val_lo = acc1;
            }
            CART_APP_WAIT
        }
        Ok(Status::Rejected) => {
            unsafe {
                (*state).result_code = 2;
                (*state).result_val_lo = acc1;
            }
            CART_APP_WAIT
        }
        Err(_) => {
            unsafe {
                (*state).status = 2;
            }
            CART_APP_FAIL
        }
    }
}

/// Entrypoint called from `_start` with `a0 = __cart_state` and `a1 = ev`.
///
/// # Safety
/// `state` and `ev` must either be null or point to valid, aligned `PilotState`
/// and `CartEvent` allocations inside the guest RW segment for the call duration.
pub unsafe extern "C" fn pilot_on_event(state: *mut PilotState, ev: *const CartEvent) -> i32 {
    if state.is_null() || ev.is_null() {
        return CART_APP_FAIL;
    }
    let scenario = unsafe { (*ev).arg0 };
    reset_state_for_event(state, scenario);

    match scenario {
        1 => {
            let grant = calc_grant_u64(
                black_box(4096),
                black_box(2048),
                black_box(512),
                black_box(1024),
                black_box(0),
            );
            unsafe {
                (*state).result_code = 0;
                (*state).result_val_lo = grant as u32;
                (*state).result_val_hi = (grant >> 32) as u32;
            }
            CART_APP_WAIT
        }
        2 => {
            let app_pool = int(black_box(4096));
            let max_host = int(black_box(2048));
            let retiring = int(black_box(512));
            let min_req = int(black_box(1024));
            let pref_req = int(black_box(0));
            let grant = calc_grant_bigint(
                black_box(&app_pool),
                black_box(&max_host),
                black_box(&retiring),
                black_box(&min_req),
                black_box(&pref_req),
            );
            let grant_u64 = grant.to_u64().unwrap_or(0);
            unsafe {
                (*state).result_code = 0;
                (*state).result_val_lo = grant_u64 as u32;
                (*state).result_val_hi = (grant_u64 >> 32) as u32;
            }
            CART_APP_WAIT
        }
        3 => run_tier_c(state, 1),
        4 => run_tier_c(state, 99),
        _ => {
            unsafe {
                (*state).status = 1;
            }
            CART_APP_FAIL
        }
    }
}

#[unsafe(no_mangle)]
#[unsafe(link_section = ".rodata.app_entry")]
pub static APP_VOUCH_PILOT: CartAppEntry = CartAppEntry {
    state_bytes: core::mem::size_of::<PilotState>() as u32,
    on_event: pilot_on_event,
};

global_asm!(
    ".section .text.start, \"ax\", @progbits",
    ".globl _start",
    ".type _start, @function",
    "_start:",
    "    mv      a1, a0",
    "    lui     t1, %hi(APP_VOUCH_PILOT)",
    "    lw      t1, %lo(APP_VOUCH_PILOT)(t1)",
    "    lui     a0, %hi(__cart_state)",
    "    addi    a0, a0, %lo(__cart_state)",
    "    bnez    t1, 1f",
    "    mv      a0, zero",
    "1:",
    "    lui     t0, %hi(APP_VOUCH_PILOT + 4)",
    "    lw      t0, %lo(APP_VOUCH_PILOT + 4)(t0)",
    "    jalr    t0",
    "    li      a7, 0",
    "    ecall",
    "    ebreak",
    ".size _start, . - _start",
);

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    unsafe {
        asm!("ebreak", options(nomem, nostack, noreturn));
    }
}

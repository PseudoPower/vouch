#![forbid(unsafe_code)]
#![no_std]

//! Minimal zero-`unsafe` runtime for Rust code generated from Vouch VIR.
//!
//! All arithmetic and container helpers preserve VCL semantics:
//! - `Int` is arbitrary-precision `num_bigint::BigInt` with division and
//!   remainder truncating toward zero (`a = q * b + r`, panicking on zero divisor).
//!   and `i128` via `num_bigint::BigInt` and checked arithmetic (`u64`, `u32`,
//!   `u8`, `i64`, `i128`), read-only `Bytes` slices, and `BTreeMap` exclusively for
//!   deterministic canonical key ordering.

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod delta;
pub mod witness;

pub use alloc::collections::BTreeMap;
use alloc::vec::Vec;
pub use delta::{
    CowPatch, CowStage, DeltaMap, DeltaPatch, delta_map_contains, delta_map_entries, delta_map_get,
    delta_map_insert, delta_map_is_empty, delta_map_keys, delta_map_len, delta_map_map_values,
    delta_map_remove, delta_map_to_btree, delta_map_values,
};
pub use num_bigint::BigInt as Int;
pub use num_traits::{Signed, ToPrimitive, Zero};
pub use witness::{
    NoopObserver, RecordingObserver, WitnessEvent, WitnessFailureReason, WitnessObserver,
    WitnessRuntimeError,
};

// ---------------------------------------------------------------------------
// Arbitrary-precision integer helpers (matching VCL semantics)
// ---------------------------------------------------------------------------

/// Construct an arbitrary-precision `Int` from an `i64`.
#[inline]
pub fn int(n: i64) -> Int {
    Int::from(n)
}

/// Parse a decimal string literal into an arbitrary-precision `Int`.
///
/// Panics if `s` is not a valid decimal integer literal.
pub fn int_from_str(s: &str) -> Int {
    s.parse::<Int>()
        .unwrap_or_else(|err| panic!("vouch_rt: invalid integer literal '{s}': {err}"))
}

/// Integer division truncating toward zero, matching VCL (`a = q * b + r`).
///
/// Panics with `"vouch_rt: integer division by zero"` if `b == 0`.
pub fn int_div(a: &Int, b: &Int) -> Int {
    if b.is_zero() {
        panic!("vouch_rt: integer division by zero");
    }
    a / b
}

/// Integer remainder matching truncated-toward-zero division (`a = q * b + r`).
///
/// Panics with `"vouch_rt: integer remainder by zero"` if `b == 0`.
pub fn int_rem(a: &Int, b: &Int) -> Int {
    if b.is_zero() {
        panic!("vouch_rt: integer remainder by zero");
    }
    a % b
}

// ---------------------------------------------------------------------------
// Checked `u64` arithmetic (never wraps silently)
// ---------------------------------------------------------------------------

#[inline]
pub fn u64_checked_add(a: u64, b: u64) -> u64 {
    a.checked_add(b).expect("vouch_rt: u64 addition overflow")
}

#[inline]
pub fn u64_checked_sub(a: u64, b: u64) -> u64 {
    a.checked_sub(b)
        .expect("vouch_rt: u64 subtraction underflow")
}

#[inline]
pub fn u64_checked_mul(a: u64, b: u64) -> u64 {
    a.checked_mul(b)
        .expect("vouch_rt: u64 multiplication overflow")
}

#[inline]
pub fn u64_checked_div(a: u64, b: u64) -> u64 {
    a.checked_div(b).expect("vouch_rt: u64 division by zero")
}

#[inline]
pub fn u64_checked_rem(a: u64, b: u64) -> u64 {
    a.checked_rem(b).expect("vouch_rt: u64 remainder by zero")
}

// ---------------------------------------------------------------------------
// Checked `u32` arithmetic (never wraps silently)
// ---------------------------------------------------------------------------

#[inline]
pub fn u32_checked_add(a: u32, b: u32) -> u32 {
    a.checked_add(b).expect("vouch_rt: u32 addition overflow")
}

#[inline]
pub fn u32_checked_sub(a: u32, b: u32) -> u32 {
    a.checked_sub(b)
        .expect("vouch_rt: u32 subtraction underflow")
}

#[inline]
pub fn u32_checked_mul(a: u32, b: u32) -> u32 {
    a.checked_mul(b)
        .expect("vouch_rt: u32 multiplication overflow")
}

#[inline]
pub fn u32_checked_div(a: u32, b: u32) -> u32 {
    a.checked_div(b).expect("vouch_rt: u32 division by zero")
}

#[inline]
pub fn u32_checked_rem(a: u32, b: u32) -> u32 {
    a.checked_rem(b).expect("vouch_rt: u32 remainder by zero")
}

// ---------------------------------------------------------------------------
// Checked `u8` arithmetic (never wraps silently)
// ---------------------------------------------------------------------------

#[inline]
pub fn u8_checked_add(a: u8, b: u8) -> u8 {
    a.checked_add(b).expect("vouch_rt: u8 addition overflow")
}

#[inline]
pub fn u8_checked_sub(a: u8, b: u8) -> u8 {
    a.checked_sub(b)
        .expect("vouch_rt: u8 subtraction underflow")
}

#[inline]
pub fn u8_checked_mul(a: u8, b: u8) -> u8 {
    a.checked_mul(b)
        .expect("vouch_rt: u8 multiplication overflow")
}

#[inline]
pub fn u8_checked_div(a: u8, b: u8) -> u8 {
    a.checked_div(b).expect("vouch_rt: u8 division by zero")
}

#[inline]
pub fn u8_checked_rem(a: u8, b: u8) -> u8 {
    a.checked_rem(b).expect("vouch_rt: u8 remainder by zero")
}

// ---------------------------------------------------------------------------
// Explicit widening and checked-narrowing integer casts
// ---------------------------------------------------------------------------

#[inline]
pub fn u8_to_u32(x: u8) -> u32 {
    u32::from(x)
}

#[inline]
pub fn u8_to_u64(x: u8) -> u64 {
    u64::from(x)
}

#[inline]
pub fn u8_to_i64(x: u8) -> i64 {
    i64::from(x)
}

#[inline]
pub fn u8_to_int(x: u8) -> Int {
    Int::from(x)
}

#[inline]
pub fn u32_to_u64(x: u32) -> u64 {
    u64::from(x)
}

#[inline]
pub fn u32_to_i64(x: u32) -> i64 {
    i64::from(x)
}

#[inline]
pub fn u32_to_int(x: u32) -> Int {
    Int::from(x)
}

#[inline]
pub fn u64_to_int(x: u64) -> Int {
    Int::from(x)
}

#[inline]
pub fn i64_to_int(x: i64) -> Int {
    Int::from(x)
}

#[inline]
pub fn int_try_to_i64(x: &Int) -> Option<i64> {
    x.to_i64()
}

#[inline]
pub fn int_try_to_u64(x: &Int) -> Option<u64> {
    x.to_u64()
}

#[inline]
pub fn int_try_to_u32(x: &Int) -> Option<u32> {
    x.to_u32()
}

#[inline]
pub fn int_try_to_u8(x: &Int) -> Option<u8> {
    x.to_u8()
}

#[inline]
pub fn i64_try_to_u64(x: i64) -> Option<u64> {
    u64::try_from(x).ok()
}

#[inline]
pub fn i64_try_to_u32(x: i64) -> Option<u32> {
    u32::try_from(x).ok()
}

#[inline]
pub fn i64_try_to_u8(x: i64) -> Option<u8> {
    u8::try_from(x).ok()
}

#[inline]
pub fn u64_try_to_i64(x: u64) -> Option<i64> {
    i64::try_from(x).ok()
}

#[inline]
pub fn u64_try_to_u32(x: u64) -> Option<u32> {
    u32::try_from(x).ok()
}

#[inline]
pub fn u64_try_to_u8(x: u64) -> Option<u8> {
    u8::try_from(x).ok()
}

#[inline]
pub fn u32_try_to_u8(x: u32) -> Option<u8> {
    u8::try_from(x).ok()
}

// ---------------------------------------------------------------------------
// Reserved checked `i64` arithmetic (matching `VirIntRepr::CheckedI64`)
// ---------------------------------------------------------------------------

#[inline]
pub fn i64_checked_add(a: i64, b: i64) -> i64 {
    a.checked_add(b).expect("vouch_rt: i64 addition overflow")
}

#[inline]
pub fn i64_checked_sub(a: i64, b: i64) -> i64 {
    a.checked_sub(b)
        .expect("vouch_rt: i64 subtraction overflow")
}

#[inline]
pub fn i64_checked_mul(a: i64, b: i64) -> i64 {
    a.checked_mul(b)
        .expect("vouch_rt: i64 multiplication overflow")
}

#[inline]
pub fn i64_checked_div(a: i64, b: i64) -> i64 {
    if b == 0 {
        panic!("vouch_rt: i64 division by zero");
    }
    a.checked_div(b).expect("vouch_rt: i64 division overflow")
}

#[inline]
pub fn i64_checked_rem(a: i64, b: i64) -> i64 {
    if b == 0 {
        panic!("vouch_rt: i64 remainder by zero");
    }
    a.checked_rem(b).expect("vouch_rt: i64 remainder overflow")
}

#[inline]
pub fn i64_checked_neg(a: i64) -> i64 {
    a.checked_neg().expect("vouch_rt: i64 negation overflow")
}

// ---------------------------------------------------------------------------
// Reserved checked `i128` arithmetic (matching `VirIntRepr::CheckedI128`)
// ---------------------------------------------------------------------------

#[inline]
pub fn i128_checked_add(a: i128, b: i128) -> i128 {
    a.checked_add(b).expect("vouch_rt: i128 addition overflow")
}

#[inline]
pub fn i128_checked_sub(a: i128, b: i128) -> i128 {
    a.checked_sub(b)
        .expect("vouch_rt: i128 subtraction overflow")
}

#[inline]
pub fn i128_checked_mul(a: i128, b: i128) -> i128 {
    a.checked_mul(b)
        .expect("vouch_rt: i128 multiplication overflow")
}

#[inline]
pub fn i128_checked_div(a: i128, b: i128) -> i128 {
    if b == 0 {
        panic!("vouch_rt: i128 division by zero");
    }
    a.checked_div(b).expect("vouch_rt: i128 division overflow")
}

#[inline]
pub fn i128_checked_rem(a: i128, b: i128) -> i128 {
    if b == 0 {
        panic!("vouch_rt: i128 remainder by zero");
    }
    a.checked_rem(b).expect("vouch_rt: i128 remainder overflow")
}

#[inline]
pub fn i128_checked_neg(a: i128) -> i128 {
    a.checked_neg().expect("vouch_rt: i128 negation overflow")
}

// ---------------------------------------------------------------------------
// Deterministic list helpers
// ---------------------------------------------------------------------------

#[inline]
pub fn list_len<T>(xs: &[T]) -> Int {
    Int::from(xs.len())
}

#[inline]
pub fn list_is_empty<T>(xs: &[T]) -> bool {
    xs.is_empty()
}

/// Safe list indexing with `Int` index; returns `None` if `idx < 0` or `idx >= xs.len()`.
pub fn list_get<T: Clone>(xs: &[T], idx: &Int) -> Option<T> {
    if idx.is_negative() {
        return None;
    }
    idx.to_usize().and_then(|i| xs.get(i).cloned())
}

#[inline]
pub fn list_contains<T: PartialEq>(xs: &[T], elem: &T) -> bool {
    xs.contains(elem)
}

pub fn list_concat<T: Clone>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len().saturating_add(b.len()));
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Pure value-producing push; in-place updates emit `Vec::push` directly.
pub fn list_push<T: Clone>(xs: &[T], elem: T) -> Vec<T> {
    let mut out = Vec::with_capacity(xs.len().saturating_add(1));
    out.extend_from_slice(xs);
    out.push(elem);
    out
}

pub fn list_sum_int(xs: &[Int]) -> Int {
    xs.iter().fold(Int::zero(), |acc, x| acc + x)
}

pub fn list_map<T, U, F: FnMut(&T) -> U>(xs: &[T], f: F) -> Vec<U> {
    xs.iter().map(f).collect()
}

pub fn list_filter<T: Clone, F: FnMut(&T) -> bool>(xs: &[T], mut f: F) -> Vec<T> {
    xs.iter().filter(|x| f(x)).cloned().collect()
}

pub fn list_fold<T, A, F: FnMut(A, &T) -> A>(xs: &[T], init: A, f: F) -> A {
    xs.iter().fold(init, f)
}

// ---------------------------------------------------------------------------
// Read-only immutable byte slice (`Bytes`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Bytes(pub Vec<u8>);

impl Bytes {
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.0
    }
}

#[inline]
pub fn bytes_empty() -> Bytes {
    Bytes(Vec::new())
}

#[inline]
pub fn bytes_from_slice(xs: &[u8]) -> Bytes {
    Bytes(xs.to_vec())
}

#[inline]
pub fn bytes_from_list(xs: &[u8]) -> Bytes {
    Bytes(xs.to_vec())
}

#[inline]
pub fn bytes_len(b: &Bytes) -> Int {
    Int::from(b.0.len())
}

#[inline]
pub fn bytes_is_empty(b: &Bytes) -> bool {
    b.0.is_empty()
}

/// Safe byte indexing with `Int` index; returns `None` if `idx < 0` or `idx >= b.len()`.
pub fn bytes_get(b: &Bytes, idx: &Int) -> Option<u8> {
    if idx.is_negative() {
        return None;
    }
    idx.to_usize().and_then(|i| b.0.get(i).copied())
}

/// Safe half-open byte slice `[start, end)`; returns `None` if bounds are invalid.
pub fn bytes_slice(b: &Bytes, start: &Int, end: &Int) -> Option<Bytes> {
    if start.is_negative() || end < start {
        return None;
    }
    let s = start.to_usize()?;
    let e = end.to_usize()?;
    b.0.get(s..e).map(|slice| Bytes(slice.to_vec()))
}

#[inline]
pub fn bytes_to_list(b: &Bytes) -> Vec<u8> {
    b.0.clone()
}

#[inline]
pub fn bytes_eq(a: &Bytes, b: &Bytes) -> bool {
    a.0 == b.0
}

// ---------------------------------------------------------------------------
// Deterministic map helpers (`BTreeMap` only, zero `HashMap`)
// ---------------------------------------------------------------------------

#[inline]
pub fn map_len<K, V>(m: &BTreeMap<K, V>) -> Int {
    Int::from(m.len())
}

#[inline]
pub fn map_is_empty<K, V>(m: &BTreeMap<K, V>) -> bool {
    m.is_empty()
}

#[inline]
pub fn map_contains<K: Ord, V>(m: &BTreeMap<K, V>, k: &K) -> bool {
    m.contains_key(k)
}

#[inline]
pub fn map_get<K: Ord, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> Option<V> {
    m.get(k).cloned()
}

pub fn map_insert<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: K, v: V) -> BTreeMap<K, V> {
    let mut out = m.clone();
    out.insert(k, v);
    out
}

pub fn map_remove<K: Ord + Clone, V: Clone>(m: &BTreeMap<K, V>, k: &K) -> BTreeMap<K, V> {
    let mut out = m.clone();
    out.remove(k);
    out
}

pub fn map_keys<K: Clone, V>(m: &BTreeMap<K, V>) -> Vec<K> {
    m.keys().cloned().collect()
}

pub fn map_values<K, V: Clone>(m: &BTreeMap<K, V>) -> Vec<V> {
    m.values().cloned().collect()
}

pub fn map_map_values<K: Ord + Clone, V, U, F: FnMut(&K, &V) -> U>(
    m: &BTreeMap<K, V>,
    mut f: F,
) -> BTreeMap<K, U> {
    m.iter().map(|(k, v)| (k.clone(), f(k, v))).collect()
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    #[test]
    fn int_literals_and_truncating_div_rem() {
        let huge = int_from_str("3402823669209384634633746074317682114560000000000001");
        assert!(huge > int(i64::MAX));
        assert_eq!(int_from_str("-42"), int(-42));

        // Verify truncating-toward-zero semantics matching VCL: a == q * b + r
        for (a, b, q, r) in [
            (7, 2, 3, 1),
            (-7, 2, -3, -1),
            (7, -2, -3, 1),
            (-7, -2, 3, -1),
            (0, 5, 0, 0),
        ] {
            let ai = int(a);
            let bi = int(b);
            let qi = int_div(&ai, &bi);
            let ri = int_rem(&ai, &bi);
            assert_eq!(qi, int(q));
            assert_eq!(ri, int(r));
            assert_eq!(&qi * &bi + &ri, ai);
        }
    }

    #[test]
    #[should_panic(expected = "vouch_rt: integer division by zero")]
    fn int_div_by_zero_panics() {
        let _ = int_div(&int(1), &int(0));
    }

    #[test]
    #[should_panic(expected = "vouch_rt: integer remainder by zero")]
    fn int_rem_by_zero_panics() {
        let _ = int_rem(&int(1), &int(0));
    }

    #[test]
    #[should_panic(expected = "vouch_rt: invalid integer literal")]
    fn int_from_str_invalid_panics() {
        let _ = int_from_str("12abc");
    }

    #[test]
    fn checked_u64_happy_and_panics() {
        assert_eq!(u64_checked_add(10, 20), 30);
        assert_eq!(u64_checked_sub(20, 10), 10);
        assert_eq!(u64_checked_mul(6, 7), 42);
        assert_eq!(u64_checked_div(42, 6), 7);
        assert_eq!(u64_checked_rem(43, 6), 1);

        assert!(std::panic::catch_unwind(|| u64_checked_add(u64::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u64_checked_sub(0, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u64_checked_mul(u64::MAX, 2)).is_err());
        assert!(std::panic::catch_unwind(|| u64_checked_div(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| u64_checked_rem(1, 0)).is_err());
    }

    #[test]
    fn checked_i64_and_i128_happy_and_panics() {
        assert_eq!(i64_checked_add(-5, 8), 3);
        assert_eq!(i64_checked_sub(5, 8), -3);
        assert_eq!(i64_checked_mul(-6, 7), -42);
        assert_eq!(i64_checked_div(-7, 2), -3);
        assert_eq!(i64_checked_rem(-7, 2), -1);
        assert_eq!(i64_checked_neg(-7), 7);

        assert!(std::panic::catch_unwind(|| i64_checked_add(i64::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_sub(i64::MIN, 1)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_mul(i64::MAX, 2)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_div(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_div(i64::MIN, -1)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_rem(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_rem(i64::MIN, -1)).is_err());
        assert!(std::panic::catch_unwind(|| i64_checked_neg(i64::MIN)).is_err());

        assert_eq!(i128_checked_add(-5, 8), 3);
        assert_eq!(i128_checked_sub(5, 8), -3);
        assert_eq!(i128_checked_mul(-6, 7), -42);
        assert_eq!(i128_checked_div(-7, 2), -3);
        assert_eq!(i128_checked_rem(-7, 2), -1);
        assert_eq!(i128_checked_neg(-7), 7);

        assert!(std::panic::catch_unwind(|| i128_checked_add(i128::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_sub(i128::MIN, 1)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_mul(i128::MAX, 2)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_div(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_div(i128::MIN, -1)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_rem(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_rem(i128::MIN, -1)).is_err());
        assert!(std::panic::catch_unwind(|| i128_checked_neg(i128::MIN)).is_err());
    }

    #[test]
    fn list_helpers() {
        let xs = vec![int(10), int(20), int(30)];
        assert_eq!(list_len(&xs), int(3));
        assert!(!list_is_empty(&xs));
        assert!(list_is_empty::<Int>(&[]));
        assert_eq!(list_get(&xs, &int(-1)), None);
        assert_eq!(list_get(&xs, &int(0)), Some(int(10)));
        assert_eq!(list_get(&xs, &int(2)), Some(int(30)));
        assert_eq!(list_get(&xs, &int(3)), None);
        assert_eq!(
            list_get(&xs, &int_from_str("99999999999999999999999999999999999999")),
            None
        );
        assert!(list_contains(&xs, &int(20)));
        assert!(!list_contains(&xs, &int(99)));
        assert_eq!(
            list_concat(&xs, &[int(40)]),
            vec![int(10), int(20), int(30), int(40)]
        );
        assert_eq!(
            list_push(&xs, int(40)),
            vec![int(10), int(20), int(30), int(40)]
        );
        assert_eq!(list_sum_int(&xs), int(60));
        assert_eq!(
            list_map(&xs, |x| x + int(1)),
            vec![int(11), int(21), int(31)]
        );
        assert_eq!(list_filter(&xs, |x| *x >= int(20)), vec![int(20), int(30)]);
        assert_eq!(list_fold(&xs, int(1), |acc, x| acc + x), int(61));
    }

    #[test]
    fn map_helpers_deterministic_order() {
        let mut m = BTreeMap::new();
        m.insert(3u64, int(30));
        m.insert(1u64, int(10));
        m.insert(2u64, int(20));

        assert_eq!(map_len(&m), int(3));
        assert!(!map_is_empty(&m));
        assert!(map_is_empty(&BTreeMap::<u64, Int>::new()));
        assert!(map_contains(&m, &2));
        assert!(!map_contains(&m, &4));
        assert_eq!(map_get(&m, &2), Some(int(20)));
        assert_eq!(map_get(&m, &4), None);

        let m2 = map_insert(&m, 4, int(40));
        assert_eq!(map_get(&m2, &4), Some(int(40)));
        assert_eq!(map_get(&m, &4), None);

        let m3 = map_remove(&m2, &2);
        assert_eq!(map_keys(&m3), vec![1, 3, 4]);
        assert_eq!(map_values(&m3), vec![int(10), int(30), int(40)]);

        let m4 = map_map_values(&m, |k, v| v + int(*k as i64));
        assert_eq!(map_values(&m4), vec![int(11), int(22), int(33)]);
    }

    #[test]
    fn checked_u32_u8_casts_and_bytes_helpers() {
        assert_eq!(u32_checked_add(10, 20), 30);
        assert_eq!(u32_checked_sub(20, 10), 10);
        assert_eq!(u32_checked_mul(6, 7), 42);
        assert_eq!(u32_checked_div(20, 3), 6);
        assert_eq!(u32_checked_rem(20, 3), 2);
        assert!(std::panic::catch_unwind(|| u32_checked_add(u32::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u32_checked_sub(0, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u32_checked_mul(u32::MAX, 2)).is_err());
        assert!(std::panic::catch_unwind(|| u32_checked_div(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| u32_checked_rem(1, 0)).is_err());

        assert_eq!(u8_checked_add(200, 55), 255);
        assert_eq!(u8_checked_sub(10, 10), 0);
        assert_eq!(u8_checked_mul(15, 17), 255);
        assert_eq!(u8_checked_div(20, 3), 6);
        assert_eq!(u8_checked_rem(20, 3), 2);
        assert!(std::panic::catch_unwind(|| u8_checked_add(255, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u8_checked_sub(0, 1)).is_err());
        assert!(std::panic::catch_unwind(|| u8_checked_mul(16, 16)).is_err());
        assert!(std::panic::catch_unwind(|| u8_checked_div(1, 0)).is_err());
        assert!(std::panic::catch_unwind(|| u8_checked_rem(1, 0)).is_err());

        assert_eq!(u8_to_u32(255), 255u32);
        assert_eq!(u8_to_u64(255), 255u64);
        assert_eq!(u8_to_i64(255), 255i64);
        assert_eq!(u8_to_int(255), int(255));
        assert_eq!(u32_to_u64(u32::MAX), u64::from(u32::MAX));
        assert_eq!(u32_to_i64(u32::MAX), i64::from(u32::MAX));
        assert_eq!(u32_to_int(u32::MAX), int(i64::from(u32::MAX)));
        assert_eq!(u64_to_int(u64::MAX), int_from_str("18446744073709551615"));
        assert_eq!(i64_to_int(i64::MIN), int(i64::MIN));

        assert_eq!(int_try_to_i64(&int(i64::MIN)), Some(i64::MIN));
        assert_eq!(int_try_to_i64(&int_from_str("9223372036854775808")), None);
        assert_eq!(int_try_to_u64(&int(0)), Some(0));
        assert_eq!(int_try_to_u64(&int(-1)), None);
        assert_eq!(int_try_to_u32(&int(4_294_967_295)), Some(u32::MAX));
        assert_eq!(int_try_to_u32(&int(4_294_967_296)), None);
        assert_eq!(int_try_to_u8(&int(255)), Some(255));
        assert_eq!(int_try_to_u8(&int(256)), None);
        assert_eq!(i64_try_to_u64(-1), None);
        assert_eq!(i64_try_to_u64(42), Some(42));
        assert_eq!(i64_try_to_u32(i64::from(u32::MAX) + 1), None);
        assert_eq!(i64_try_to_u8(255), Some(255));
        assert_eq!(i64_try_to_u8(-1), None);
        assert_eq!(u64_try_to_i64(u64::MAX), None);
        assert_eq!(u64_try_to_i64(i64::MAX as u64), Some(i64::MAX));
        assert_eq!(u64_try_to_u32(u64::from(u32::MAX) + 1), None);
        assert_eq!(u64_try_to_u8(256), None);
        assert_eq!(u32_try_to_u8(255), Some(255));
        assert_eq!(u32_try_to_u8(256), None);

        let empty = bytes_empty();
        assert_eq!(bytes_len(&empty), int(0));
        assert!(bytes_is_empty(&empty));
        assert_eq!(bytes_slice(&empty, &int(0), &int(0)), Some(bytes_empty()));
        assert_eq!(bytes_get(&empty, &int(0)), None);

        let bs = bytes_from_slice(&[10, 20, 30]);
        assert_eq!(bytes_len(&bs), int(3));
        assert!(!bytes_is_empty(&bs));
        assert_eq!(bytes_get(&bs, &int(-1)), None);
        assert_eq!(bytes_get(&bs, &int(1)), Some(20));
        assert_eq!(bytes_get(&bs, &int(3)), None);
        assert_eq!(
            bytes_slice(&bs, &int(1), &int(3)),
            Some(bytes_from_list(&[20, 30]))
        );
        assert_eq!(bytes_slice(&bs, &int(2), &int(1)), None);
        assert_eq!(bytes_slice(&bs, &int(0), &int(4)), None);
        assert_eq!(bytes_to_list(&bs), vec![10, 20, 30]);
        assert!(bytes_eq(&bs, &bytes_from_list(&[10, 20, 30])));
        assert!(!bytes_eq(&bs, &empty));
    }
}

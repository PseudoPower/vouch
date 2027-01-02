//! Incremental isolation containers (`DeltaMap` and `CowStage`) for Vouch
//! `@verify` runtime wrappers.
//!
//! These types allow a candidate function to execute against an immutable
//! borrow `&'a Base` while staging all mutations into a compact overlay. If
//! `AdapterOk` or the `witness` rejects the candidate, the staged write-set is
//! simply dropped and the caller's original state was never mutably borrowed.

use alloc::collections::BTreeMap;
use alloc::collections::btree_map::Iter as BTreeMapIter;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::iter::Peekable;

use num_traits::Zero;

use crate::Int;

// ---------------------------------------------------------------------------
// `DeltaMap` and `DeltaPatch`
// ---------------------------------------------------------------------------

/// Overlay-backed mutable view over an immutable `&'a BTreeMap<K, V>`.
///
/// - Opening (`DeltaMap::new`) is strictly $O(1)$ and never clones `base`.
/// - Point reads/writes (`get`, `contains_key`, `set`, `remove`) are
///   $O(\log M + \log N)$, where $M$ is the number of touched keys and
///   $N = \text{base.len()}$.
/// - `len`, `is_empty`, `equals_base`, and `DeltaPatch::apply_to` are strictly
///   $O(M \log N)$ and never clone or scan `base`.
/// - Ordered traversals (`keys`, `values`, `iter_merged`, `to_btree_map`,
///   `map_values`) merge `base` and `overlay` in canonical ascending key order.
#[derive(Debug, Clone)]
pub struct DeltaMap<'a, K, V> {
    base: &'a BTreeMap<K, V>,
    overlay: BTreeMap<K, Option<V>>,
}

/// Detached write-set produced by [`DeltaMap::into_patch`].
///
/// Consuming `DeltaMap` releases its `&'a BTreeMap<K, V>` borrow so the caller
/// can subsequently apply the validated changes via [`DeltaPatch::apply_to`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeltaPatch<K, V> {
    overlay: BTreeMap<K, Option<V>>,
}

impl<K, V> Default for DeltaPatch<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            overlay: BTreeMap::new(),
        }
    }
}

/// Canonical ascending-key two-pointer merge iterator over `base` and `overlay`.
struct MergedIter<'b, K, V> {
    base_iter: Peekable<BTreeMapIter<'b, K, V>>,
    overlay_iter: Peekable<BTreeMapIter<'b, K, Option<V>>>,
}

impl<'b, K: Ord, V> Iterator for MergedIter<'b, K, V> {
    type Item = (&'b K, &'b V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match (self.base_iter.peek(), self.overlay_iter.peek()) {
                (Some(&(bk, bv)), Some(&(ok, ov))) => match bk.cmp(ok) {
                    Ordering::Less => {
                        self.base_iter.next();
                        return Some((bk, bv));
                    }
                    Ordering::Greater => {
                        self.overlay_iter.next();
                        if let Some(v) = ov {
                            return Some((ok, v));
                        }
                    }
                    Ordering::Equal => {
                        self.base_iter.next();
                        self.overlay_iter.next();
                        if let Some(v) = ov {
                            return Some((ok, v));
                        }
                    }
                },
                (Some(&(bk, bv)), None) => {
                    self.base_iter.next();
                    return Some((bk, bv));
                }
                (None, Some(&(ok, ov))) => {
                    self.overlay_iter.next();
                    if let Some(v) = ov {
                        return Some((ok, v));
                    }
                }
                (None, None) => return None,
            }
        }
    }
}

impl<'a, K, V> DeltaMap<'a, K, V> {
    /// Open a new delta overlay over `base` in strictly $O(1)$ time with zero
    /// cloning of `base`.
    #[inline]
    pub fn new(base: &'a BTreeMap<K, V>) -> Self {
        Self {
            base,
            overlay: BTreeMap::new(),
        }
    }

    /// Access the underlying immutable base map.
    #[inline]
    pub fn base(&self) -> &'a BTreeMap<K, V> {
        self.base
    }

    /// Number of distinct keys currently tracked in the overlay write-set.
    #[inline]
    pub fn touched_keys(&self) -> usize {
        self.overlay.len()
    }

    /// Consume this `DeltaMap`, releasing its `&'a BTreeMap<K, V>` borrow and
    /// returning the detached write-set as a [`DeltaPatch`].
    #[inline]
    pub fn into_patch(self) -> DeltaPatch<K, V> {
        DeltaPatch {
            overlay: self.overlay,
        }
    }
}

impl<K: Ord, V> DeltaMap<'_, K, V> {
    /// Returns `true` if `k` is present in the merged view.
    #[inline]
    pub fn contains_key(&self, k: &K) -> bool {
        match self.overlay.get(k) {
            Some(Some(_)) => true,
            Some(None) => false,
            None => self.base.contains_key(k),
        }
    }

    /// Stage an insertion or overwrite of `k -> v` in the overlay.
    #[inline]
    pub fn set(&mut self, k: K, v: V) {
        self.overlay.insert(k, Some(v));
    }

    /// Compute the logical number of entries in the merged view in $O(M \log N)$
    /// without cloning or scanning `base`.
    pub fn len(&self) -> Int {
        let mut added: usize = 0;
        let mut removed: usize = 0;
        for (k, opt_v) in &self.overlay {
            match (self.base.contains_key(k), opt_v) {
                (false, Some(_)) => added += 1,
                (true, None) => removed += 1,
                (true, Some(_)) | (false, None) => {}
            }
        }
        let remaining_base = self.base.len() - removed;
        match remaining_base.checked_add(added) {
            Some(total) => Int::from(total),
            None => Int::from(remaining_base) + Int::from(added),
        }
    }

    /// Returns `true` iff the merged view contains zero entries, in $O(M \log N)$.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len().is_zero()
    }

    fn merged_iter(&self) -> MergedIter<'_, K, V> {
        MergedIter {
            base_iter: self.base.iter().peekable(),
            overlay_iter: self.overlay.iter().peekable(),
        }
    }
}

impl<K: Ord, V: Clone> DeltaMap<'_, K, V> {
    /// Look up `k` in the merged view, checking the overlay before `base`.
    #[inline]
    pub fn get(&self, k: &K) -> Option<V> {
        match self.overlay.get(k) {
            Some(Some(v)) => Some(v.clone()),
            Some(None) => None,
            None => self.base.get(k).cloned(),
        }
    }

    /// Collect all values of the merged view in canonical ascending key order.
    pub fn values(&self) -> Vec<V> {
        self.merged_iter().map(|(_, v)| v.clone()).collect()
    }
}

impl<K: Ord + Clone, V> DeltaMap<'_, K, V> {
    /// Stage a removal of `k`.
    ///
    /// Keeps the overlay compact: if `k` does not exist in `base`, any prior
    /// staged insert is simply deleted from `overlay` instead of leaving a
    /// redundant tombstone; otherwise a `None` tombstone is recorded.
    pub fn remove(&mut self, k: &K) {
        if !self.base.contains_key(k) {
            self.overlay.remove(k);
        } else {
            self.overlay.insert(k.clone(), None);
        }
    }

    /// Collect all keys of the merged view in canonical ascending key order.
    pub fn keys(&self) -> Vec<K> {
        self.merged_iter().map(|(k, _)| k.clone()).collect()
    }

    /// Transform values across the merged view in canonical ascending key order.
    pub fn map_values<U, F: FnMut(&K, &V) -> U>(&self, mut f: F) -> BTreeMap<K, U> {
        self.merged_iter()
            .map(|(k, v)| (k.clone(), f(k, v)))
            .collect()
    }
}

impl<K: Ord + Clone, V: Clone> DeltaMap<'_, K, V> {
    /// Collect all `(key, value)` pairs of the merged view in canonical
    /// ascending key order.
    pub fn iter_merged(&self) -> Vec<(K, V)> {
        self.merged_iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }

    /// Materialize the merged view as a standalone `BTreeMap<K, V>`.
    pub fn to_btree_map(&self) -> BTreeMap<K, V> {
        self.merged_iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }
}

impl<K: Ord, V: PartialEq> DeltaMap<'_, K, V> {
    /// Check whether the logical merged view is value-equal to `base`, in
    /// strictly $O(M \log N)$ time by inspecting only `self.overlay`.
    ///
    /// - If a key was modified and later restored to its exact `base` value,
    ///   this returns `true`.
    /// - If any key differs from `base` (dirty overwrite, new key, or deleted
    ///   base key), this returns `false`.
    pub fn equals_base(&self) -> bool {
        self.overlay
            .iter()
            .all(|(k, opt_v)| opt_v.as_ref() == self.base.get(k))
    }
}

impl<K, V> DeltaPatch<K, V> {
    /// Number of entries in this write-set patch.
    #[inline]
    pub fn touched_keys(&self) -> usize {
        self.overlay.len()
    }

    /// Returns `true` if the patch contains no staged mutations.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.overlay.is_empty()
    }
}

impl<K: Ord, V> DeltaPatch<K, V> {
    /// Atomically apply the staged overlay entries onto `target` in $O(M \log N)$.
    pub fn apply_to(self, target: &mut BTreeMap<K, V>) {
        for (k, opt_v) in self.overlay {
            match opt_v {
                Some(v) => {
                    target.insert(k, v);
                }
                None => {
                    target.remove(&k);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Convenience free functions matching `map_*` naming for generated Rust code
// ---------------------------------------------------------------------------

#[inline]
pub fn delta_map_len<K: Ord, V>(m: &DeltaMap<'_, K, V>) -> Int {
    m.len()
}

#[inline]
pub fn delta_map_is_empty<K: Ord, V>(m: &DeltaMap<'_, K, V>) -> bool {
    m.is_empty()
}

#[inline]
pub fn delta_map_contains<K: Ord, V>(m: &DeltaMap<'_, K, V>, k: &K) -> bool {
    m.contains_key(k)
}

#[inline]
pub fn delta_map_get<K: Ord, V: Clone>(m: &DeltaMap<'_, K, V>, k: &K) -> Option<V> {
    m.get(k)
}

pub fn delta_map_insert<K: Ord + Clone, V: Clone>(
    m: &DeltaMap<'_, K, V>,
    k: K,
    v: V,
) -> BTreeMap<K, V> {
    let mut out = m.to_btree_map();
    out.insert(k, v);
    out
}

pub fn delta_map_remove<K: Ord + Clone, V: Clone>(m: &DeltaMap<'_, K, V>, k: &K) -> BTreeMap<K, V> {
    let mut out = m.to_btree_map();
    out.remove(k);
    out
}

#[inline]
pub fn delta_map_keys<K: Ord + Clone, V>(m: &DeltaMap<'_, K, V>) -> Vec<K> {
    m.keys()
}

#[inline]
pub fn delta_map_values<K: Ord, V: Clone>(m: &DeltaMap<'_, K, V>) -> Vec<V> {
    m.values()
}

#[inline]
pub fn delta_map_map_values<K: Ord + Clone, V, U, F: FnMut(&K, &V) -> U>(
    m: &DeltaMap<'_, K, V>,
    f: F,
) -> BTreeMap<K, U> {
    m.map_values(f)
}

#[inline]
pub fn delta_map_to_btree<K: Ord + Clone, V: Clone>(m: &DeltaMap<'_, K, V>) -> BTreeMap<K, V> {
    m.to_btree_map()
}

#[inline]
pub fn delta_map_entries<K: Ord + Clone, V: Clone>(m: &DeltaMap<'_, K, V>) -> Vec<(K, V)> {
    m.iter_merged()
}

// ---------------------------------------------------------------------------
// `CowStage` and `CowPatch` (lazy copy-on-write for non-`Map` `inout` params)
// ---------------------------------------------------------------------------

/// Lazy copy-on-write staging wrapper for non-`Map` `inout` parameters.
///
/// Read-only access via [`CowStage::as_ref`] never clones `base`. The first
/// mutable access via [`CowStage::as_mut`] clones `base` into `staged`.
#[derive(Debug, Clone)]
pub struct CowStage<'a, T> {
    base: &'a T,
    staged: Option<T>,
}

/// Detached staged update produced by [`CowStage::into_patch`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CowPatch<T> {
    staged: Option<T>,
}

impl<T> Default for CowPatch<T> {
    #[inline]
    fn default() -> Self {
        Self { staged: None }
    }
}

impl<'a, T> CowStage<'a, T> {
    /// Open a new lazy copy-on-write stage over `base` in $O(1)$ without cloning.
    #[inline]
    pub fn new(base: &'a T) -> Self {
        Self { base, staged: None }
    }

    /// Access the original immutable base value.
    #[inline]
    pub fn base(&self) -> &'a T {
        self.base
    }

    /// Borrow the current logical value without triggering a clone.
    #[inline]
    #[allow(clippy::should_implement_trait)]
    pub fn as_ref(&self) -> &T {
        self.staged.as_ref().unwrap_or(self.base)
    }

    /// Returns `true` if `as_mut` has been called and a staged copy exists.
    #[inline]
    pub fn is_modified(&self) -> bool {
        self.staged.is_some()
    }

    /// Consume this `CowStage`, releasing its `&'a T` borrow and returning a
    /// [`CowPatch`] that can later be committed via [`CowPatch::apply_to`].
    #[inline]
    pub fn into_patch(self) -> CowPatch<T> {
        CowPatch {
            staged: self.staged,
        }
    }
}

impl<T: Clone> CowStage<'_, T> {
    /// Obtain a mutable reference to the staged value, lazily cloning `base`
    /// only on the first call.
    #[inline]
    #[allow(clippy::should_implement_trait)]
    pub fn as_mut(&mut self) -> &mut T {
        self.staged.get_or_insert_with(|| self.base.clone())
    }

    /// Return an owned copy of the current logical value.
    #[inline]
    pub fn to_owned_value(&self) -> T {
        self.as_ref().clone()
    }
}

impl<T: PartialEq> CowStage<'_, T> {
    /// Returns `true` if the staged value is equal to `base`.
    ///
    /// Strictly $O(1)$ (`true`) when no mutation occurred (`staged.is_none()`),
    /// otherwise compares `*staged == *base`.
    #[inline]
    pub fn equals_base(&self) -> bool {
        match &self.staged {
            None => true,
            Some(v) => v == self.base,
        }
    }
}

impl<T> AsRef<T> for CowStage<'_, T> {
    #[inline]
    fn as_ref(&self) -> &T {
        CowStage::as_ref(self)
    }
}

impl<T: Clone> AsMut<T> for CowStage<'_, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        CowStage::as_mut(self)
    }
}

impl<T> CowPatch<T> {
    /// Returns `true` if this patch carries a staged value to commit.
    #[inline]
    pub fn is_modified(&self) -> bool {
        self.staged.is_some()
    }

    /// Commit the staged value into `target` if modified; no-op otherwise.
    #[inline]
    pub fn apply_to(self, target: &mut T) {
        if let Some(v) = self.staged {
            *target = v;
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::rc::Rc;
    use core::cell::Cell;

    use super::*;
    use crate::int;

    #[derive(Debug)]
    struct CountedVal {
        val: i64,
        clones: Rc<Cell<usize>>,
    }

    impl CountedVal {
        fn new(val: i64, clones: &Rc<Cell<usize>>) -> Self {
            Self {
                val,
                clones: Rc::clone(clones),
            }
        }
    }

    impl Clone for CountedVal {
        fn clone(&self) -> Self {
            self.clones.set(self.clones.get() + 1);
            Self {
                val: self.val,
                clones: Rc::clone(&self.clones),
            }
        }
    }

    impl PartialEq for CountedVal {
        fn eq(&self, other: &Self) -> bool {
            self.val == other.val
        }
    }

    impl Eq for CountedVal {}

    #[test]
    fn delta_map_empty_base_lifecycle() {
        let mut base: BTreeMap<u64, Int> = BTreeMap::new();
        {
            let mut delta = DeltaMap::new(&base);
            assert_eq!(delta.base(), &base);
            assert_eq!(delta.len(), int(0));
            assert!(delta.is_empty());
            assert_eq!(delta.touched_keys(), 0);
            assert!(delta.equals_base());
            assert!(delta.keys().is_empty());
            assert!(delta.values().is_empty());
            assert!(delta.iter_merged().is_empty());
            assert!(delta.to_btree_map().is_empty());
            assert!(delta.map_values(|_, v| v + int(1)).is_empty());

            // Removing a key absent from base must stay compact.
            delta.remove(&42);
            assert_eq!(delta.touched_keys(), 0);
            assert!(delta.equals_base());
            assert!(delta.is_empty());

            // Insert and then remove the newly inserted key: overlay becomes compact again.
            delta.set(7, int(70));
            assert_eq!(delta.len(), int(1));
            assert!(!delta.is_empty());
            assert!(delta.contains_key(&7));
            assert_eq!(delta.get(&7), Some(int(70)));
            assert_eq!(delta.touched_keys(), 1);
            assert!(!delta.equals_base());

            delta.remove(&7);
            assert_eq!(delta.touched_keys(), 0);
            assert_eq!(delta.len(), int(0));
            assert!(delta.is_empty());
            assert!(!delta.contains_key(&7));
            assert_eq!(delta.get(&7), None);
            assert!(delta.equals_base());

            // Stage final insert and commit.
            delta.set(3, int(30));
            delta.set(1, int(10));
            let patch = delta.into_patch();
            assert_eq!(patch.touched_keys(), 2);
            assert!(!patch.is_empty());
            patch.apply_to(&mut base);
        }

        assert_eq!(base.len(), 2);
        assert_eq!(base.get(&1), Some(&int(10)));
        assert_eq!(base.get(&3), Some(&int(30)));
    }

    #[test]
    fn delta_map_canonical_merge_and_free_functions() {
        let mut base = BTreeMap::new();
        base.insert(10u64, int(100));
        base.insert(20u64, int(200));
        base.insert(30u64, int(300));
        base.insert(40u64, int(400));

        let mut truth = base.clone();

        let patch = {
            let mut delta = DeltaMap::new(&base);
            // Insert below min, between keys, overwrite existing, remove existing,
            // insert above max, and remove nonexistent.
            delta.set(5, int(50));
            truth.insert(5, int(50));

            delta.set(25, int(250));
            truth.insert(25, int(250));

            delta.set(20, int(205));
            truth.insert(20, int(205));

            delta.remove(&30);
            truth.remove(&30);

            delta.set(50, int(500));
            truth.insert(50, int(500));

            delta.remove(&99);
            truth.remove(&99);

            // Base remains immutably borrowable and completely untouched while delta is live.
            assert_eq!(base.len(), 4);
            assert_eq!(base.get(&20), Some(&int(200)));
            assert_eq!(base.get(&30), Some(&int(300)));
            assert_eq!(delta.base().len(), 4);
            assert_eq!(delta.touched_keys(), 5);
            assert!(!delta.equals_base());

            // Methods and `delta_map_*` free functions agree with ground-truth BTreeMap.
            assert_eq!(delta_map_len(&delta), int(truth.len() as i64));
            assert_eq!(delta_map_is_empty(&delta), truth.is_empty());
            for k in [1u64, 5, 10, 20, 25, 30, 40, 50, 99] {
                assert_eq!(delta_map_contains(&delta, &k), truth.contains_key(&k));
                assert_eq!(delta_map_get(&delta, &k), truth.get(&k).cloned());
            }
            assert_eq!(
                delta_map_keys(&delta),
                truth.keys().copied().collect::<Vec<_>>()
            );
            assert_eq!(
                delta_map_values(&delta),
                truth.values().cloned().collect::<Vec<_>>()
            );
            assert_eq!(
                delta_map_entries(&delta),
                truth
                    .iter()
                    .map(|(k, v)| (*k, v.clone()))
                    .collect::<Vec<_>>()
            );
            assert_eq!(delta_map_to_btree(&delta), truth);
            assert_eq!(
                delta_map_map_values(&delta, |k, v| v + int(*k as i64)),
                truth
                    .iter()
                    .map(|(k, v)| (*k, v + int(*k as i64)))
                    .collect::<BTreeMap<_, _>>()
            );

            let with_extra = delta_map_insert(&delta, 60, int(600));
            assert_eq!(with_extra.get(&60), Some(&int(600)));
            assert!(!delta.contains_key(&60));

            let without_10 = delta_map_remove(&delta, &10);
            assert!(!without_10.contains_key(&10));
            assert!(delta.contains_key(&10));

            delta.into_patch()
        };

        assert_eq!(patch.touched_keys(), 5);
        assert!(!patch.is_empty());
        patch.apply_to(&mut base);
        assert_eq!(base, truth);
    }

    #[test]
    fn delta_map_write_then_restore_and_dirty_detection() {
        let mut base = BTreeMap::new();
        base.insert(1u64, int(10));
        base.insert(2u64, int(20));
        base.insert(3u64, int(30));

        let mut delta = DeltaMap::new(&base);
        assert!(delta.equals_base());

        // Overwrite then restore -> equals_base() returns true even though overlay tracked the key.
        delta.set(1, int(999));
        assert!(!delta.equals_base());
        delta.set(1, int(10));
        assert_eq!(delta.touched_keys(), 1);
        assert!(delta.equals_base());

        // Remove existing key -> dirty; re-insert wrong value -> dirty; restore exact value -> clean.
        delta.remove(&2);
        assert!(!delta.equals_base());
        assert_eq!(delta.len(), int(2));
        delta.set(2, int(21));
        assert!(!delta.equals_base());
        delta.set(2, int(20));
        assert!(delta.equals_base());
        assert_eq!(delta.len(), int(3));

        // Insert nonexistent key then remove it -> compact and clean.
        delta.set(99, int(990));
        assert!(!delta.equals_base());
        assert_eq!(delta.touched_keys(), 3);
        delta.remove(&99);
        assert_eq!(delta.touched_keys(), 2);
        assert!(delta.equals_base());

        // Residual single dirty key among clean restored keys -> false.
        delta.set(3, int(31));
        assert!(!delta.equals_base());

        // Removing every key from base yields an empty merged view.
        delta.remove(&1);
        delta.remove(&2);
        delta.remove(&3);
        assert_eq!(delta.len(), int(0));
        assert!(delta.is_empty());
        assert!(!delta.equals_base());
        assert!(delta.keys().is_empty());
        assert!(delta.values().is_empty());
        assert!(delta.iter_merged().is_empty());
        assert!(delta.to_btree_map().is_empty());

        // Restoring every key makes equals_base() true again.
        delta.set(1, int(10));
        delta.set(2, int(20));
        delta.set(3, int(30));
        assert!(delta.equals_base());
        assert_eq!(delta.len(), int(3));
        assert!(!delta.is_empty());
    }

    #[test]
    fn delta_map_differential_agreement_against_btree() {
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u64 = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed
        };

        for trial in 0..20 {
            let mut base = BTreeMap::new();
            let init_count = (trial % 12) as u64;
            for _ in 0..init_count {
                let k = next_u64() % 16;
                let v = (next_u64() % 100) as i64;
                base.insert(k, int(v));
            }

            let mut truth = base.clone();
            let patch = {
                let mut delta = DeltaMap::new(&base);

                for _ in 0..100 {
                    let op = next_u64() % 4;
                    let k = next_u64() % 16;
                    match op {
                        0 | 1 => {
                            let v = int((next_u64() % 10) as i64);
                            delta.set(k, v.clone());
                            truth.insert(k, v);
                        }
                        2 => {
                            delta.remove(&k);
                            truth.remove(&k);
                        }
                        _ => {
                            // Restore key to base state.
                            match base.get(&k) {
                                Some(bv) => {
                                    delta.set(k, bv.clone());
                                    truth.insert(k, bv.clone());
                                }
                                None => {
                                    delta.remove(&k);
                                    truth.remove(&k);
                                }
                            }
                        }
                    }

                    assert_eq!(delta.len(), int(truth.len() as i64));
                    assert_eq!(delta.is_empty(), truth.is_empty());
                    assert_eq!(delta.equals_base(), truth == base);
                    assert_eq!(delta.keys(), truth.keys().copied().collect::<Vec<_>>());
                    assert_eq!(delta.values(), truth.values().cloned().collect::<Vec<_>>());
                    assert_eq!(
                        delta.iter_merged(),
                        truth
                            .iter()
                            .map(|(k, v)| (*k, v.clone()))
                            .collect::<Vec<_>>()
                    );
                    assert_eq!(delta.to_btree_map(), truth);
                    for probe in 0u64..16 {
                        assert_eq!(delta.contains_key(&probe), truth.contains_key(&probe));
                        assert_eq!(delta.get(&probe), truth.get(&probe).cloned());
                    }
                }

                delta.into_patch()
            };

            let mut target = base.clone();
            patch.apply_to(&mut target);
            assert_eq!(target, truth);
        }
    }

    #[test]
    fn delta_map_zero_clone_of_untouched_base_entries() {
        let clones = Rc::new(Cell::new(0));
        let mut base = BTreeMap::new();
        for k in 0u64..1_000 {
            base.insert(k, CountedVal::new(k as i64, &clones));
        }
        clones.set(0);

        let patch = {
            let mut delta = DeltaMap::new(&base);
            assert_eq!(clones.get(), 0);
            assert!(delta.equals_base());
            assert_eq!(delta.len(), int(1_000));
            assert!(!delta.is_empty());
            assert!(delta.contains_key(&500));
            assert!(!delta.contains_key(&5_000));
            assert_eq!(clones.get(), 0);

            for k in 0u64..5 {
                delta.set(k, CountedVal::new((k as i64) + 10_000, &clones));
            }
            for k in 10u64..13 {
                delta.remove(&k);
            }
            delta.remove(&9_999);

            assert_eq!(delta.touched_keys(), 8);
            assert_eq!(delta.len(), int(997));
            assert!(!delta.equals_base());
            assert_eq!(clones.get(), 0);

            delta.into_patch()
        };

        patch.apply_to(&mut base);
        assert_eq!(clones.get(), 0);
        assert_eq!(base.len(), 997);
        assert_eq!(base.get(&0).map(|v| v.val), Some(10_000));
        assert!(!base.contains_key(&10));
    }

    #[test]
    fn delta_map_scale_10000_accounts_10_transfers() {
        const NUM_ACCOUNTS: u64 = 10_000;
        const NUM_TRANSFERS: u64 = 10;

        let mut base: BTreeMap<u64, Int> = (1..=NUM_ACCOUNTS).map(|id| (id, int(1_000))).collect();
        let mut expected = base.clone();

        let transfers: Vec<(u64, u64, Int)> = (0..NUM_TRANSFERS)
            .map(|i| {
                let from = i * 1_000 + 1;
                let to = from + 1;
                let amt = int((i as i64 + 1) * 10);
                (from, to, amt)
            })
            .collect();

        for (from, to, amt) in &transfers {
            let f_bal = expected.get(from).unwrap() - amt;
            let t_bal = expected.get(to).unwrap() + amt;
            expected.insert(*from, f_bal);
            expected.insert(*to, t_bal);
        }

        // 1. Repeated open + 10 transfers + equals_base() + abort cycles stay O(M log N).
        for _ in 0..200 {
            let mut staged = DeltaMap::new(&base);
            for (from, to, amt) in &transfers {
                let f_bal = staged.get(from).unwrap() - amt;
                let t_bal = staged.get(to).unwrap() + amt;
                staged.set(*from, f_bal);
                staged.set(*to, t_bal);
            }
            assert!(staged.touched_keys() <= 20);
            assert_eq!(staged.touched_keys(), 20);
            assert!(!staged.equals_base());
            assert_eq!(staged.len(), int(NUM_ACCOUNTS as i64));
            // Drop without applying: base remains untouched.
        }
        assert_eq!(base.get(&1), Some(&int(1_000)));
        assert_eq!(base.get(&2), Some(&int(1_000)));

        // 2. Write-then-restore across 10 transfers returns equals_base() == true.
        {
            let mut staged = DeltaMap::new(&base);
            for (from, to, amt) in &transfers {
                let f_bal = staged.get(from).unwrap() - amt;
                let t_bal = staged.get(to).unwrap() + amt;
                staged.set(*from, f_bal);
                staged.set(*to, t_bal);
            }
            assert!(!staged.equals_base());
            for (from, to, amt) in &transfers {
                let f_bal = staged.get(from).unwrap() + amt;
                let t_bal = staged.get(to).unwrap() - amt;
                staged.set(*from, f_bal);
                staged.set(*to, t_bal);
            }
            assert_eq!(staged.touched_keys(), 20);
            assert!(staged.equals_base());
        }

        // 3. Valid commit matches ground-truth BTreeMap exactly.
        let patch = {
            let mut staged = DeltaMap::new(&base);
            for (from, to, amt) in &transfers {
                let f_bal = staged.get(from).unwrap() - amt;
                let t_bal = staged.get(to).unwrap() + amt;
                staged.set(*from, f_bal);
                staged.set(*to, t_bal);
            }
            assert!(staged.touched_keys() <= 20);
            assert!(!staged.equals_base());
            assert_eq!(staged.get(&1), Some(int(990)));
            assert_eq!(staged.get(&2), Some(int(1_010)));
            assert_eq!(staged.get(&5_555), Some(int(1_000)));
            staged.into_patch()
        };

        assert_eq!(patch.touched_keys(), 20);
        assert!(!patch.is_empty());
        patch.apply_to(&mut base);
        assert_eq!(base, expected);
    }

    #[test]
    fn cow_stage_lazy_clone_equals_base_and_commit() {
        let clones = Rc::new(Cell::new(0));
        let mut target = CountedVal::new(42, &clones);
        clones.set(0);

        // Read-only lifecycle performs zero clones.
        let noop_patch = {
            let stage = CowStage::new(&target);
            assert_eq!(stage.base().val, 42);
            assert_eq!(stage.as_ref().val, 42);
            assert_eq!(AsRef::<CountedVal>::as_ref(&stage).val, 42);
            assert!(!stage.is_modified());
            assert!(stage.equals_base());
            assert_eq!(clones.get(), 0);
            stage.into_patch()
        };
        assert!(!noop_patch.is_modified());
        noop_patch.apply_to(&mut target);
        assert_eq!(clones.get(), 0);
        assert_eq!(target.val, 42);

        // Write-then-restore clones exactly once on first `as_mut`, then equals_base() is true.
        {
            let mut stage = CowStage::new(&target);
            assert_eq!(clones.get(), 0);
            stage.as_mut().val = 99;
            assert_eq!(clones.get(), 1);
            assert!(stage.is_modified());
            assert!(!stage.equals_base());
            assert_eq!(stage.base().val, 42);
            assert_eq!(stage.as_ref().val, 99);

            // Second mutable borrow reuses the existing staged copy without re-cloning.
            AsMut::<CountedVal>::as_mut(&mut stage).val = 42;
            assert_eq!(clones.get(), 1);
            assert!(stage.is_modified());
            assert!(stage.equals_base());
            // Dropping without applying leaves `target` untouched.
        }
        assert_eq!(target.val, 42);

        // Dirty mutation + commit via CowPatch.
        let patch = {
            let mut stage = CowStage::new(&target);
            stage.as_mut().val = 123;
            assert!(stage.is_modified());
            assert!(!stage.equals_base());
            assert_eq!(stage.to_owned_value().val, 123);
            assert_eq!(stage.base().val, 42);
            stage.into_patch()
        };
        assert!(patch.is_modified());
        patch.apply_to(&mut target);
        assert_eq!(target.val, 123);
    }
}

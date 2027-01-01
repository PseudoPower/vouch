//! Run with `cargo bench --locked -p vouch-rt --bench delta_cost`.
//! Keep the allocator counter in a standalone process, outside the parallel test runner.
use std::alloc::System;
use std::hint::black_box;
use std::time::Instant;

use stats_alloc::{INSTRUMENTED_SYSTEM, Region, Stats, StatsAlloc};
use vouch_rt::{BTreeMap, DeltaMap, Int, int};

#[global_allocator]
static GLOBAL: &StatsAlloc<System> = &INSTRUMENTED_SYSTEM;

type Ledger = BTreeMap<u64, Int>;
const BATCHES: usize = 200;

fn measure(name: &str, mut batch: impl FnMut(bool)) -> Stats {
    // Alternate the transfer direction to restore the same starting balances
    // every two batches, without cloning the ledger to reset the benchmark.
    batch(false);
    batch(true);
    let region = Region::new(GLOBAL);
    let start = Instant::now();
    for i in 0..BATCHES {
        batch(i % 2 == 1);
    }
    let elapsed = start.elapsed();
    let stats = region.change();
    println!(
        "{name} per batch   {:?}   {} allocations   {} bytes",
        elapsed / BATCHES as u32,
        stats.allocations / BATCHES,
        stats.bytes_allocated / BATCHES
    );
    stats
}

fn main() {
    let mut base: Ledger = (1..=10_000).map(|k| (k, int(1_000))).collect();
    let original = base.clone();
    let mut full = base.clone();
    let transfers: Vec<_> = (0..10)
        .map(|i| (i * 1_000 + 1, i * 1_000 + 2, int(10)))
        .collect();
    let delta_stats = measure("DeltaMap", |reverse| {
        let mut staged = DeltaMap::new(&base);
        for &(a, b, ref amount) in &transfers {
            let (from, to) = if reverse { (b, a) } else { (a, b) };
            staged.set(from, staged.get(&from).unwrap() - amount);
            staged.set(to, staged.get(&to).unwrap() + amount);
        }
        assert_eq!(staged.touched_keys(), 20);
        assert!(!black_box(staged.equals_base()));
        staged.into_patch().apply_to(&mut base);
    });
    let clone_stats = measure("BTreeMap clone", |reverse| {
        let mut staged = full.clone();
        for &(a, b, ref amount) in &transfers {
            let (from, to) = if reverse { (b, a) } else { (a, b) };
            staged.insert(from, staged[&from].clone() - amount);
            staged.insert(to, staged[&to].clone() + amount);
        }
        assert!(!black_box(staged == full));
        full = staged;
    });
    assert_eq!(base, original);
    assert_eq!(full, original);
    // Wall time depends on machine load. Gate only deterministic allocation costs.
    assert!(delta_stats.allocations < clone_stats.allocations);
    assert!(delta_stats.bytes_allocated < clone_stats.bytes_allocated);
}

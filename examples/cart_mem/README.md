# CartOS L3 Memory Accounting Pilot (`cart_mem`)

Formal specification, bounded/kernel checking, falsification/shrinking, universal proof certificates (`vcl-k2-v2`), `@verify` runtime fallback, and live C11 differential verification for CartOS `cart_mem.c`.

## Files

- [loose.vch](file:///Users/han/projects/vouch/examples/cart_mem/loose.vch) — Underspecified `plan_grant_bytes` contract leaving `pref_req == 0` unconstrained in `min_req..=cap`.
- [v1.vch](file:///Users/han/projects/vouch/examples/cart_mem/v1.vch) — Strict `plan_grant_bytes@v1` model, `NonNegBytes = Checked<Int, is_nonneg>` (`plan_grant_checked`), full generational ledger (`MemPool`, `SvcPolicy`, `TicketEntry`, `MemLedger`, `MemErr`, `MemOutcome`), operations (`activate_app`, `retire_app`, `reserve_ticket`, `commit_ticket`, `release_ticket`), laws (`conservation_and_bounds`, `reserve_per_service_cap_enforced`, `commit_returns_unused_allowance`, `retired_settle_isolates_active`), and `DEC_GRANT_*` + `DEC_MEM_001`..`DEC_MEM_010_EMPTY_LISTS_ACTIVATE` (including exact `MemOutcome::Ok(MemLedger)` checks with empty `services: []` and `entries: []`).
- [inplace.vch](file:///Users/han/projects/vouch/examples/cart_mem/inplace.vch) — Production `inout ledger: MemLedger` implementations (`reserve_inplace`, `reserve_buggy_partial_write`, and `@verify(witness = reserve_witness, fallback = reserve_inplace)` `reserve_guarded`) bound via `implements ... via` (`AdapterOk` frame preservation on every error status).
- [reserve_falsify.toml](file:///Users/han/projects/vouch/examples/cart_mem/reserve_falsify.toml) — Bloated input triggering `reserve_buggy_partial_write`'s partial write before per-service `max_app_bytes` check.
- [proofs/plan_grant_checked.vpf](file:///Users/han/projects/vouch/examples/cart_mem/proofs/plan_grant_checked.vpf) — `.vpf` universal proof discharging `plan_grant_checked::checked::checked_0` (`CheckedConstruct`) and `ensures_0`/`ensures_1` (`ContractEnsures`).
- [proofs/plan_grant_bounds.alethe](file:///Users/han/projects/vouch/examples/cart_mem/proofs/plan_grant_bounds.alethe) — Alethe 2.0 proof (50 steps) reconstructed and kernel-checked for `ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model`.
- [proofs/reserve_soundness.vpf](file:///Users/han/projects/vouch/examples/cart_mem/proofs/reserve_soundness.vpf) — `.vpf` proof discharging both `CheckerSoundness` obligations of `reserve_guarded` (`ensures_0` and `conservation_and_bounds`).
- [cart_mem_pilot.rs](file:///Users/han/projects/vouch/crates/vouch-cli/tests/cart_mem_pilot.rs) — Integration suite (`t1`–`t6` unconditional pure-Vouch tests + `t7` live C11 differential test against `/Users/han/projects/cartos/core/src/cart_mem.c`).

## 5 Subtle Semantics & Edge Cases Verified on `cart_mem.c`

1. **`pref == 0` grants full static `cap`, not `0` or `min_req`** (`plan` in `cart_mem.c` lines 6-17, `DEC_GRANT_OMITTED_PREF`, `DEC_GRANT_ZERO_MIN_ZERO_PREF`, `DEC_MEM_001`):
   `plan` computes `cap = smaller(app_pool_bytes, max_app_host_bytes)` and returns `pref ? smaller(pref, cap) : cap`. An omitted preference (`0`) requests the full ceiling, even when `min_req == 0`.
2. **Static `cap < min` returns `CART_ERR_QUOTA`, whereas transient retiring-ticket shortage returns `CART_ERR_BUSY`** (`cart_mem_activate_locked`, lines 46-60, `DEC_MEM_002`, `DEC_MEM_003`):
   `plan()` rejects `cap < min` with `CART_ERR_QUOTA` before inspecting residual pool occupancy. Once `plan()` succeeds, `activate_locked` clamps `grant` to `app_pool_bytes - occupied(&app_pool)`; if retiring generations leave residual `< min`, it returns `CART_ERR_BUSY`.
3. **`min <= grant < pref` permanently shrinks `grant_bytes` for that generation's lifetime** (`cart_mem_activate_locked`, lines 54-58, `DEC_MEM_004`):
   `s->grant_bytes` is latched at activation to `smaller(static_grant, residual)` and never grows back even after retiring tickets from prior generations are committed or released.
4. **Double `cart_mem_commit` on an already-committed live ticket returns `CART_ERR_STALE`, masking `CART_ERR_OVERFLOW`** (`finish` in `cart_mem.c`, lines 163-190, `DEC_MEM_005`):
   `finish` initializes `err = CART_ERR_STALE` and executes `if (actual && e->committed) break;` *before* `if (actual > e->bytes) { err = CART_ERR_OVERFLOW; break; }`. Re-committing a committed ticket with `actual > e->bytes` returns `CART_ERR_STALE`.
5. **`cart_mem_retire_locked(ledger, true)` sets `stopping = true` blocking `activate`/`reserve` with `CART_ERR_STALE`, while `commit` and `release` still succeed during shutdown** (`cart_mem.c` lines 50, 88, 163-190, `DEC_MEM_006`, `DEC_MEM_007`):
   Shutdown drains in-flight allocations (`commit`/`release` never inspect `l->stopping`) so `cart_host_destroy()` can wait until all three pool occupancies reach zero, while any new `activate` or `reserve` (for non-zero valid-sized bytes `<= UINT32_MAX`) fails with `CART_ERR_STALE`.

Note on specification vs. header: `cart_mem.c` and `cart_host.h` agree on all five behaviors above (`cart_host.h` documents `pref == 0` as requesting the profile ceiling, `QUOTA` vs. `BUSY`, fixed `grant_bytes` until retirement, `STALE` on duplicate completion, and draining tickets on teardown).

## Commands & Observed Results

```sh
# 1. Surface ambiguity on underspecified `loose.vch` (`exit=1`, Finding: Ambiguous, witnesses=[1, 2])
vouch probe examples/cart_mem/loose.vch --target plan_grant_bytes \
  --input 'cap=4,min_req=1,pref_req=0' --output '0..=4'

# 2. Confirm refinement from `loose.vch` to `v1.vch` (`exit=1`, Finding: RefinementInDomain)
vouch diff --semantic --contracts examples/cart_mem/loose.vch examples/cart_mem/v1.vch \
  --target plan_grant_bytes --input 'cap=4,min_req=1,pref_req=0..=4' --output '0..=4'

# 3. Kernel-checked bounded verification across all 5 ledger operations & DECs (`exit=0`)
vouch check examples/cart_mem/v1.vch --target plan_grant_bytes_model --input 'cap=4,min_req=0..=4,pref_req=0..=6' --kernel
vouch check examples/cart_mem/v1.vch --target activate_app_impl --kernel
vouch check examples/cart_mem/v1.vch --target retire_app_impl --kernel
vouch check examples/cart_mem/v1.vch --target commit_ticket_impl --kernel
vouch check examples/cart_mem/v1.vch --target release_ticket_impl --kernel
vouch check examples/cart_mem/v1.vch examples/cart_mem/inplace.vch --target reserve_inplace --kernel

# 4. Falsify and shrink `reserve_buggy_partial_write` (`AdapterOkViolated`, exit=1)
#    Shrinks bloated input (bytes=64, 2 services, app_pool_bytes=256)
#    -> minimal counterexample (bytes=1, 1 service with max_app_bytes=0, app_pool_bytes=1)
#    in 33 shrink steps (406 candidates tested, minimality=LocalMinimum).
vouch falsify examples/cart_mem/v1.vch examples/cart_mem/inplace.vch \
  --target reserve_buggy_partial_write --domain examples/cart_mem/reserve_falsify.toml

# 5. Universal `vcl-k2-v2` proof certificates & no-cache audit (`exit=0`)
vouch prove examples/cart_mem/v1.vch --proof examples/cart_mem/proofs/plan_grant_checked.vpf --cert-out /tmp/pgc.vcert
vouch audit --no-cache --show plan_grant_checked --proof examples/cart_mem/proofs/plan_grant_checked.vpf --cert /tmp/pgc.vcert examples/cart_mem/v1.vch

vouch prove examples/cart_mem/v1.vch --target plan_grant_bytes_model \
  --obligation 'ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model' \
  --alethe examples/cart_mem/proofs/plan_grant_bounds.alethe --cert-out /tmp/pgb.vcert
vouch audit --no-cache --show plan_grant_bytes_model \
  --alethe examples/cart_mem/proofs/plan_grant_bounds.alethe \
  --obligation 'ensures:plan_grant_bytes@v1/ensures_0@plan_grant_bytes_model' \
  --cert /tmp/pgb.vcert examples/cart_mem/v1.vch

vouch prove examples/cart_mem/v1.vch examples/cart_mem/inplace.vch \
  --proof examples/cart_mem/proofs/reserve_soundness.vpf --cert-out /tmp/rs.vcert
vouch audit --no-cache --show reserve_guarded \
  --proof examples/cart_mem/proofs/reserve_soundness.vpf --cert /tmp/rs.vcert \
  examples/cart_mem/v1.vch examples/cart_mem/inplace.vch

# 6. Verified Rust codegen (fails closed without `--proof` with E0301)
vouch codegen examples/cart_mem/v1.vch examples/cart_mem/inplace.vch \
  --target rust --proof examples/cart_mem/proofs/plan_grant_checked.vpf -o /tmp/cart_mem_gen.rs

# 7. Run pilot integration suite (including 31-step live C11 <-> Vouch differential test when cartos is present)
cargo test -p vouch-cli --test cart_mem_pilot
VOUCH_REQUIRE_CARTOS=1 cargo test -p vouch-cli --test cart_mem_pilot
```

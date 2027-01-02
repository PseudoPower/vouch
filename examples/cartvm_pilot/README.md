# CartVM RV32IMC Pilot (`examples/cartvm_pilot`)

End-to-end Direction 1 benchmark demonstrating **Vouch (`#![no_std] + alloc`, `#![forbid(unsafe_code)]`)** compiled to **RV32IMC**, packed into a `.cart` image by `../cartos/tools/cart_pack.py`, and executed in **CartVM** (`../cartvm/src/cartvm.c`).

## Architecture & Cost Tiers

[`pilot_core.vch`](pilot_core.vch) exercises three runtime cost tiers:

1. **Tier A (`calc_grant_u64`)**: Pure `u64` checked arithmetic with zero heap allocations (`vouch_rt::u64_checked_sub`, implements `grant_u64_spec`).
2. **Tier B (`calc_grant_bigint`)**: Arbitrary-precision `Int` (`num_bigint::BigInt`) scalar arithmetic (implements `calc_grant_int`).
3. **Tier C (`apply_charges_fast`)**: Stateful `Map<u64, Int>` guarded by `@verify(witness = apply_charges_witness, fallback = apply_charges_safe)` over `vouch_rt::DeltaMap`:
   - `svc = 1`: commits the delta and emits `WitnessEvent::CandidateAccepted { touched_keys: 1 }`.
   - `svc = 99`: triggers a defective branch that mutates account `1` before returning `Status::Rejected` without rollback. `DeltaMap::equals_base()` detects the dirty write-set (`AdapterOkFailed`), drops the isolated overlay without touching caller state, records `CandidateFailed`, and falls back to `apply_charges_safe` (`FallbackSucceeded`, `accounts = {1: 1024, 2: 512, 3: 256}`).

Generated Rust in [`guest/vouch_gen/src/lib.rs`](guest/vouch_gen/src/lib.rs) and runtime [`crates/vouch-rt`](../../crates/vouch-rt/src/lib.rs) are both `#![forbid(unsafe_code)]` and `#![no_std] + alloc`. Only the thin RV32IMC cartridge shim [`guest/cart_app/src/main.rs`](guest/cart_app/src/main.rs) uses `unsafe` for `_start`, `__cart_state` pointer projection, and the ZST arena `#[global_allocator]`.

## Reproduction

### 1. Pure-Vouch checks & native harness (no cross-repo deps required)

```bash
cargo test --locked -p vouch-rt -p vouch-codegen-rust
cargo run --locked -p vouch-cli -- check examples/cartvm_pilot/pilot_core.vch --target calc_grant_u64 --kernel
cargo run --locked -p vouch-cli -- check examples/cartvm_pilot/pilot_core.vch --target calc_grant_bigint --kernel
cargo run --locked -p vouch-cli -- check examples/cartvm_pilot/pilot_core.vch --target apply_charges_safe --kernel
cargo run --locked -p vouch-cli -- codegen examples/cartvm_pilot/pilot_core.vch --target rust -o examples/cartvm_pilot/guest/vouch_gen/src/lib.rs
cargo test --locked -p vouch-cli --test cartvm_pilot
```

To verify that Vouch's kernel also catches the defective `svc = 99` branch statically:

```bash
cargo run --locked -p vouch-cli -- check examples/cartvm_pilot/pilot_core.vch --target apply_charges_fast --kernel
# exits 1 with Falsified / AdapterOkViolated
```

### 2. Full RV32IMC -> `.cart` -> `cartvm.c` pipeline

Prerequisites: `rustup target add riscv32imc-unknown-none-elf`, sibling repos `../cartvm` and `../cartos`, `clang`, and `python3`.

```bash
# Run via integrated Cargo test (fails if prerequisites are missing):
VOUCH_REQUIRE_CARTVM=1 cargo test --locked -p vouch-cli --test cartvm_pilot

# Or run the pipeline manually step-by-step:
(cd examples/cartvm_pilot/guest && cargo build --locked --release --target riscv32imc-unknown-none-elf)
python3 ../cartos/tools/cart_pack.py \
  examples/cartvm_pilot/guest/target/riscv32imc-unknown-none-elf/release/cart_app \
  --manifest examples/cartvm_pilot/manifest.json \
  --entry APP_VOUCH_PILOT \
  -o target/vouch_pilot.cart
clang -O2 -Wall -Wextra -Werror -I ../cartvm/include \
  examples/cartvm_pilot/host_runner.c ../cartvm/src/cartvm.c \
  -o target/cartvm_pilot_runner
./target/cartvm_pilot_runner target/vouch_pilot.cart
```

## Measured RV32IMC & CartVM Results

### ELF & `.cart` Image Layout (`--release`, `opt-level = 2`, `lto = true`, `rustc 1.100.1`)

- `.riscv.attributes`: `rv32i2p1_m2p0_c2p0_zmmul1p0_zca1p0` (all accepted by `cart_pack.py`)
- `.text`: `38520` bytes at `0x10000000` (align `2`)
- `.rodata`: `44` bytes at `0x10009678` (align `4`)
- `.data`: `0` bytes; `.bss`: `0` bytes (`--allow-data` **not** required)
- `RO` segment (`ro_bytes`): `38564` bytes
- `stack_bytes`: `16384` bytes (`__cart_stack_bytes = 16384`)
- `PilotState` (`__cart_state = 0x20004060`, `state_bytes`): `65664` bytes (`128`-byte header + `65536`-byte arena)
- Minimum RAM needed: `82144` bytes; declared `ram_bytes` in [`manifest.json`](manifest.json): `98304` bytes
- Packed `.cart` size: `38712` bytes (`abi = 1`, `isa_flags = 1` / RVC enabled, `entry = 0x10000000`)

### Per-Scenario CartVM Execution Measurements

Inputs inside `cart_app` are wrapped with `core::hint::black_box` to prevent compile-time constant folding.

| Scenario | Tier / Operation | RV32 Insns | Allocs | Deallocs | Peak Arena (B) | Peak Live (B) | Result & Observer |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| `1` | Tier A: `calc_grant_u64(4096, 2048, 512, 1024, 0)` | `217` | `0` | `0` | `0` | `0` | `2048` (zero heap) |
| `2` | Tier B: `calc_grant_bigint(4096, 2048, 512, 1024, 0)` | `636` | `0` | `0` | `0` | `0` | `2048` (`num-bigint` inline single-digit representation; `~2.93x` insns vs `u64`) |
| `3` | Tier C: `apply_charges_fast` (`svc = 1`, 3 accounts) | `4154` | `7` | `7` | `1456` | `1360` | `Committed`, `{1: 1152, 2: 512, 3: 256}`, `CandidateAccepted(touched=1)` |
| `4` | Tier C: `apply_charges_fast` (`svc = 99`, defective) | `1605` | `3` | `3` | `544` | `544` | `Rejected`, `{1: 1024, 2: 512, 3: 256}` untouched, `CandidateFailed(AdapterOkFailed, touched=1)` -> `FallbackSucceeded(touched=0)` |

- **Instruction-budget slicing (`max_insns = 64` on Scenario 4)**: `insns_full = 1605`, `insns_sliced = 1605` across `26` slices, with bit-for-bit identical `x[32]`, `pc`, and `98304`-byte guest RW memory (`deterministic = true`).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Multi-Target `--proofs` Plan — One `SAL-MIR` Seam Across All 10 Backends

> **Status: Complete (Wave 1A–1E shipped across all 10 backends).** Proof-fact verification, contract elision, `f$proved` cloning, and body-check certification live in **one shared `SAL-MIR` seam** (`crates/sal-mir/src/elide/{mod,contracts,body,total}.rs`), so all 10 backends consume `ProvedFacts` with zero duplicated proof logic and ~20–40 lines of check-flag reads each. See [Pre-bootstrap execution plan](PRE_BOOTSTRAP_EXECUTION_PLAN.md).
## Why Zero Duplication Is Possible

Every SAL backend — **LLVM, WASM, Cranelift JIT/AOT, C11, Rust, Swift 6, Kotlin, JS, WGSL, and PLC ST** — already lowers from **`SAL-MIR`**. Previously, proof elision lived inside LLVM (`llvm/elide.rs`), even though 99% of its logic only touches `sal_core::ast::Module`, `sal_mir::facts::ProvedFacts`, `sal_mir::fir`, and `sal_mir::mir::MirModule`.

Extracting that logic into **`crates/sal-mir/src/elide/{mod,contracts,body,total}.rs`** gives every target a single fail-closed proof authority (and the exact same seam that Wave 4 binary-thinning passes reuse).

```mermaid
flowchart LR
  facts["Signed .facts (HMAC-SHA256)"]
  cli["Shared CLI loader (sal-cli)"]
  seam["sal-mir::elide (ONE seam: target-aware FIR hash, contract drop, f$proved clones, Elided + ProofLink, is_total)"]
  wasm["WASM (Wave 1A)"]
  llvm["LLVM (Wave 1B)"]
  c11["C11 (Wave 1C)"]
  dev["WGSL & PLC ST (Wave 1D)"]
  other["Cranelift JIT/AOT & Host Emitters (Wave 1E)"]

  facts --> cli --> seam
  seam --> wasm
  seam --> llvm
  seam --> c11
  seam --> dev
  seam --> other
```

---
## Step 0 · Extract the Shared `sal-mir::elide` Seam *(Prerequisite for 1A–1E)*

1. **Shipped `crates/sal-mir/src/elide/{mod,contracts,body,total}.rs`:**
   - Replaced hardcoded `TargetId::Native` with a **`target: TargetId`** parameter so `target(wasm)` / `target(c)` / `target(wgsl)` override bodies verify their own exact target-resolved `FIR` hashes fail-closed.
   - Kept every fail-closed rule from `CheckElisionSoundness.lean`: exact `fir_fn_hash` match, exact `SiteKind`/`callee` sequence alignment, `FactTrust::Certified` by default (`--elide=smt` opt-in for `SmtChecked`), never touching generic unmonomorphized templates.
   - Produces one target-neutral **`Elided`** result paired with **`ProofLink`**:
     - Contract-elided `MirModule` + `f$proved` internal clones (all 10 backends get `requires`/`ensures` elision automatically with **0 backend lines**).
     - Per-function `ProvedNodes` (`(SiteNode, SiteKind) -> FactTrust`) and `is_total: bool` (`true` iff 100% of fault sites in `f` and its transitive callees are certified).
2. **Shared CLI flag loader (`crates/sal-cli/src/flags.rs`):**
   - Extracted `read_verified_facts` so `sal build` (native + WASM), `sal emit <target>`, `sal run`, and `sal bench --proofs` share one `--proofs <facts>` + `--elide=smt|certified` HMAC verification path.
3. **Zero-regression LLVM switchover:**
   - Pointed `crates/sal-native/src/llvm/` at `sal_mir::elide::{Elided, ProofLink}`; verified every existing LLVM elision and red-team test passes unchanged.

---
## Backend Rollout (Ordered by ROI)

### Wave 1A · WebAssembly (`--target wasm --proofs`) — *Priority #1*
- **Files:** `crates/sal-native/src/wasm/checked.rs`, `bits.rs`, `arrays.rs`, `slices.rs`, `lower.rs`.
- **What changes (~40 lines):**
  - `AddOverflow` / `SubOverflow` / `MulOverflow` / `NegOverflow` certified → emit 1-byte raw `i32.add`/`i32.sub`/`i32.mul`/`i64.*` instead of ~40 B `emit_sub64_checked_arith` widening + `unreachable` traps.
  - `DivZero` + `DivOverflow` (and `Rem*`) certified → emit raw `i32.div_s`/`i32.div_u`/`i64.div_*` without zero/`MIN / -1` guard branches.
  - `ShiftCount` / `RotateCount` certified → skip `store_checked_count` trap check (including constant shifts).
  - `ArrayBounds` / `SliceBounds` / `CastOverflow` certified → emit direct `i32.load`/`i32.store` / `i32.wrap_i64` without bounds/range traps.
- **Expected win:** **~40%–65% smaller `.wasm`** on math-heavy modules (e.g., Apollo Breaker written with normal safe `+`/`-`/`*` matches hand-tuned `wrappingAdd` size automatically) + faster V8/Wasmtime execution.

### Wave 1B · LLVM Total-Function Thinning (`--release --proofs`)
- **Files:** `crates/sal-native/src/llvm/func.rs`, `compile.rs`.
- **What changes (~25 lines):**
  - When `elided.is_total(f)` is `true` and `f` is pure: attach LLVM `nounwind willreturn speculatable memory(none)` attributes.
  - When every exported/reachable function in the module is `is_total`, omit trap stubs and the `_abort` import entirely (`nm -u` drops `_abort`).
- **Expected win:** Unlocks LLVM SIMD auto-vectorization, LICM hoisting, cross-call constant folding, and dead-call elimination.

### Wave 1C · C11 (`sal emit c --proofs`)
- **Files:** `crates/sal-emit/src/emit/c/` (arith, bounds, cast helpers).
- **What changes (~35 lines):**
  - Certified arithmetic → emit plain C `(uint32_t)a + (uint32_t)b` / `a + b` (unsigned-safe to avoid C signed-overflow UB, or checked-safe cast back) instead of `sal_checked_*` helpers.
  - Certified shifts/bounds/casts → emit direct `a << b` and `arr[i]` without `if (...) { abort(); }` or `--fault=flag` checks.
  - When all functions are `is_total`, omit unused `sal_checked_*` static helpers and `<stdlib.h>` `abort()` calls.
- **Expected win:** Leaner embedded/ESP32/ARM Cortex-M `.text` with zero fault-flag overhead.

### Wave 1D · WebGPU WGSL & IEC 61131-3 PLC ST (`sal emit wgsl|st --proofs`)
- **Files:** `crates/sal-emit/src/emit/wgsl/`, `crates/sal-emit/src/emit/st/`.
- **What changes (~30 lines each):**
  - **WGSL:** Skip `SAL_FAULT` flag updates and overflow/bounds branches on certified sites → straight-line ALU/FMA ops with **zero warp divergence**.
  - **PLC ST:** Skip `SAL_FAULT` / `SAL_FAULT_CODE` guards on certified sites → smaller generated ST and lower worst-case scan-cycle latency.

### Wave 1E · Cranelift JIT/AOT & Host Emitters (`rust`, `swift`, `kotlin`, `js`)
- **Files:** `crates/sal-native/src/jit/{checked,bits,arrays}.rs`, `crates/sal-emit/src/emit/{rust,swift,kotlin,js}/`.
- **What changes (~25–35 lines each):**
  - **Cranelift JIT/AOT:** Certified arithmetic emits raw `iadd`/`isub`/`imul` instead of `sadd_overflow` + trap block; supports `--proofs` on `sal build` (dev) and `sal run`.
  - **Rust / Swift / Kotlin / JS:** Certified ops emit `wrapping_*` (Rust), `&+`/`&-`/`&*` (Swift), direct ops without range guards (Kotlin/JS), and unchecked indexing where safe.

---

## Fast-Path Firewall & Verification Gates

- **Zero slowdown on `sal check` / plain builds:** When `--proofs` is omitted, `sal-mir::elide` does not run at all (`0 µs` added to `sal check`, `sal test`, or plain `sal build`).
- **Fail-closed parity gate (every backend):**
  1. Positive differential parity: `unproved` and `--proofs` outputs must produce bit-identical checksums on every target.
  2. Negative tamper/stale gate: editing 1 byte in a function or tampering with `.facts` MAC must silently retain all runtime checks and still trap on invalid inputs.
  3. Negative unproved-site gate: an unproved overflow/OOB site next to proved sites must still trap identically.
  4. Size/speed budget gate: `sal bench --proofs` and `.wasm` / `.o` size-and-totality gates in `crates/sal-cli/tests/ci_budgets.rs` and `crates/sal-cli/tests/ci_budgets/proofs_{wasm,total}.rs`.

[Pre-bootstrap execution plan](PRE_BOOTSTRAP_EXECUTION_PLAN.md) · [Systems architecture plan](SYSTEMS_ARCHITECTURE_PLAN.md) · [Proving and testing guide](../guides/PROVING_AND_TESTING.md)

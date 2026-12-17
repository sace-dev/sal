<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Pre-Bootstrap & Phase 3 Execution Plan — Proofs, Binary Thinning, CoW `Own<T>` & Concurrency

> **Status: Pre-Bootstrap Waves 1–5 Complete & Audited; Phase 3 Waves 6–7 Planned.** Sequences all 16 work items from [SYSTEMS_ARCHITECTURE_PLAN.md](SYSTEMS_ARCHITECTURE_PLAN.md) plus multi-target `--proofs` thinning into clean, dependency-ordered waves — starting with **Wave 1 (WASM + multi-target `--proofs`)** and landing every high-leverage compiler, proof, storage, and memory-model win **before** self-hosting so the self-hosted compiler inherits all of them on day one.
## Dependency Graph

```mermaid
flowchart LR
  w1["Wave 1: Multi-Target Proofs (WASM, C11, WGSL, ST, Host)"]
  w2["Wave 2: Durable stdlib::fs + FIR 3.1 (sliceSet, Decimal)"]
  w3["Wave 3: CoW Own<T> + FIR 3.2 (Bytes, String, List)"]
  w4["Wave 4: Binary Thinning (Err Erasure, Total, Stack Promo, Narrowing, Spec/Fusion)"]
  w5["Wave 5: FIR 3.3 (Inductive Own) + sal emit quint & ITF Replay"]
  boot["Self-Hosted SAL Compiler Bootstrap"]
  w6["Wave 6 (Phase 3): 2-State Signed RC (+rc / -rc)"]
  w7["Wave 7 (Phase 3): Stackless Fibers, EpochWake, parMapOrdered & DST Host"]

  w1 --> w4
  w2 --> w3
  w3 --> w4
  w3 --> w5
  w4 --> boot
  w5 --> boot
  w3 --> w6
  w6 --> w7
  w2 --> w7
```

---

## Pre-Bootstrap Waves (Stage 0 → Self-Hosted Multiplier)

Landing Waves 1–5 before self-hosting means the self-hosted compiler's own AST/MIR/FIR trees get $O(1)$ CoW `Own<T>`, its own passes prove directly in FIR 3.1–3.3 + Quint, and compiling itself automatically runs every binary-thinning pass.

### Wave 1 · Multi-Target `--proofs` Check Elision *(Priority #1 · Easy)* — ✅ Complete

> Detailed single-seam design (moving `elide.rs` / `elide_body.rs` into `crates/sal-mir/src/elide/` so all 10 backends share one fail-closed authority with ~20–40 lines each): [Multi-target `--proofs` plan](MULTI_TARGET_PROOFS_PLAN.md).

Extend signed, fail-closed `ProvedFacts` consumption beyond LLVM `--release` so every backend turns mathematical proofs into smaller, faster output:

| # | Target | What `--proofs` deletes | Expected win |
| --- | --- | --- | --- |
| **1A** | **WASM (`--target wasm`)** | ~40 B/op inline checked `i32`/`i64` traps, constant/bounded shifts, bounds checks → 1-byte `i32.add`/`i32.mul` | **~40%–65% smaller `.wasm`** from normal safe `+`/`-`/`*` (no `wrappingAdd`) |
| **1B** | **Total-function LLVM attrs** | Trap landing pads and `_abort` imports on 100%-proved call graphs; emit `nounwind willreturn speculatable memory(none)` | Unlocks LLVM SIMD auto-vectorization, LICM, folding, and dead-call removal |
| **1C** | **C11 (`sal emit c`)** | `sal_checked_*` guards and `--fault=flag` branches on proved sites | Smaller embedded/ESP32 `.text`, zero `_abort` on proved firmware |
| **1D** | **WGSL & PLC ST (`sal emit wgsl\|st`)** | Per-op `SAL_FAULT` flags and bounds branches | Zero GPU warp divergence; lower deterministic PLC scan-cycle WCET |
| **1E** | **Cranelift JIT/AOT & Host Emitters** | Redundant checked-arith/range wrappers in JIT, Rust, Swift, Kotlin, JS (using cached `ProvedFacts`) | Faster dev/JIT loops and leaner emitted host bindings |

**Gate:** Differential parity + negative trap tests prove unproved/stale sites still trap identically on every target; Apollo Breaker compiled with normal `+`/`-`/`*` + `--proofs` matches hand-tuned wrapping size.
### Wave 2 · Durable `stdlib::fs` & FIR 3.1 *(Easy)* — ✅ Complete

- **2A · Database/WAL-grade `stdlib::fs`:** Linear `must record File`, `Dir`, `FileLock`, `StagedWrite`, and `SyncedWrite` (`stage → sync → commitRename`); positioned `readExactAt` / `writeAllAt` / `appendAll` / `truncate`; `SyncStrength::Ordered | PowerLoss` → `AchievedDurability`; fail-closed `syncDir` & `writeAtomic` (propagating dir-sync errors).
- **2B · FIR 3.1 (`sliceSet` + `Decimal`):** Functional update `s.set i v` for `edit Slice<T>` (sound via MVS exclusivity, zero separation logic) + `Decimal128` (`mantissa: Int128`, `scale: UInt8 <= 28`). Unlocks Lean proofs of `sace-v3/core/tree/diff.sal`, `worth-sal/codec`, and financial ledgers.

**Gate:** Crash-consistency unit/negative tests in `stdlib/fs/durable_tests.sal` (alongside `stdlib/fs/tests.sal`); live Lean 4.36 + Z3 proof checks on `sliceSet` and `Decimal` obligations with zero `sorry` / custom axioms.
### Wave 3 · CoW `Own<T>` & FIR 3.2 *(Medium)* — ✅ Complete

- **3A · CoW `Own<T>` (Native + WASM, zero new wrapper types):** Move `Own<T>` onto `CowTable` ($O(1)$ clone, single-node path-copying on `edit` when `rc > 1`, `own_pass` direct in-place mutation + direct free when `Exclusive`, iterative $O(1)$-stack drop, `Secret<Own<T>>` zero-scrub on `rc == 0`, observationally pure backing-slot `==` short-circuit).
- **3B · FIR 3.2 (Pure `Bytes`, `String`, `List<T>`):** Lower pure sequence ops (`length`, `get`, `set`, `push`, `slice`) to SMT sequences and Lean `List` with `RtBridge` proofs.

**Gate:** [`proofs/SAL/CowOwn*.lean`](../../proofs/SAL/MvsMemory.lean) + Quint planted-bug models (`models/sal_cow_own*.qnt`) for CoW `Own<T>`; 50k-node iterative clone/drop + `Secret<Own<T>>` linear-memory zero-scrub parity on Native and WASM; end-to-end proved codec/JSON kernel in FIR 3.2.
### Wave 4 · Proof-Driven Binary Thinning Passes *(Medium)* — ✅ Complete

Four fail-closed MIR/codegen passes shipped under `sal_mir::opt::*` driven strictly by verified `ProvedFacts` and `WideInt` intervals:

- **4A · Dead `Err` / `None` & Variant Erasure:** Prune proved-unreachable `Err(...)` / `None` arms and their error `.rodata`, unbox internal `Result<T, E>` → bare `T`, and narrow `choice` tag widths (down to `0` B for 1 surviving variant).
- **4B · Bounded-Length Escape → Stack Promotion & Runtime Stripping:** Promote non-escaping bounded `List` / `Bytes` / `Own` locals to stack `Array<T, N>` (`promote_stack_locals_except`), delete `rc > 1` CoW-clone branches on `Exclusive` boxes (`certify_exclusive_boxes`), and strip entire heap runtimes when all allocations promote.
- **4C · Proved Integer Narrowing:** Narrow internal locals, loop counters, and private record fields from `Int64` → `i32` / `i16` / `i8` whenever proved ranges fit.
- **4D · Constant/Policy Specialization & Certified Pure Loop Fusion:** Specialize callees on constant policy/mode arguments to dead-strip unused stdlib branches (e.g., unused crypto algorithms/compat modes), and fuse chained pure MVS pipelines into single zero-intermediate-buffer loops.

**Gate:** Bit-identical differential output across JIT, LLVM `--release`, LLVM `--release --proofs`, and WASM `--proofs`; measured `.text` / `.wasm` size budgets in `crates/sal-cli/tests/ci_budgets.rs`.
### Wave 5 · FIR 3.3 Inductive Trees & `sal emit quint` *(Medium–Hard)* — ✅ Complete

- **5A · FIR 3.3 (CoW `Own<T>` Recursive ADTs):** Lower acyclic CoW `Own<T>` records/choices straight to Lean 4 `inductive` types with direct structural self-recursion and `decreases` termination checking (mutual-function recursion tracked as a follow-up) — proving persistent trees, compiler AST passes, and pure reactive graphs directly on production SAL code.
- **5B · `sal emit quint` + ITF Trace Replay:** Extract pure FIR state-transition functions directly to Quint/Apalache via `sal emit quint` for exhaustive multi-step concurrency/crash/protocol checking, and replay `.itf.json` counterexample traces directly inside `sal test --replay <trace.itf.json>` (zero model-vs-code drift).

**Gate:** Production SAL persistent tree (`PTree`/Prolly) proved in Lean 4 via FIR 3.3; planted multi-step state-machine bug caught by `sal emit quint` + Apalache and replayed automatically via `sal test --replay <trace.itf.json>`.

---
## Phase 3 Waves (Structured Concurrency, Parallelism & DST)

Can land immediately after self-hosting (written cleanly in SAL) or in Stage 0 if multi-core runtime primitives are needed earlier.

### Wave 6 · Lean-4 2-State Signed Refcount (`+rc` / `-rc`) *(Hard)*

- Upgrade heap headers (`Own`, `List`, `Map`, `Set`, `Queue`, `String`, `Bytes`) to signed 2-state RC: `+rc` = non-atomic thread-local (zero atomic tax on single-thread/WASM); `-rc` = atomic cross-thread immutable via iterative $O(\Delta)$ `mark_shared` on task handoff (stopping at already-negative subtrees).
- Strip `-rc` atomic code completely on WASM and proved single-threaded builds (Wave 4B).
- **Gate:** `MvsMemory.lean` proof of `mark_shared` + Quint `sal_shared_rc_bug.qnt` planted-bug check + 96-core burn-in with 0 races/leaks.

### Wave 7 · Stackless Fibers, Deterministic Parallelism & Zero-Code-Change DST *(Hard)*

- **7A · Stackless `may_suspend` Fibers + `EpochWake` + Bounded `Channel<T>`:** Lower `may_suspend` functions to MIR state machines (zero inline assembly, zero `unsafe`, ~64–256 B parked connection frames, portable to ARM64, x86-64, and WASM) backed by `kqueue`/`epoll`/`io_uring`, `CancelSafety.lean` linear `must` cleanup, mandatory-backpressure bounded channels, and coalescing `EpochWake`.
- **7B · Compiler-Certified Deterministic Parallelism (`parMapOrdered` / `parFold`):** Pure/alloc-only callbacks over one global work-stealing pool with implicit nested leases, bit-identical results/errors/budget accounting on 1 vs. 96 cores, and proof-unlocked associative reductions.
- **7C · Zero-Code-Change DST Host:** Virtual clock, seeded deterministic fiber scheduler, packet drop/reorder/duplicate, and `stdlib::fs` power-loss crash/reordering simulator running unmodified compiled SAL binaries.
- **Gate:** `Serial == Automatic(N)` bit-exactness across 1..96 cores; deterministic seed replay of injected network and power-loss crashes; zero leaked linear `must` handles under random cancellation.

---

## Summary Priority Table

| Wave | Focus | Difficulty | Before Self-Hosting? | Status |
| --- | --- | :---: | :---: | :---: |
| **Wave 1** | Multi-target `--proofs` (**WASM first**, LLVM total attrs, C11, WGSL, ST, JIT/hosts) | Easy | Yes | ✅ Complete |
| **Wave 2** | Durable `stdlib::fs` (`Media` parity + `StagedWrite`/`SyncedWrite`) + FIR 3.1 (`sliceSet`, `Decimal`) | Easy | Yes | ✅ Complete |
| **Wave 3** | CoW `Own<T>` (Native + WASM, zero new types) + FIR 3.2 (`Bytes`, `String`, `List`) | Medium | Yes | ✅ Complete |
| **Wave 4** | Proof-driven binary thinning (`sal_mir::opt::*`: `Err` erasure, stack promo, int narrowing, spec/fusion) | Medium | Yes | ✅ Complete |
| **Wave 5** | FIR 3.3 (CoW `Own<T>` → Lean `inductive`) + `sal emit quint` & `sal test --replay` | Med–Hard | Yes | ✅ Complete |
| **Wave 6** | Lean-4 2-state signed RC (`+rc` local / `-rc` atomic MT via $O(\Delta)$ `mark_shared`) | Hard | Phase 3 | Planned |
| **Wave 7** | Stackless `may_suspend` fibers, `EpochWake`, `parMapOrdered`/`parFold`, DST host | Hard | Phase 3 | Planned |
## Fast-Path Firewall & Compile-Speed Invariants

Every wave above must preserve SAL's sub-second dev loop:

- **Zero-touch `sal check`:** FIR 3.1–3.3, SMT/Lean, Quint extraction, and Wave 4 thinning passes never run during `sal check`.
- **Two-speed pipeline:** Dev loops (`sal check`, `sal run`, `sal test`, plain `sal build`) run zero solvers; consuming an existing `.facts` file is an `O(1)` hash lookup per function.
- **Bounded-depth passes:** Specialization (`<= 60` MIR stmts on literal constants), range re-walks (`<= 40` stmts, depth `<= 2`), and `may_suspend` lowering (skipped in `O(1)` for pure functions) forbid unbounded global fixed-point loops.
- **Hard CI speed budgets:** Cold `sal check --stdlib` stays `<= 25 ms`, 1M-line `sal check` stays `>= 2.0M L/s`, and plain dev builds stay within `<= 5%` variance in `ci_budgets.rs` / `benchmarks/scale_1m.py`.

[Multi-target `--proofs` plan](MULTI_TARGET_PROOFS_PLAN.md) · [Systems architecture plan](SYSTEMS_ARCHITECTURE_PLAN.md) · [Roadmap](../ROADMAP.md) · [Documentation hub](../README.md)

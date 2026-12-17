<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Safety Drives Speed — Proven Efficiency Ledger

SAL’s core engineering thesis: **making entire bug classes impossible at compile time unlocks optimizations that unsafe or loosely-constrained languages cannot legally perform** — producing binaries that are simultaneously **safer, smaller, and faster** than unchecked code.

> **Maintenance rule (enforced by `AGENTS.md`):** Every time a new optimization relies on a SAL safety guarantee, impossibility rule, or formal proof, add a numbered entry here with its **What SAL makes impossible**, **Optimization unlocked**, **Proof & verification**, and **Measured evidence**.

---

## 1. Purity (`effects none`) + MVS → `noalias` / `readonly`, Zero-Alloc & Zero-Runtime Portability

- **What SAL makes impossible:** Hidden I/O, global mutable state, data races, pointer aliasing across `read`/`edit`/`take` parameters, GC pauses, implicit heap allocations, and exception unwinding tables in pure kernels.
- **Optimization unlocked:** Every aggregate parameter in pure SAL emits LLVM `noalias` + `readonly` (for `read` params) and `dereferenceable(N)`, enabling cross-helper scalar promotion, dead-load elimination, and stack-allocated zero-heap kernels. The exact same unmodified LLVM IR compiles natively to ARM64, x86-64, WASM, and bare-metal 32-bit RISC-V microcontrollers with zero runtime linkage.
- **Proof & verification:** [`proofs/SAL/MvsMemory.lean`](../../proofs/SAL/MvsMemory.lean) (0 `sorry`, standard axioms only), `crates/sal-native/tests/mir_llvm_parity.rs`, `crates/sal-native/tests/llvm_redteam.rs`, and live hardware parity on Apple Silicon ARM64, Linux x86-64, and ESP32-P4 (all producing exact 10M checksums `46874998` / `26875002`).
- **Measured evidence:** `worth-signal/src/kernel/` runs with **0 heap allocations** (`alloc = 0`) vs. Rust’s 2 heap `Vec` allocations per `extend_cone` call and **44% smaller `__TEXT`** (`3,428 B` vs. `6,148 B`). On **ESP32-P4** (rev 1.3, 360 MHz `rv32imafc`, `esp-clang 20.1.1 -O3`), `worth-authz` compiles to **`1,772 B` `.text`**, `0 B` `.data`/`.bss`, at **82.0 ns/check** (29.5 cycles/check; `12.20M checks/sec` const, `5.07M checks/sec` dyn).

---

## 2. `WideInt` Interval, Field, Call-Site & Pre-Loop Safe-Bound Versioning

- **What SAL makes impossible:** Silent integer overflow, out-of-range casts, out-of-bounds shifts, divide-by-zero wraparound (even in `--release`), and hidden aliased writes to untracked record locals (under MVS, fields change only via writes rooted at that local or explicit `edit` lending).
- **Optimization unlocked** (`crates/sal-native/src/llvm/range.rs`, `range_field.rs`, `range_refine.rs`, `range_loop.rs`, `checked.rs`):
  1. Inter-procedural exact `WideInt` interval tracking with `edit` escape analysis and tight bitwise/remainder bounds (`&`, `|`, `^`, `>>`, `%` — e.g., `x & 31`, `(x >> 59) + 16`, `(x & 1023) % 32` all fit `0..32`).
  2. Branch-edge condition refinement (`if`/`else`, `while`, `and`/`or`, `TrapIf`) and `for i in 0..sliceLength(s)` bounds elision.
  3. Path-keyed record-field facts (`plan.last`, `ring.cap`) and memoized call-site re-walking of small callees (≤ 40 statements, ≤ 2 calls deep).
  4. Inductive loop-head preservation (intersecting entry facts with one body iteration, including nested record returns; changing or escaped roots lose the old bound).
  5. Pre-loop safe-bound versioning (`forfast` trap-free copy + `forchecked` fallback) for single-, multi-arm-, reset-, and separate-drift accumulators (e.g., `worth-signal`’s conservative step of 271; `nearMax` guards `end <= 133` and traps on iteration 135).
  6. Unsigned `udiv`/`urem` lowering when ranges prove `lhs >= 0` and `rhs > 0`, plus wrapping-sum rewrites for proved-safe `(a - b) == c` comparisons.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` and `crates/sal-native/tests/llvm_range_fields.rs` (JIT and LLVM `-O3`/`-Oz` positive + negative tests verifying `Int::MAX` trip counts, escaped/mutated fields, reassigned temps, negative dividends, and `MIN / -1` still trap).
- **Measured evidence:** Eliminates 100% of hot-loop overflow and shift checks in `worth-authz` while trapping cleanly on `oracleCharge(-1, 0, 0)` and `Int::MAX`; yields **0** trap branches in pre-opt fast copies of `worth-signal`’s `benchMarks`, `benchCheck`, and `benchSwapRemove`.

---

## 3. Pure, Proved Trap-Free Counted `for` Loops → Safe 4× Unrolling at `-O3`

- **What SAL makes impossible:** Hidden side effects, panics, unwinding, or surprise early exits inside a guarded pure `forfast` loop.
- **Optimization unlocked:** `crates/sal-native/src/llvm/control.rs` attaches uniform `!llvm.loop` (`llvm.loop.unroll.count = 4`) on proved trap-free `forfast` loops at `--release` (`-O3` only, never `--size`). On Linux x86-64 release object builds, the driver requests `-mllvm -disable-lsr` (falling back cleanly if rejected) so carried-record dispatch loops (`worth-authz`) and scalar ring windows (`worth-signal`) stay unrolled without extra counters.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs`, 17,757/17,757 exhaustive differential oracle cases, and exact 10M checksums (`46874998` / `26875002`) against Worth v2 Rust.
- **Measured evidence:** Drives `worth-authz` (10M checks, median of 5, `e08c88a`) to **`0.48×–0.59×`** const / **`0.72×–0.79×`** dyn on ARM64 and **`0.43×`** const / **`0.57×`** dyn on x86-64 vs. `rustc -O` (see summary table below).

---

## 4. Exhaustive `choice` & `Bool` Matching → LLVM `switch` + `unreachable` & Affine Arithmetic

- **What SAL makes impossible:** Missing match arms or invalid discriminant tags on closed `choice` and `Bool` types (with foreign `Bool` words canonicalized at every FFI boundary; see Entry 11).
- **Optimization unlocked:** `crates/sal-native/src/llvm/control.rs` emits dense LLVM `switch` instructions with an `unreachable` default instead of linear `if`-chains, and lowers constant-writing exhaustive enum matches (`c == a * tag + b`) directly to straight-line integer arithmetic (`emit_affine_match`).
- **Proof & verification:** [`proofs/SAL/Choice/MatchModel.lean`](../../proofs/SAL/Choice/MatchModel.lean), `crates/sal-native/tests/llvm_range_elision.rs` (`affine_enum_encodings_lower_to_arithmetic`), `crates/sal-native/tests/llvm_redteam.rs`, and `crates/sal-native/tests/cranelift_bool_ffi.rs`.
- **Measured evidence:** Cut ARM64 `worth-authz` dynamic ratio from `1.41× → 1.09×` (prior to 4× unroll) and eliminated jump tables on `encodeView` / `encodeAccess`.

---

## 5. Trap-Safe If-Conversion, Branchless `select` & Certified `nsw`/`nuw` + `!range` Metadata

- **What SAL makes impossible:** Speculating a potentially trapping expression across a branch, propagating uninitialized `Option` payload lanes, or attaching `nsw`/`nuw`/`!range` to unproved arithmetic or untrusted memory.
- **Optimization unlocked:**
  1. `crates/sal-native/src/llvm/select.rs` if-converts pure scalar, small-`Option` (≤ 32 B register payload, normalizing inactive `None` lanes to zero), tag-test, literal-table, and integer extrema (`llvm.{s,u}{min,max}`) diamonds into branchless `select` instructions only when every sub-expression is proved safe at the predecessor (speculated integer arithmetic stays wrapping so taken-edge proofs never poison untaken lanes).
  2. `crates/sal-native/src/llvm/checked.rs` emits `nsw`/`nuw` on non-speculated range- or certificate-proved ops.
  3. `crates/sal-native/src/llvm/bitwise.rs` attaches `!range` to `ctpop`/`ctlz`/`cttz` counts, and `crates/sal-native/src/llvm/view.rs` attaches non-negative `!range !{i64 0, i64 -9223372036854775808}` to C-validated slice lengths.
- **Proof & verification:** `crates/sal-cli/tests/llvm_select_and_slice_elide.rs` (speculation preserves untaken traps across JIT, LLVM `-O3`/`-Oz`, and AOT), `crates/sal-cli/tests/llvm_knockout1.rs` (wide `Option<UInt128>` `select` and `-Werror` clang builds at `-O3`/`-Oz`), and `crates/sal-native/tests/llvm_range_elision.rs`.
- **Measured evidence:** Verified branchless `select`, `llvm.{s,u}{min,max}`, `nsw`/`nuw`, and `!range` IR emission at `-O3` and `-Oz` with zero speculative traps across parity harnesses.

---

## 6. Structural Equality + Compact 1/2/4-Byte Layout + Typed SSA Returns

- **What SAL makes impossible:** Uninitialized-byte UB from raw `memcmp` over struct/choice padding (equality and hashing are strictly structural via `__sal_eq_<T>` / `__sal_hash_<T>`) and indirect closure ABI mismatches (closures lower to direct monomorphized calls).
- **Optimization unlocked:**
  1. Natural 1/2/4-byte layout across MIR, LLVM, Cranelift JIT/AOT, and WASM shrinks `FieldBits` `24 B → 3 B`, `FieldPolicy` `16 B → 8 B`, `PolicyFold` `24 B → 12 B`, and `Array<FieldPolicy, 8>` `128 B → 64 B` (one L1 cache line).
  2. Internal helpers returning plain `1..=16 B` records/choices merge fields before packing into direct typed LLVM struct returns (`llvm/small_ret.rs`) with zero `%sret` or staging `memcpy`.
  3. Definite-assignment analysis (`zero_store_is_dead`) skips redundant `$br` `llvm.memset` stores before exhaustive branches.
- **Proof & verification:** `crates/sal-native/tests/compact_layout.rs`, `crates/sal-native/tests/llvm_small_ret.rs`, and `crates/sal-native/tests/llvm_range_elision.rs` (full JIT/LLVM/AOT/WASM parity).
- **Measured evidence:** Eliminated ARM64 `#256`/`#65536`/`#257` bitmask packing and removed all stack spills in `_benchAuthzHotLoop`.

---

## 7. Kernel-Certified Contract, `f$proved` Call-Site, Body-Site & `certified-byte` Check Elision

- **What SAL makes impossible:** Spec-to-code drift, stale or forged proof reuse, eliding an unaligned site, or dropping `requires` on exported entry points.
- **Optimization unlocked** (`crates/sal-mir/src/mir/sites.rs`, `crates/sal-mir/src/elide/`, `crates/sal-native/src/llvm/proof_seam.rs`; see [Formal Verification](FORMAL_VERIFICATION.md) and [Proof-Carrying Compilation](../papers/PROOF_CARRYING_COMPILATION.md) for prover internals):
  1. **Contract & `f$proved` call-site elision:** `sal build --release --proofs` drops certified `ensures` and all-call-site-certified internal `requires`. When a callee still has unproved callers (such as multi-export objects), it emits an internal `f$proved` clone so certified call sites jump to the unchecked clone while unproved and exported callers keep the checked entry.
  2. **Exact body-site elision:** On verified HMAC, transitive `FIR` hash, and exact `SiteId`/`SiteKind` alignment, certified overflow, cast, `/` & `%`, shift/rotate, array, and slice bounds checks (including Houdini-inductive `for`-loop sites) emit plain instructions; any mismatch fails closed.
  3. **`certified-byte` range feedback:** A cast certified to fit `UInt8` receives a signed `certified-byte` fact, letting `range.rs` intersect that matched cast with `0..=255` to unlock further loop versioning.
- **Proof & verification:** [`proofs/SAL/Prove/CheckElisionSoundness.lean`](../../proofs/SAL/Prove/CheckElisionSoundness.lean), [`proofs/SAL/Prove/ProofCacheSoundness.lean`](../../proofs/SAL/Prove/ProofCacheSoundness.lean), `models/sal_proof_cache.qnt`, `crates/sal-native/tests/llvm_proved_elision.rs`, `crates/sal-native/tests/llvm_proved_calls.rs`, `crates/sal-cli/tests/prove_cli.rs`, `crates/sal-cli/tests/prove_loop_cli.rs`, and `crates/sal-cli/tests/worth_authz_lean_prove.rs`.
- **Measured evidence:** `worth-authz` certifies **36/36 theorems → 39/39 obligations at `kernel` trust** (~4.3 s cold, ~160 ms cached). `worth-signal` court certifies **184/184 at `kernel` trust in 7.3 s** (263/391 proved, 224 `kernel`, with all 6 benches). Contract elision measured **~10% faster** on `worth-signal/src/kernel/` (`387.8 ns → 347.2 ns`); body-site + `f$proved` elision shed 4 checks from `benchWindow` (`0.93 → 0.83 ns/iter`, **`1.05×`** `rustc -O` / **`0.92×`** overflow-checked, vs. `0.99×` for hand-written trap-free IR) and brought multi-export `allx` (`check` `0.97× → 0.74×`, `window` `1.37× → 1.06×`) to match solo builds.

---
## 8. MVS Zero-Copy Parameters + Entry Tree-Shaking → Inlining Without the Multi-Export Cliff & `--size` Below `--release`

- **What SAL makes impossible:** Aliasing between a `read` aggregate and anything the callee writes, or unknown external callers of `internal` helpers outside `--entry`.
- **Optimization unlocked** (`crates/sal-native/src/llvm/inline.rs`):
  1. **`-O3`:** Non-recursive `internal` loop helpers with ≤ 4 MIR call sites are `alwaysinline`, eliminating the multi-export inlining cliff (`extendCone`).
  2. **`-Oz` (`--size`):** Tiny loop-free helpers (≤ 24 MIR nodes) are `alwaysinline`, removing by-pointer staging/call/reload sequences that cost more bytes than the helper body while avoiding `-Os`’s 11% average code growth.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` (`few_call_site_loop_helpers_are_always_inlined_at_o3`) and `crates/sal-native/tests/llvm_readonly_params.rs`.
- **Measured evidence (`worth-signal`, Apple Silicon, 1M iters, median of 7; `rustc -O3 -C panic=abort` = `306 ns/iter`):** Beside `oracleCone`, speed improved `515 → 371 ns/iter` (beside all 12 oracles: `447 → 368 ns/iter`). `--size` solo `__TEXT` shrank **`4,164 B → 3,136 B`** (below `--release` at `3,428 B`, speed `975 → 767 ns/iter`), and all-13-exports `--size` shrank **`9,092 B → 8,104 B`** vs. Rust `-Oz` `13,416 B`.

---

## 9. Closed-World Slice Provenance & Plain-Data Repetition → Zero-Runtime Slices & `[0; N]` `memset`

- **What SAL makes impossible:** Hidden `List` backing behind a `Slice<T>` in modules that never slice a `List`, and aliasing through `[value; count]` (evaluated once; restricted to plain non-owning data).
- **Optimization unlocked:** When `sal_mir::mir::module_slices_lists` is false, `llvm/view.rs` lowers `sliceGet` to a direct load behind a `list`-word trap, dropping `sal_rt_list_get` and `sal_rt_take_arith_error`. In `llvm/array.rs`, all-zero `[value; count]` literals emit one `llvm.memset` (other uniform literals emit one fill loop), and `arraySet` copy-out sequencing checks `arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)` without a staging copy.
- **Proof & verification:** `crates/sal-native/tests/llvm_zero_runtime_slices.rs` (links without `libsal_rt.a`; list-backed views and OOB indices still trap), `crates/sal-cli/tests/array_repeat_parity.rs`, and `crates/sal-burnin/tests/array_repeat_interp.rs`.
- **Measured evidence:** `sal build --release --entry oracleCone kernel.sal` leaves zero `sal_rt_*` undefined symbols (`6,300 B` `__TEXT`, only `_abort`, `_bzero`, `_memcpy`); `[0; 128]` emits one `1,024 B` `llvm.memset` instead of 128 stores.

---

## 10. Exclusive `edit` Places → Zero-Copy Nested `arrayGet`, No Defensive Snapshots & Direct Leaf `arraySet`

- **What SAL makes impossible:** Unseen writes to an array local (no raw pointers, no interior mutability, defunctionalized closures with explicit `edit` captures) or nested `edit` aliasing on the same mutable root.
- **Optimization unlocked:**
  1. **Projected element reads:** Read-only chains of locals, `read` params, `.field`, and `arrayGet` lower to one checked `getelementptr` chain (`llvm/expr.rs`, `llvm/array.rs`) with zero stack temporary or `memcpy`.
  2. **No defensive snapshot:** `sal-mir/src/mir/array_get.rs` skips snapshotting `a` ahead of an effectful index whenever the index cannot write `a`’s root (retaining snapshots on self-mutating indices or nested reads ahead of effectful indices).
  3. **Direct leaf `arraySet`:** For `arraySet(edit store.pageEntries[p], slot, val)`, LLVM recognizes the matching source/destination, frozen outer index, and final use, addressing the leaf directly with checked GEPs instead of copying a row out and back.
- **Proof & verification:** `crates/sal-native/tests/llvm_zerocopy_index.rs` (zero `llvm.memcpy` on 2-D/3-D reads, self-indexing, and indexed leaf writes; outer OOB traps before inner calls, inner OOB leaves memory unchanged at `-O3`/`-Oz`) and `crates/sal-cli/tests/zerocopy_index_parity.rs` (JIT/LLVM/AOT/WASM/Lean parity).
- **Measured evidence:** Pre-opt IR copies dropped `64 B → 0 B` for self-indexing, `18,688 B → 256 B` for effectful-index 2-D reads (`Array<Array<Int, 32>, 72>`), and **3 × 256 B `llvm.memcpy` → 0** for 128×32 `Int` indexed `arraySet`; `worth-signal`’s `pagedFind`/`pagedEntry`/`pagedLength` emit **0** `memcpy`.

---

## 11. C-ABI MVS Boundary Hardening & Exported Slice Entry Wrappers

- **What SAL makes impossible:** Foreign C callers silently breaking MVS aliasing, passing null/negative-length/list-tagged slice descriptors, or injecting non-canonical `Bool` bytes (`2`, `255`) into exhaustive matches — without imposing wrapper overhead on internal SAL-to-SAL calls.
- **Optimization unlocked:** `crates/sal-native/src/llvm/slice_entry.rs` splits exported slice-taking functions into an unattributed public C entry wrapper and a private `.sal.body.*` implementation carrying full `noalias`/`readonly` attributes. The wrapper checks fixed-object non-nullness, `len >= 0`, `list == 0`, nonempty non-null base, checked stride/end overflow, and pairwise overlap against every `edit` span once at the FFI edge; internal SAL callers jump straight to `.sal.body.*` with zero wrapper checks. Every native backend also canonicalizes foreign `Bool` loads (`!= 0`) at FFI boundaries so internal `switch` + `unreachable` stays sound.
- **Proof & verification:** `crates/sal-cli/tests/llvm_slice_entry.rs` (foreign null, negative-length, list-tagged, and overlapping `edit` slices trap even on proved bodies; read-only overlap succeeds), `crates/sal-cli/tests/fir2_mutable_slice_cli.rs`, `crates/sal-native/tests/rt4_ffi_hardening.rs` (record/array/`edit`/`sret` `Bool` bytes `2`/`255` and negative foreign slices on LLVM `-O3`/`-Oz` and Cranelift AOT), and `crates/sal-native/tests/cranelift_bool_ffi.rs`.
- **Measured evidence:** In `crates/sal-mir/src/elide/body.rs` and `crates/sal-native/src/llvm/proof_seam.rs` tests, C-entry validation runs once in the wrapper (`icmp slt`, `icmp ne`, `icmp eq`) while the proved `.sal.body.*` implementation emits **0** descriptor checks and **0** bounds traps on certified accesses.

---
## 12. Shared Proof Seam (10/10 Targets), Proved-Total `abort` Elimination & WASM `--proofs`

- **What SAL makes impossible:** Divergent elision logic across backends, dropping trap handlers on functions with unproved sites, or inflating WASM linear memory on zero-alloc kernels.
- **Optimization unlocked:** `crates/sal-mir/src/elide/` (`mod.rs`, `contracts.rs`, `body.rs`, `total.rs`) performs fail-closed `ProvedFacts` linking once in `SAL-MIR` and feeds **all 10 targets** (LLVM, Cranelift JIT/AOT, WASM/web, C11, Rust, Swift 6, Kotlin, ES2022 JS, PLC ST, WGSL). When every obligation in a function is certified, `elide/total.rs` marks `ProofLink::is_total`, eliminating cold trap/`abort` blocks; WASM `--proofs` elides certified checks with zero static memory growth.
- **Proof & verification:** `crates/sal-mir/src/elide/`, `crates/sal-cli/tests/ci_budgets/proofs_total.rs`, and `crates/sal-cli/tests/ci_budgets/proofs_wasm.rs`.
- **Measured evidence:** Proved-total `abort` elimination shrinks `-O3` `.o` size by **`-7.3%`** and `--size` `.o` size by **`-8.8%`**. WASM `--proofs` shrinks `proofs_math.sal` from **`5,005 → 1,643 B` (`-67%`)** and `kernel.sal` from **`1,352 → 993 B` (`-26%`)** with **`0 B` static memory delta**.

---

## 13. Wave 4 Bounded Release Passes & Fast-Path Firewall

- **What SAL makes impossible:** Dev-loop latency regressions from release optimizers, unbounded global fixed-point compile stalls, exported ABI breaks, or unsound loop fusion across potential traps.
- **Optimization unlocked** (`crates/sal-mir/src/opt.rs`, `crates/sal-mir/src/opt/`): Six bounded, fail-closed `SAL-MIR` passes run strictly behind the **Fast-Path Firewall** (`ThinProfile::thins()` — active only under `--release`, `--size`, or `--proofs`, never in `sal check`, `sal run`, `sal test`, or plain dev builds):
  1. **`variant_thin` (4A, `--proofs`):** prunes dead `Err`/`None` arms, unboxes internal always-`Ok`/`Some` helpers, and erases single-variant internal choices while re-anchoring certificates.
  2. **`stack_promo` (4B):** promotes non-escaping plain `Own<T>` and bounded straight-line scalar `List<T>`/`Bytes` locals onto the stack, unlocking zero-heap runtime stripping when no heap traffic remains.
  3. **`excl_cow` (4B-2):** proves single-function `Exclusive` (`rc == 1`) `Own<T>` boxes so consuming `unbox(take b)` detaches children in place without `sal_rt_own_make_unique`.
  4. **`int_narrow` (4C):** narrows locals, `for` counters, and private record fields via bounded `WideInt` intervals.
  5. **`specialize` (4D):** clones small internal callees (`<= MAX_SPEC_STMTS`) per distinct literal constant argument (`Bool`, `Int*`, unit-only `choice` tags) up to `MAX_SPEC_CLONES`.
  6. **`fuse` (4D, `--proofs`):** fuses adjacent pure producer-consumer `ForRange` loops over a local scalar `Array<T, N>` when every site is certified (`ProofLink::nodes` + `ProofLink::is_total`), eliminating the intermediate array.
- **Proof & verification:** Every pass re-verifies `SAL-MIR` (`verify_mir`) and rolls back on failure; dev-path isolation and release budgets are enforced by `crates/sal-cli/tests/ci_budgets.rs` (`ThinProfile::thins()`).
- **Measured evidence:** Zero compile-time overhead on dev `sal check`/`run`/`test`; `--release`/`--size`/`--proofs` builds shrink code and eliminate redundant runtime calls while preserving bit-identical parity.

---

## Current Benchmark Summary

| Suite & Target | Metric | SAL (`--release` / `--proofs`) | Baseline (`rustc -O` unless noted) | Ratio / Notes |
| --- | --- | --- | --- | --- |
| `worth-authz` · ARM64 Const | 10M checks (med. 5) | `5.68–7.24 ms` (`1,600 B` `__TEXT`) | `11.84–12.20 ms` | **`0.48×–0.59×`** (up to 2.1× faster; `e08c88a`) |
| `worth-authz` · ARM64 Dyn | 10M checks (med. 5) | `12.94–14.29 ms` | `18.08–18.13 ms` | **`0.72×–0.79×`** (27%–39% faster; `e08c88a`) |
| `worth-authz` · x86-64 Const | 10M checks (med. 5) | `6.61 ms` (`1,676 B` `__TEXT`) | `15.51 ms` | **`0.43×`** (2.3× faster; `e08c88a`) |
| `worth-authz` · x86-64 Dyn | 10M checks (med. 5) | `18.84 ms` (`8,259 B` `__TEXT`) | `33.27 ms` | **`0.57×`** (77% faster; `e08c88a`) |
| `worth-authz` · ESP32-P4 | 360 MHz `rv32imafc` | `82.0 ns/check` (`1,772 B` `.text`) | `0 B` `.data`/`.bss` | `12.20M/s` const, `5.07M/s` dyn (29.5 cycles) |
| `worth-signal` · `window` (ARM64) | Solo / `allx` (`--proofs`) | `0.83 ns/iter` | vs. `rustc -O` / `overflow-checks=on` | **`1.05×`** (`allx` `1.06×`) / **`0.92×`** |
| `worth-signal` · `check` (ARM64) | Solo / `allx` (`--proofs`) | `0.71 ns/iter` (`allx`) | vs. `rustc -O` / `overflow-checks=on` | **`0.75×`** (`allx` `0.74×`) / **`0.93×`** |
| `worth-signal` · `swap_remove` | Solo (`--proofs`) | median of 7 | vs. `rustc -O` / `overflow-checks=on` | **`0.96×`** / **`0.77×`** |
| `worth-signal` · `marks` | Solo (`--proofs`) | median of 7 | vs. `rustc -O` / `overflow-checks=on` | **`0.45×`** / **`0.49×`** |
| `worth-signal` · `hot_loop` | Solo (`--proofs`) | median of 7 | vs. `rustc -O` / `overflow-checks=on` | **`0.43×`** / **`0.43×`** |
| `worth-signal` · `cone` | Solo (`--proofs`) | median of 7 | vs. `rustc -O` / `overflow-checks=on` | **`0.47×`** / **`0.45×`** |
| `worth-signal` · Size (`--size`) | Solo / 13 exports `__TEXT` | `3,136 B` / `8,104 B` | `3,428 B` (`--release`) / `13,416 B` (Rust `-Oz`) | `alloc = 0`; `--size` smaller than `--release` |
| `proofs_total` · Native `.o` | `-O3` / `--size` (`--proofs`) | **`-7.3%`** / **`-8.8%`** `.o` size | vs. unproved `-O3` / `--size` | Proved-total `abort` elimination (`elide/total.rs`, `ci_budgets.rs`) |
| `proofs_wasm` · WASM `.wasm` | `proofs_math` / `kernel` (`--proofs`) | `1,643 B` / `993 B` | `5,005 B` / `1,352 B` (unproved) | **`-67%`** / **`-26%`**, `0 B` static mem delta (`ci_budgets.rs`) |

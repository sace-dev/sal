# Safety Drives Speed — Proven Efficiency Ledger

SAL’s core engineering thesis: **making entire bug classes impossible at compile time unlocks optimizations that unsafe or loosely-constrained languages cannot legally perform** — producing binaries that are simultaneously **safer, smaller, and faster** than unchecked code.

> **Maintenance rule (enforced by `AGENTS.md`):** Every time a new optimization is discovered that relies on a SAL safety guarantee, impossibility rule, or formal proof, add a numbered entry here with its **safety guarantee**, **compiler optimization**, **soundness proof / regression test**, and **measured evidence**.

---

## 1. Purity (`effects none`) + Mutable Value Semantics (MVS) → `noalias` / `readonly` & Zero-Alloc Kernels

- **What SAL makes impossible:** Hidden I/O, global mutable state, data races, and pointer aliasing across `read`/`edit`/`take` parameters.
- **Optimization unlocked:** Every aggregate parameter in pure SAL emits LLVM `noalias` + `readonly` (for `read` params) and `dereferenceable(N)`, enabling cross-helper scalar promotion, dead-load elimination, and stack-allocated zero-heap kernels.
- **Proof & verification:** `proofs/SAL/MvsMemory.lean` (0 `sorry`, standard axioms only), `crates/sal-native/tests/mir_llvm_parity.rs`, and `crates/sal-native/tests/llvm_redteam.rs`.
- **Measured evidence:** `worth-signal/src/kernel/` runs with **0 heap allocations** (`alloc = 0`) vs. Rust’s 2 heap `Vec` allocations per `extend_cone` call, and **44% smaller `__TEXT`** (`3,428 B` vs. `6,148 B`).

---

## 2. Checked Arithmetic + Sound Value-Range & Pre-Loop Safe-Bound Versioning

- **What SAL makes impossible:** Silent integer overflow, out-of-range casts, out-of-bounds shifts, and divide-by-zero wraparound — even in `--release` builds (unlike `rustc -O`, which disables overflow checks by default).
- **Optimization unlocked:** Because traps are explicit and semantics are pure, `crates/sal-native/src/llvm/range.rs`, `range_refine.rs`, and `range_loop.rs` prove trap-freedom statically via:
  1. Inter-procedural exact `i128` interval tracking (with escape analysis for `edit` parameters),
  2. Branch-edge condition refinement (`if`/`else`, `while`, short-circuit `and`/`or`, and `TrapIf` fallthrough),
  3. `for i in 0..sliceLength(s)` slice bounds-check elision, and
  4. Pre-loop safe-bound versioning for bounded accumulators (`forfast` trap-free copy + `forchecked` slow-path fallback when runtime bounds exceed `end_max`).
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` (positive + negative tests confirming huge bounds `Int::MAX`, unguarded shifts, mutated `edit` locals, and `sliceGet(s, i + 1)` still trap).
- **Measured evidence:** Eliminates 100% of hot-loop overflow and shift checks in `worth-authz` while trapping cleanly on adversarial inputs (`oracleCharge(-1, 0, 0)`, `Int::MAX`).

---

## 3. Pure, Proved Trap-Free Counted `for` Loops → Safe 4× Unrolling at `-O3`

- **What SAL makes impossible:** Hidden side effects, panics, unwinding, or surprise early exits inside a guarded pure `forfast` loop.
- **Optimization unlocked:** Because SAL proves the `forfast` copy is pure and trap-free, `crates/sal-native/src/llvm/control.rs` attaches `!llvm.loop` (`llvm.loop.unroll.count = 4`) at `--release` (`-O3` only, never `--size`). LLVM collapses loop overhead and folds branches across adjacent iterations.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_elision.rs` + 17,757/17,757 exhaustive differential oracle cases + exact 10M checksums (`46874998` / `26875002`) against Worth v2 Rust.
- **Measured evidence (`worth-authz`, 10M checks, median of 5, `sace-dev/sal` `e08c88a`):**
  - **ARM64 Const:** `5.68–7.24 ms` vs. `rustc -O` `11.84–12.20 ms` (**`0.48×–0.59×`, up to 2.1× faster**), `__TEXT` **`1,600 B`** (same as Rust, 160 B smaller total).
  - **ARM64 Dynamic:** `12.94–14.29 ms` vs. `rustc -O` `18.08–18.13 ms` (**`0.72×–0.79×`, 27%–39% faster**).
  - **x86-64 Const:** `6.61 ms` vs. `rustc -O` `15.51 ms` (**`0.43×`, 2.3× faster**), `__TEXT` shrank `3,464 B → 1,676 B`.
  - **x86-64 Dynamic:** `18.84 ms` vs. `rustc -O` `33.27 ms` (**`0.57×`, 77% faster**), `__TEXT` shrank `9,504 B → 8,259 B`.

---

## 4. Exhaustive `choice` & `Bool` Matching → LLVM `switch` + `unreachable` & Affine Arithmetic

- **What SAL makes impossible:** Missing match arms or invalid discriminant values on closed `choice` and `Bool` types.
- **Optimization unlocked:** `crates/sal-native/src/llvm/control.rs` emits dense LLVM `switch` with an `unreachable` default (instead of linear `if`-chains with fake fallthrough) and lowers constant-writing exhaustive enum matches (`c == a * tag + b`) directly to straight-line integer arithmetic (`emit_affine_match`).
- **Proof & verification:** `proofs/SAL/Choice/MatchModel.lean` + `crates/sal-native/tests/llvm_range_elision.rs` (`affine_enum_encodings_lower_to_arithmetic`). The `unreachable` default is sound only while every `Bool` is `0` / `1`. Every native backend canonicalizes foreign words with `!= 0` at the FFI edge: exported parameters, extern results, and `edit Bool` places an extern wrote. The coverage is LLVM in `llvm_redteam.rs` (`p2_3_…`) and Cranelift JIT / AOT in `crates/sal-native/tests/cranelift_bool_ffi.rs`. Before that fix, a C caller passing `2` fell off the exhaustive match.
- **Measured evidence:** Cut ARM64 `worth-authz` dynamic ratio from `1.41× → 1.09×` (before 4× unroll) and eliminated jump tables on `encodeView` / `encodeAccess`.

---

## 5. Structural Equality + Compact 1/2/4-Byte Layout + Typed SSA Returns

- **What SAL makes impossible:** Uninitialized-byte UB from raw `memcmp` over struct/choice padding (equality and hashing are strictly structural via generated `__sal_eq_<T>` / `__sal_hash_<T>`), and indirect function-pointer ABI mismatches (closures lower to direct monomorphized calls).
- **Optimization unlocked:**
  1. Natural 1/2/4-byte layout across MIR, LLVM, Cranelift JIT/AOT, and WASM (`Bool`/tags/`Int8`/`UInt8` = 1 B, `Int16`/`UInt16` = 2 B, `Int32`/`UInt32`/`Float32` = 4 B), shrinking `FieldBits` `24 B → 3 B`, `FieldPolicy` `16 B → 8 B`, `PolicyFold` `24 B → 12 B`, and `Array<FieldPolicy, 8>` `128 B → 64 B` (1 L1 cache line).
  2. Internal helpers returning plain `1..=16 B` records/choices emit direct typed LLVM struct returns (`{ i8, i8, i8 }`, `{ i8, i8 }`, `{ i8, i32 }`, `{ i8, i8, i32 }`) in `crates/sal-native/src/llvm/small_ret.rs` with zero `%sret` or staging `memcpy`.
  3. Definite-assignment analysis (`zero_store_is_dead`) skips redundant `$br` `llvm.memset` stores before exhaustive branches.
- **Proof & verification:** `crates/sal-native/tests/compact_layout.rs`, `crates/sal-native/tests/llvm_small_ret.rs`, `crates/sal-native/tests/llvm_range_elision.rs` (full JIT/LLVM/AOT/WASM parity).
- **Measured evidence:** Eliminated ARM64 `#256`/`#65536`/`#257` bitmask packing and removed all stack spills in `_benchAuthzHotLoop`.

---

## 6. Zero Runtime / Zero GC / Zero Unwind Core → Native Cross-Architecture Portability

- **What SAL makes impossible:** Hidden GC pauses, implicit heap allocations, or C++/Rust-style exception unwinding tables in pure kernels.
- **Optimization unlocked:** The exact same unmodified LLVM IR compiles natively to ARM64, x86-64, WASM, and bare-metal 32-bit RISC-V microcontrollers with zero runtime linkage.
- **Proof & verification:** Live hardware verification on Apple Silicon ARM64, Linux x86-64, and ESP32-P4 (rev 1.3, 360 MHz `rv32imafc`), all producing exact 10M checksums `46874998` and `26875002`.
- **Measured evidence (ESP32-P4, 360 MHz single core, `esp-clang 20.1.1 -O3`):** **`1,772 B` `.text`**, `0 B` `.data`/`.bss`, **82.0 ns/check (`12.20M checks/sec` const, `5.07M checks/sec` dyn)** — 29.5 CPU cycles per full Worth authz check.

---

## 7. First-Class `law` + `sal prove` → Kernel-Checked Proofs → Certified Contract Elision

- **What SAL makes impossible:** Spec-to-code drift between formal proofs and compiled code, silent solver axioms (`bv_decide`/`native_decide`), stale proofs silently reused after an edit, and runtime contract overhead once certified.
- **Optimization unlocked:** Pure `effects none` SAL lowers through shared `FIR` (`crates/sal-mir/src/fir/`) to Lean 4.36, where Lean’s kernel proves trap-freedom, `ensures`, and `law` theorems directly (verified by `lake exe sal-axiom-audit` allowing only `{propext, Classical.choice, Quot.sound}`). `sal prove --lean --emit-facts f.facts` (`crates/sal-prove`) records every proved site with the SHA-256 of the function’s canonical `FIR` and all transitive callees (`crates/sal-mir/src/facts.rs`); `sal build --release --proofs f.facts` drops each `ensures` clause whose sites are all certified (Lean kernel / Tier 0), and each `requires` clause of an internal (non-`--entry`) function whose every call site is certified, before `SAL-MIR` lowering (`crates/sal-native/src/llvm/elide.rs`). It fails closed: a recomputed hash that differs (any edit to the function or a callee) elides nothing for that function, exported `requires` are always kept, and two-solver SMT facts elide only with `--elide=smt`.
- **Proof & verification:** `crates/sal-native/tests/llvm_proved_elision.rs` (`TRAP_CONTRACT` branches **2 → 1** with valid facts; stale / forged hashes, exported `requires`, unproved call sites and SMT-only facts keep every check; elided and checked builds agree on the JIT), `crates/sal-cli/tests/prove_cli.rs` (`prove --lean --emit-facts` → `build --release --proofs` end to end; a one-line edit makes the facts stale), `crates/sal-cli/tests/worth_authz_lean_prove.rs` (**36/36 `worth-authz` theorems**, 0 `sorry`, std3 axioms only; `sal prove --lean` maps them onto **39/39 obligations at `kernel` trust in ~4.3 s, re-answered from the authenticated proof cache in ~160 ms**), `lake exe sal-axiom-audit`, `proofs/SAL/Prove/` (Tier 0 interval soundness, SMT `vc_sound` + model replay, `elide_sound` with the negative `requires_elision_needs_internal`, and the proof-cache `lookup_sound` / `calleeBodyFree_sound` with the negative `contractOnlyKey_unsound`; 0 `sorry`, no custom axioms), and `models/sal_proof_cache.qnt` (planted stale-key, omitted-callee, exported-elision, solver-desync and forged-entry bugs all caught).
- **Measured evidence (elision win on `worth-signal`):** Measuring `worth-signal/src/kernel/` with vs. without runtime `requires`/`ensures` shows **~10% speed gain (`387.8 ns → 347.2 ns`)**; certified elision now removes exactly the proved clauses, so that win is available wherever `sal prove --lean` certifies the contracts (the `worth-signal` end-to-end number has not been re-measured through `--proofs` yet). Arithmetic-site (overflow / bounds) elision from facts is a Phase 4 follow-up.

---

## 8. MVS Zero-Copy Parameters + Entry Tree-Shaking → Inlining Without the Multi-Export Cliff, `--size` Below `--release`

- **What SAL makes impossible:** Aliasing between a `read` aggregate and anything the callee writes. Callers hand over their own storage as `ptr noalias readonly nocapture nonnull dereferenceable(N)`, and a callee that mutates copies first. A second guarantee covers helpers outside the `--entry` tree: they are `internal`, so their call sites are all known.
- **Optimization unlocked** (`crates/sal-native/src/llvm/inline.rs`):
  1. **`-O3`:** non-recursive `internal` loop helpers with at most 4 MIR call sites (`extendCone` has four: two in its oracle, the hot loop and the cone bench) are `alwaysinline`. Before, only single-call-site helpers qualified, so a second export calling the same kernel loop (`benchSignalHotLoop` + `oracleCone` → `extendCone`) kept it out of line.
  2. **`-Oz`:** tiny loop-free helpers (≤ 24 MIR nodes) are `alwaysinline`. `minsize` all but disables LLVM's inliner, so each by-pointer accessor call (`stampAtMost`, `flagAt`, `pagedPlace`) cost a stack temporary, stores, a call and a reload, which is more bytes than the helper's body. Plain `-Os` would also fix the kernel, but it is 11% larger over 120 generated all-exported programs, so `--size` stays `-Oz`.
- **Proof & verification:** `llvm_range_elision.rs` (`few_call_site_loop_helpers_are_always_inlined_at_o3`: one site, two sites, one site in each of two exports, and four sites inline; five sites, recursion, entries and `-Oz` loops do not) and `llvm_readonly_params.rs` (no caller-side staging copy, exactly one callee-private copy, writes through a `read` parameter rejected, JIT / LLVM `-O3` / `-Oz` agree).
- **Measured evidence (`worth-signal`, Apple Silicon, 1M iterations, median of 7, local `timer.c`; `rustc -O3 -C panic=abort` measures `306 ns/iter` in the same harness):** The bench beside `oracleCone` went from `515` to `371 ns/iter`, the same as the bench alone. Beside all 12 oracles it went from `447` to `368 ns/iter`. The `--size` bench `__TEXT` went from `4,164 B` to `3,136 B`, below `--release` at `3,428 B`, and its speed from `975` to `767 ns/iter`. The `--size` build of all 13 exports went from `9,092 B` to `8,104 B`; Rust `-Oz` is `13,416 B`.

---

## 9. Closed-World Slice Provenance + Bit-Exact Ranges → Zero-Runtime Slices and Mask-Proved Indices

- **What SAL makes impossible:** Hidden `List` backing behind a `Slice<T>`. A module that never calls `asSlice` on a `List` can only hold array-backed views. Integer operators also have exact, trap-checked semantics: `%` truncates and `>>` is arithmetic on signed and logical on unsigned values.
- **Optimization unlocked:** When no function slices a `List` (`sal_mir::mir::module_slices_lists`), `sliceGet` lowers to a direct element load behind a trap on the `list` word, so `sal_rt_list_get` and `sal_rt_take_arith_error` are never referenced (`llvm/view.rs`). `llvm/range.rs` also bounds `&` / `|` / `^` / `>>` / `%` tightly: `x & 31`, `(x & 15) | 16`, `(x >> 59) + 16` and `(x & 1023) % 32` all fit `0..32`, so `arrayGet` drops its bounds check in the emitted IR.
- **Proof & verification:** `crates/sal-native/tests/llvm_zero_runtime_slices.rs` checks that neither the IR nor `nm -u` mentions `sal_rt_`, that a C harness links without `libsal_rt.a`, and that list-backed views and out-of-range indices still trap; modules that slice a `List` keep the runtime path. `llvm_range_elision.rs` (`masks_shifts_and_remainders_…`) checks that `x % 32` with a negative dividend, `x & 32` and `(x & 31) | 32` on `Array<_, 32>` keep their trap and do trap.
- **Measured evidence:** `sal build --release --entry oracleCone kernel.sal` no longer leaves `_sal_rt_list_get` or `_sal_rt_take_arith_error` undefined. Only `_abort`, `_bzero` and `_memcpy` remain, at an unchanged `6,300 B` `__TEXT`.

---

## 10. Plain-Data Repetition + Copy-Out Sequencing → `[0; N]` Is One `memset`

- **What SAL makes impossible:** Aliasing through a repeated value. `[value; count]` evaluates `value` once and accepts only plain data, so `String`, containers, `Own`, `must` values and closures are rejected.
- **Optimization unlocked:** Any literal whose slots are all the same zero value lowers to one `llvm.memset`. Any other uniform literal lowers to one fill loop (`llvm/array.rs`). Because `arraySet` copies its index and value out before the store, `arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)` checks without a staging copy.
- **Proof & verification:** `crates/sal-cli/tests/array_repeat_parity.rs` covers `[0; 128]`, `[rec; 8]`, nested `[[x; 3]; 2]` and a once-evaluated `[tick(edit c); 4]` on the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean. `crates/sal-burnin/tests/array_repeat_interp.rs` runs the reference interpreter. Nested `edit`s and handle-holding elements still report aliasing.
- **Measured evidence:** `[0; 128]` emits one `memset` of 1,024 B instead of 128 stores.

---

## 11. Exclusive `edit` Places → Zero-Copy Nested `arrayGet` and In-Place Element Reads

- **What SAL makes impossible:** A write to a local that the compiler cannot see. SAL has no pointers and no interior mutability, and closures are defunctionalized: their `edit` captures become explicit `edit` place arguments. So the only things that can change an array between reading it and indexing it are an `Assign` / `arraySet` of a place rooted at it, or a call that passes such a place. MVS also forbids a `read` argument from aliasing an `edit` argument of the same call.
- **Optimization unlocked:**
  1. **Projected element reads.** Read-only chains of locals, `read` parameters, `.field` and `arrayGet` (`arrayGet(arrayGet(store.tablePages, table), page)`, `arrayGet(recs, i).field`, `arrayGet(dependents.lists, list)` passed to a `read` parameter) resolve to one `getelementptr` chain into the backing storage (`agg_ptr` → `field_addr` / `array_get_addr` in `llvm/expr.rs` and `llvm/array.rs`). There's no stack temporary and no `memcpy`. Each bounds check still runs in source order, before the next index is evaluated, and `range.rs` elision still applies. An element argument travels as the `noalias readonly` pointer described in entry 8.
  2. **No defensive snapshot.** `arrayGet(a, idx)` snapshots its array ahead of an effectful index, because MVS accepts `arrayGet(a, bump(edit a))`. `sal-mir/src/mir/array_get.rs` now skips that copy when `a` is a non-owning plain local path, and neither the lowered index nor its preamble writes `a`'s root (`expr_writes` / `stmts_write`). Reading such a path has no effect and cannot trap, so it observes the same bytes after the index. The snapshot stays in two cases: when the index edits the array (directly, or through a closure's `edit` capture), and for a nested array read ahead of an effectful index. In the second case the inner bounds check must precede the index on every backend, and C leaves operand order unspecified.
- **Proof & verification:** `crates/sal-native/tests/llvm_zerocopy_index.rs` checks zero `llvm.memcpy` for 2-D / 3-D reads, field-of-element, element arguments, records holding 2-D arrays and self-indexing. The only copy left in `sideIdx` / `ordered` is the 256 B row snapshot. The same file checks that, at `-O3` and `-Oz`, out-of-range and negative outer and inner indices trap, and that an out-of-range outer index traps *before* an index that calls into C. `crates/sal-cli/tests/zerocopy_index_parity.rs` runs all of these, plus `edit`-in-index, closure-`edit`-in-index (the value from before the write) and mutation after a read, on the JIT, LLVM `-O3` / `-Oz`, AOT, WASM and Lean.
- **Measured evidence:** Pre-optimization IR, measured with `sal emit llvm`. The self-indexing `arrayGet(a, arrayGet(b, i))` went from a `64 B` copy to none. An index that edits another local (`arrayGet(arrayGet(grid, bump(edit c)), bump(edit c))` over `Array<Array<Int, 32>, 72>`) went from `18,688 B` to `256 B`. `worth-signal`'s `pagedFind` / `pagedEntry` / `pagedLength` had **0** `memcpy` before and after this change (pre-optimization, `-O3` and `-Oz`), because projection (1) already covered them. The kernel's remaining large copies are semantic: `pagedPush` copies a row into a `var`, edits it and writes it back, 6 × 256 B. A follow-up could alias immutable `let row = arrayGet(a, i)` bindings whose root is never written.

---

## 12. Per-Obligation Lean Proofs + Inductive Loop Call Sites → Certified `requires` Elision Inside `for` Loops

- **What SAL makes impossible:** A call site certified on a guess, or a single unprovable function costing every other function its certificate. A `requires` clause is only dropped when Lean's kernel proves it at every call site. Inside a loop, that means proving it for every iteration, not only the first.
- **Optimization unlocked** (`crates/sal-emit/src/emit/lean_goal*.rs`, `lean_fir.rs`, `crates/sal-cli/src/prove_lean.rs`):
  1. **Isolation.** `sal prove --lean` extracts each `requires` call site and each `ensures` clause as its own theorem over a sliced `FIR` body. The slice keeps the code up to the site, cuts what follows, and drops dead `let`s and unrelated checks. A function that fails to extract or to prove becomes `Unknown`, so the rest of the module is still certified. It is reported as `lean cannot extract (left unproved): …`.
  2. **Loop call sites.** A callee `requires` inside `for i in start..end` is proved by induction over Houdini-style candidate invariants. The candidates are the callee's `requires` clauses plus `leaf <= i - start` and `leaf <= leaf0 + (i - start)` for each loop-carried leaf. Each conjunct gets a `Base` theorem (entry state) and a `Step` theorem (one iteration preserves it). Conjuncts that fail are dropped until the rest is inductive. The site theorem `f::sal_loop<n>_site<s>` is certified only if every remaining `Base` and `Step` kernel-checks, and otherwise fails closed.
  3. **Prelude.** It adds kernel-proved remainder and bitwise lemmas (`modLt*`, `modNonneg*`, `andNotOrSelf*`, `bitSetRead*`) and cast lemmas (`cvtI64U64_toNat`, `cvtU64I64_toInt`, `cvtU32U64_toNat`). Zero-argument constant helpers (`pageSize()`) are emitted as their literal. The check predicates (`addOk*`, `inRange*`, …) are `local irreducible` inside `sal_ok`, so obligations near `UInt64::MAX` no longer blow up `simp`'s or the kernel's recursion depth.
- **Proof & verification:** `crates/sal-cli/tests/prove_loop_cli.rs` (4 tests):
  - Loop call sites are proved at kernel trust and elided.
  - A broken base case and a step broken on iteration 2 stay `UNKNOWN`, keep their check, and trap at runtime on exactly those iterations.
  - An exported callee keeps its `requires`, and calling it with a bad argument still aborts.
  - One unextractable or unprovable function never poisons the module.
  - Modulo, bitwise, constant-call and `UInt64::MAX` obligations prove in the kernel. `emit lean --prove` uses only the std axioms, and the `prove --lean` law set is 21/21.

  `burnin/lean_verify.sh`: `AXIOM_AUDIT PASS` over 169 modules and 7,736 declarations, axioms `{propext, Classical.choice, Quot.sound}`, 0 violations, `leanchecker --fresh` replays all 187 modules, and the oracle is 21/21. No `sorry`, `bv_decide` or `native_decide`.
- **Measured evidence (`worth-signal` court, Apple Silicon):**
  - Court functions plus laws: **184/184 obligations at `kernel` trust in 7.3 s**. Before, 180 were proved and 4 were unknown.
  - With the four benches as extra entries: 228 obligations, 213 proved (203 `kernel`). Every `requires` call site of `benchCheck`, `benchWindow` and `benchSwapRemove`, and all but one in `benchMarks` (`markStep requires 0`, which needs a relational invariant), is certified, and those checks are elided. The remaining unknowns are the benches' own accumulator additions; entry 13 removes those at runtime.

---

## 13. Record-Field + Call-Site Ranges and Inductive Loop Heads → Guarded Fast Loops Over Struct-Returning Kernels

- **What SAL makes impossible:** Aliased writes to a record local's fields. Under MVS, a local's fields change only through writes rooted at that local, or by lending it as an `edit` / `arraySet` / `Drop` place, and such locals are never tracked. A call also cannot change its caller's locals except through `edit` places.
- **Optimization unlocked** (`crates/sal-native/src/llvm/range.rs`, `range_field.rs`, `range_loop.rs`):
  1. **Field paths.** An integer field of a record local is keyed by its path (`plan.last`, `ring.cap`). These ranges are forgotten when the whole local is written, when the field or a prefix of it is written, when a `match` binding rebinds it, and when the local escapes to `edit`.
  2. **Calls.** Functions get module summaries for integer results and for the integer fields of record results. A small callee (≤ 40 statements, ≤ 2 calls deep, memoized) is also re-walked with its call site's argument facts. So `swapRemovePlan(i % 7, 7).last` is exactly `6`, `boolCode` is in `0..=1`, `logBoundCode` is in `0..=2`, and `ringSlot(ring, s)` with `ring.capacity == 16` is in `0..=15`.
  3. **Inductive loop heads.** A loop head keeps a fact only when it covers both the entry value and every value one iteration can end with, which the analysis checks by walking the body. A body that `continue`s or `break`s keeps only the facts of locals it never binds. So `ring.capacity` survives `ring = pushed.ring`.
  4. **Accumulators.** The guarded fast copy (entry 2) now also accepts accumulators written in `if` / `match` arms, several writes per iteration, resets to a known range (`logged = 0`), and separate up and down drift, so an unsigned counter starting at `0` qualifies. A `let` temporary that is reassigned anywhere in the body never chains. The runtime guard is exact: `nearMax` starts 807 below `Int::MAX` in steps of 6, gets `end <= 133`, and 135 iterations take the checked copy and trap.
  5. **Inlining.** The `-O3` `alwaysinline` cap for loop helpers rises from 3 to 4 call sites (entry 8). `-Oz` is unchanged.
- **Proof & verification:** `crates/sal-native/tests/llvm_range_fields.rs` runs every case on the JIT and on LLVM `-O3` / `-Oz`:
  - Field-return and call-site ranges version `planSum` and `slotSum` with trap-free fast copies.
  - `if`-arm and reset accumulators work (`condSum`), and loop-invariant fields too (`loopInvariant`).
  - An `edit`-lent record, a whole-local write, a field write, a loop-carried field and a reassigned temporary all keep their overflow checks and trap.
  - A mutation that lets a reassigned temporary chain fails the test.

  `crates/sal-native/tests/llvm_range_elision.rs` keeps every earlier negative (huge bounds, escaped locals, recursion, unguarded shifts) and pins the 4-site inline cap. The full workspace suite passes, apart from macOS-only baseline failures.
- **Measured evidence (`worth-signal`, Apple Silicon, solo, median of 7, `--proofs` from entry 12; SAL time ÷ `rustc -O` / ÷ `rustc -O -C overflow-checks=on`):**

  | bench | before Phase 4A | after |
  |---|---|---|
  | `marks` | `1.93×` / `2.13×` | **`0.44×` / `0.48×`** |
  | `check` | `0.91×` / `1.13×` | **`0.75×` / `0.92×`** |
  | `swap_remove` | `1.24×` / `0.99×` | **`0.96×` / `0.77×`** |
  | `window` | `1.35×` / `1.18×` | `1.18×` / `1.02×` |
  | `hot_loop` | `0.49×` / `0.49×` | `0.44×` / `0.44×` |
  | `cone` | `0.46×` / `0.43×` | `0.45×` / `0.46×` |

  The fast copies of `benchMarks`, `benchCheck` and `benchSwapRemove` have **0** trap branches in pre-optimization IR. `benchWindow`'s own trap branches went from 7 to 5. It still trails `rustc -O`: its remaining checks are the `next - oldest` and `oldest + 1` checks inside `ringPush`, and `catchup.missed as Int`. Bounding `missed` needs the relation `missed <= lag`, which intervals cannot express. Eliding proved arithmetic sites from facts would remove the first two.

---

## 14. Exact Site Identity + Inductive Loop Goals for Every Check → Certified Body-Check Elision, Per-Call-Site `requires`, Unsigned Division

- **What SAL makes impossible:** A runtime check dropped because a *similar* check was proved. Every obligation has one `SiteId`, numbered by a single walk (`crates/sal-mir/src/mir/sites.rs`) over the spec `FIR` that Lean proves and over the executable `SAL-MIR` that LLVM emits. A body check is elided only when the two walks agree site for site, kind for kind.
- **Optimization unlocked** (`crates/sal-native/src/llvm/elide_body.rs`, `checked.rs`, `crates/sal-emit/src/emit/lean_goal_loop.rs`):
  1. **Body sites.** Elision now covers the overflow traps of `+` / `-` / `*` / unary `-`, narrowing and float casts, `/` and `%` zero and `MIN / -1`, shift and rotate counts, and array and slice bounds, not only `requires` / `ensures` clauses. A function qualifies only when its facts' `FIR` hash is current, the HMAC verifies, and it has no runtime `ensures` left. Its executable sites must then equal its kept `requires` clauses' sites (each followed by its `Contract` trap) plus its spec body sites, in order. Any mismatch elides nothing in that function. A certified site (Lean kernel or Tier 0; `SmtChecked` never) is emitted as the plain instruction (`add`, `sdiv`, `trunc`, an unchecked GEP). Sites are keyed by `SAL-MIR` node identity (`SiteNode`), so an unproved sibling of the same kind keeps its trap.
  2. **Loop goals for every check.** The inductive loop goals of entry 12 now cover arithmetic, cast, division, shift and bounds sites inside `for` loops, not only callee `requires`. The site is proved for one isolated iteration under the Houdini invariant (`Base` + `Step` kernel-checked), the same argument as for call sites. So `catchup.missed as Int`, `next - oldest` and the `% n` of `benchCheck` certify.
  3. **Unsigned division.** A signed `/` or `%` whose ranges prove `lhs >= 0` and `rhs > 0` is emitted as `udiv` / `urem` with neither guard. Truncating signed and unsigned division agree there.
  4. **CLI.** `sal build --proofs` and `sal emit llvm --proofs` print `proved body checks elided: f: N body check(s)`, or why a function was refused. A forged facts file prints `none (facts signature verification failed)`.
  5. **Per-call-site `requires`.** Entry 12 drops a callee's `requires` only when *every* call site proves it, so one unproved caller put the check back for all of them. Exporting all six benches from one object (`allx`) did exactly that: `benchSignalHotLoop`'s unproved calls kept `settleStamps`, `ringPush`, `ringCatchup` and `ringSlot` checked inside `benchCheck` and `benchWindow`. Now a callee that keeps `requires` gets an internal clone `f$proved` with none, provided `--entry` resolves and each kept clause's own well-definedness is `Certified`. An aligned call node whose `requires i of f` site is `Certified` for every kept clause calls the clone (the call nodes are matched like body sites, callee and clause included). Every other call keeps the checked `f`. The clone reuses `f`'s body certificate without the prefix, since its callers now certify the `requires` its body proofs assume.
- **Proof & verification:** `crates/sal-native/tests/llvm_proved_elision.rs` (11 tests), `llvm_proved_calls.rs` (2) and `crates/sal-cli/tests/prove_loop_cli.rs` (5):
  - Certified `Sub`, `Add`, `Cast`, `DivZero` and `ArrayBounds` sites lose their trap and compute the same results on LLVM.
  - Stale hashes, a forged `FIR` hash, `SmtOnly` trust, a mismatched `SiteKind` and an unproved sibling site keep their traps and still abort.
  - A function with 2 `requires`, 2 `ensures`, an `assert`, an `if` and 3 arithmetic ops has exactly prefix + body executable sites, and only its one certified site goes.
  - `(-7)/3 = -2`, `(-7)%3 = -1`, `7/(-3) = -2` and `7%(-3) = 1` stay `sdiv` / `srem`. An unknown-sign `-1 % 7 == -1` stays signed. `MIN / -1` and `x / 0` still trap.
  - End to end with real Lean: a loop-body cast bounded by `x <= i` is `PROVED kernel` and disappears from the IR. The same cast with no invariant stays `UNKNOWN` and aborts on its first iteration. A tampered facts file elides nothing.
  - A certified call site calls `need$proved` (no `Contract` trap, certified body check gone) while an unproved sibling call still calls the checked `need` and aborts on `-1`. An exported callee keeps its own check. SMT-only call facts, stale caller facts, an SMT-only clause well-definedness fact, or no `--entry` create no clone. Making the well-definedness gate always pass fails the test.

  No `.lean` file changed. The `worth-signal` court is still **184/184 at `kernel` trust**. With the six benches as extra entries it is 263/391 proved (224 `kernel`), up from 258 (209 `kernel`).
- **Measured evidence (`worth-signal`, Apple Silicon, solo, median of 7, `--proofs`; SAL time ÷ `rustc -O` / ÷ `rustc -O -C overflow-checks=on`):**

  | bench | before | after |
  |---|---|---|
  | `window` | `1.17×` / `1.02×` | **`1.05×` / `0.92×`** |
  | `check` | `0.75×` / `0.93×` | `0.75×` / `0.93×` |
  | `swap_remove` | `0.96×` / `0.77×` | `0.96×` / `0.77×` |
  | `marks` | `0.45×` / `0.48×` | `0.45×` / `0.49×` |
  | `hot_loop` | `0.45×` / `0.43×` | `0.43×` / `0.43×` |
  | `cone` | `0.45×` / `0.44×` | `0.47×` / `0.45×` |

  One object exporting all six benches (`allx`), before → after per-call-site `requires`: `check` `0.97×` / `1.20×` → **`0.74×` / `0.93×`** (`0.91` → `0.71` ns), `window` `1.37×` / `1.18×` → **`1.06×` / `0.92×`** (`1.09` → `0.83` ns). `allx` now matches solo. `swap_remove`, `marks`, `hot_loop` and `cone` are unchanged.

  `benchWindow` sheds four checks (`0.93` → `0.83` ns/iteration). It is still latency-bound on its `oldest` recurrence (`add`, `cmp`, `cinc`: 3 cycles), which `rustc` has too. A hand-written IR with *every* trap removed runs at `0.99×` `rustc -O`. Only a hand-shortened 2-cycle recurrence reaches `0.91×`, so check elision cannot take `window` to `0.85×`. `check` and `swap_remove` already compile to essentially `rustc`'s machine code. LLVM had already turned their non-negative `srem` into `urem`, so the unsigned-division rule is neutral on these benches.

## 15. Exclusive indexed edits → one LLVM leaf store

- **Safety rule.** In `arraySet(edit store.pageEntries[p], slot, val)`, the checker reserves the mutable root against nested edits. Plain reads can still compute the new value before the store. Outer indices are evaluated once and checked in source order.
- **Optimization.** The portable MIR reads a checked row and writes it back after the leaf update. LLVM recognizes the matching source and destination, frozen index and final use, then addresses the leaf directly with checked `getelementptr` operations. This removes the need to copy a row out and back in the `worth-signal` `pagedPush` pattern.
- **Evidence.** In `crates/sal-native/tests/llvm_zerocopy_index.rs`, a store of 128 rows × 32 `Int` values has 256-byte rows. The explicit row-copy version emits **three** 256-byte `llvm.memcpy` calls (read, stage, write); the indexed version emits **zero**. The `-O3` and `-Oz` harness checks that a bad outer index traps before the inner call and a bad inner index leaves memory unchanged.

## 16. Preserved record fields and kernel-bounded fast loops

- **Induction.** A literal field value from a record initializer is a candidate, not an assumption. Lean must prove it on entry and after the entire body. A failed conjunct is removed and the remaining obligations are checked again. Independently, LLVM's existing loop-head analysis intersects entry facts with the result of walking the body, including nested record returns. A changing field or escaped root loses the old bound.
- **Range certificate.** A successful cast to `Int` does not imply a small value. An additional kernel goal asks whether the operand fits `UInt8` on that path. Only a certified cast with this extra proof gets a signed `certified-byte` fact. LLVM intersects the matched cast's range with 0…255, after the same function-hash and executable-site checks as ordinary body elision.
- **Guard.** In the signal window, a divisor of 16 bounds a remainder by 15. The second cast has a byte certificate and a Boolean contributes at most one. A conservative step of 271 is enough to version the loop. The preheader reserves headroom for every iteration plus one step; larger inputs still run checked code. Fast loops keep uniform 4× unrolling across targets, pairing with `-disable-lsr` on x86-64 so both carried-record dispatch loops (`worth-authz`) and scalar ring windows (`worth-signal`) stay unrolled without extra counters.
- **Code generation.** A proved-safe difference compared for equality can use a wrapping sum on the other side. Small return values merge their fields before packing. On Linux x86-64, release object builds request `-mllvm -disable-lsr` to avoid extra loop counters and preserve subtract/conditional-move pairs. This is a target-wide tuning choice, not a semantic requirement; a driver rejecting the option falls back to ordinary optimization. Size builds and other targets are unchanged.
- **Regression tests.** `prove_loop_cli` changes a field on the first update and checks that the second iteration traps. `llvm_range_fields` covers nested pass-through returns, direct and borrowed writes, and overflow in the checked copy with an `Int::MAX` trip count.

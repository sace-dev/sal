# SAL 1.1.4 Direct Ownership & Uniqueness (Track B): Wave 0 Lock

Implementation status (shipped in 1.1.4): `own_pass` runs in every native pipeline (Cranelift JIT/AOT
and LLVM); the C-ABI exports live in `runtime/direct_abi.rs`, split from the `forbid(unsafe_code)`
`direct.rs`. Gates: `crates/sal-mir/tests/own_pass.rs`, `crates/sal-native/tests/runtime_direct_own.rs`,
`crates/sal-native/tests/p114_direct_own_parity.rs`, and `models/check.sh` section 12.

This document is the contract for the three Wave 1 Track B agents. Three artifacts are the
single source of truth, and they must stay 1:1:

| Artifact | Role |
| --- | --- |
| `crates/sal-mir/src/mir/own_state.rs` | `OwnState` lattice and transfer functions, with exhaustive lattice tests and a bounded concrete-refcount soundness search |
| `models/sal_direct_own.qnt` | Quint model of the same functions over cells with a direct `rc` and a slice-borrow count |
| `models/sal_direct_own_bug.qnt` | Planted bug: a copy keeps its source `Exclusive`. Must fail `InvExclusiveUnique`, `InvInPlaceExclusive` and `InvDirectFreeExclusive` |

## 1. Facts from today's code (audited before designing)

- **Global lock.** Every `sal_rt_*` export runs through `runtime.rs::with_state`, which holds
  `static RUNTIME: LazyLock<Mutex<RuntimeState>>`. `CowTable<T>` (`runtime/cow.rs`) then does two
  `BTreeMap` lookups per operation: handle to `buf_id`, then `buf_id` to `RcBuf { rc, data }`.
  Every mutation goes through `cow_get_mut_isolated`, which checks `rc` and clones on `rc > 1`.
- **Thread-local precedent.** Decimals already live in `thread_local!` `RefCell`s
  (`runtime/decimal.rs::THREAD_DEC_*`), pinned by `runtime_rt::decimal_frame_release_is_thread_isolated`.
- **`unsafe` audit.**
  - `sal-mir` has `#![forbid(unsafe_code)]`.
  - `sal-native` has **no** crate-level forbid. Every `jit/*` submodule is `#[forbid(unsafe_code)]`.
    The runtime needs `#[unsafe(no_mangle)]` on every export, plus two `pub unsafe extern "C"`
    pointer readers (`sal_rt_str_from_utf8`, `sal_rt_dec_from_str`).
  - There is **no C runtime**: `libsal_rt.a` is this Rust runtime as a `staticlib` (`aot/link.rs`).
  - **Decision:** no raw pointers, no new `unsafe` blocks, no atomics; the only new `unsafe`
    tokens allowed are `#[unsafe(no_mangle)]` export attributes.
- **Containers in MIR.** `List` / `Map` / `Set` / `Queue` are `MirType::Container` handles.
  Aliasing and release are explicit builtins (`listClone` becomes `sal_rt_list_clone`,
  `listDrop` becomes `sal_rt_list_drop`, and so on in `sal_core::builtins::BUILTIN_SPECS`).
  They are lowered to `MirExprKind::Runtime { symbol, .. }`. `MirStmt::Drop` only covers `Own`
  (`MirModule::needs_drop`).
- **`Own<T>` (1.1.4 baseline → Wave 3A/4B-2 upgrade).** In 1.1.4, every copy was a `DeepClone`,
  so `Own` was always unique and Track B added no `Own` symbols. *Post-1.1.4 update:* `Own<T>`
  was upgraded to CoW (`CowTable<OwnBox>`) in Wave 3A, with Wave 4B-2 `excl_cow` restoring direct
  in-place writes/drops when statically exclusive.
- **Threads.** The runtime never spawns threads. `sal-burnin/src/concurrency.rs` hammers the
  runtime from many threads, but each handle stays on the thread that created it.
  Handles are therefore safely **thread-affine**, as decimals already are.
## 2. The locked state machine (`own_state.rs`)

`OwnState = Exclusive | Shared | MaybeNull | Borrowed | Moved | Uninit` forms a join-semilattice.
Higher in the order means more conservative:

```
          Borrowed            (no mutation, no drop; absorbs every join)
             |
         MaybeNull            (owned, maybe null or freed: runtime rc check, no promotion)
           /    \
       Shared   Moved         (Shared: live, rc unknown: runtime rc check)
         |        |
   Exclusive    Uninit        (Exclusive: rc == 1, no alias, no live borrow)
```

| `join_branch` | Exclusive | Shared | MaybeNull | Borrowed | Moved | Uninit |
| --- | --- | --- | --- | --- | --- | --- |
| **Exclusive** | Exclusive | Shared | MaybeNull | Borrowed | MaybeNull | MaybeNull |
| **Shared** | Shared | Shared | MaybeNull | Borrowed | MaybeNull | MaybeNull |
| **MaybeNull** | MaybeNull | MaybeNull | MaybeNull | Borrowed | MaybeNull | MaybeNull |
| **Borrowed** | Borrowed | Borrowed | Borrowed | Borrowed | Borrowed | Borrowed |
| **Moved** | MaybeNull | MaybeNull | MaybeNull | Borrowed | Moved | Moved |
| **Uninit** | MaybeNull | MaybeNull | MaybeNull | Borrowed | Moved | Uninit |

How to read the joins:

- `Exclusive ⊔ Moved = MaybeNull` is the **conditional drop**. On one path the handle is live with
  `rc == 1`; on the other it was zeroed by the move. `DecRefOrFree` must therefore be
  **null-tolerant**: handle `0` is a no-op, as `cow_drop_handle` already is.
- Mutating a `MaybeNull` handle takes the CoW entry point, which is a **silent no-op** on handle
  `0` (and on a freed handle): it allocates nothing, so the handle never becomes `Exclusive`.
  `MaybeNull` also covers every handle of unknown origin: `edit` / `take` parameters (an FFI
  caller or a loop `take` can pass `0`), call results, field / slot / pattern loads, `Zero`, and
  a local after its drop.

| State | `on_copy` (src, copy) | `on_move` → dest (src := Moved) | `on_borrow_slice` | `plan_mutation` | `after_mutation(s, splits)` | `plan_drop` |
| --- | --- | --- | --- | --- | --- | --- |
| Exclusive | (Shared, Shared) | Ok(Exclusive) | Ok(Borrowed) | InPlaceReuse | Exclusive | DirectFree |
| Shared | (Shared, Shared) | Ok(Shared) | Ok(Borrowed) | CowClone | `splits` ? Exclusive : Shared | DecRefOrFree |
| MaybeNull | (MaybeNull, MaybeNull) | Ok(MaybeNull) | Ok(Borrowed) | CowClone | MaybeNull | DecRefOrFree |
| Borrowed | (Borrowed, MaybeNull) | Err | Ok(Borrowed) | RejectBorrowed | Borrowed | NoOp |
| Moved | (Moved, Moved) | Err | Err | TrapUseAfterMove | Moved | NoOp |
| Uninit | (Uninit, Uninit) | Err | Err | TrapUseAfterMove | Uninit | NoOp |

`splits` is true only for the copy-on-write ops that **always** isolate a shared (`rc > 1`)
buffer of a live handle: `list_push`, `map_set`, `queue_push` (`own_pass::SPLITTING_MUTATIONS`).
Every other mutation can be a no-op that leaves `rc > 1` (duplicate `set_insert`, absent
`set_remove` / `map_remove`, out-of-bounds `list_set`, empty `queue_pop`), so it never promotes.

Two more transfer functions:

- `on_end_borrow(saved, aliased)` returns `saved`, or `join_branch(saved, Shared)` when the
  handle may have been copied while it was borrowed. An owner reassigned under the borrow
  (no longer `Borrowed` when it ends) keeps `join_branch(current, on_end_borrow(saved, aliased))`.
- `entry_state(mode)` is `Read` → `Borrowed`; `Edit` / `Take` → `MaybeNull`.

`MutAction::RejectBorrowed` is a deliberate fourth variant. Mutation through a view is a borrow
violation, not a use-after-move. Both `RejectBorrowed` and `TrapUseAfterMove` are **compile-time**
`MirError::Verify` in the pass and are never emitted as code.

### 2.1 Pass rules (Wave 1 Agent A applies them exactly)

- **R1 Alloc.** `*_new`, `OwnNew`, `DeepClone`, and the result of any `Runtime` call returning a
  fresh handle give `Exclusive`.
- **R2 Copy.** `sal_rt_{list,map,set,queue}_clone(x)` applies `on_copy`. *(Implementation note:
  last-use clone elision — converting a final-use copy into R3 — is intentionally unimplemented
  and fails closed in `own_pass.rs`, keeping `on_copy` sound without liveness-driven deletion.)*
- **R3 Move.** A `take` argument, a `return`, or a last use applies `on_move`. The source
  becomes `Moved`, and the existing MIR zeroing stays in place.
- **R4 Borrow.**
  - A `Slice` view of an owner applies `on_borrow_slice`, whether bound, nested
    (`subSlice(asSlice(xs), ..)`) or a temporary argument (`f(asSlice(xs))`). The pass saves the
    owner's prior state; the borrow ends with the enclosing block.
  - When the lexically scoped view ends, apply `on_end_borrow(saved, aliased)`. Here `aliased`
    is true if any `*_clone` of the owner or view ran while the borrow was live.
- **R5 Calls.**
  - A `read` / `edit` handle argument is a borrow for the duration of the call.
  - `aliased = true` unless the callee's signature has no `Container` / `Own` type in its return
    type or in any `edit` parameter. SAL 1.1 has no mutable globals; if globals are ever added,
    `aliased` is always true.
  - Read-only runtime builtins never alias and leave the state unchanged:
    `*_len`, `*_get`, `*_has`, `*_contains`, `*_rc`, `*_peek`, `*_key_at`, `*_val_at`, `*_get_at`.
- **R6 Joins.**
  - `If` / `Match` arms join each handle local with `join_branch`.
  - `While` / `ForRange` heads iterate to a fixpoint: the entry state joined with every
    back-edge and `continue` state.
  - The loop exit joins every `break` state.
  - The lattice height is 3, so 3 iterations per local are enough. Fail closed past that bound.
- **R7 Mutations** (`push`, `set`, `insert`, `remove`, `pop`) apply `plan_mutation` and then
  `after_mutation(state, splits)`. Native backends check the sticky runtime trap right after
  every `*_unique` / `*_drop_direct` call (an `rc != 1` handle traps there instead of returning `0`).
- **R8 Drops** (`sal_rt_*_drop`, scope-exit `MirStmt::Drop`) apply `plan_drop`. A `NoOp` on an
  owning drop of a `Moved` / `Uninit` handle is removed only when the handle is provably null.
  Otherwise the call stays as `DecRefOrFree`.
- **R9 Unknown handle-taking symbols** join the state with `Shared` (fail closed); the result
  of any call or load that is not a fresh allocation or a clone of a tracked local is `MaybeNull`.
## 3. Runtime design: direct, lock-free, and 100% safe Rust (Wave 1 Agent B)

1. **Remove the mutex.** Replace `static RUNTIME: LazyLock<Mutex<RuntimeState>>` with
   `thread_local! { static RUNTIME: RefCell<RuntimeState> = ... }`.
   - The `with_state` signature stays, so every existing call site compiles unchanged.
   - Use `RUNTIME.try_with` and `RefCell::try_borrow_mut`, never `borrow_mut` (no panic).
     On re-entrancy or TLS teardown, set the sticky trap and return `R::default()`, i.e.
     `with_state<R: Default>`.
   - `reset_runtime_state` and `sal_rt_live_allocations` become per-thread. The JIT, AOT and
     test harnesses already run SAL code on the calling thread.
   - Result: zero contention, and no atomics are needed (handles are thread-affine, §1).
2. **Direct buffer slab.** Inside `CowTable<T>`, replace `bufs: BTreeMap<i64, RcBuf<T>>` with
   `bufs: Vec<Option<RcBuf<T>>>` plus a deterministic LIFO free list.
   - `buf_id`s are internal, so the slab is unobservable.
   - The public handle space (shared `next_handle`, `0` is null, stale handles fail closed) is
     unchanged, so pinned handle values in tests still hold.
3. **Unique fast paths.** Add `cow_get_mut_unique(table, h) -> Option<&mut T>`:
   - one handle lookup, then a slab index;
   - if `rc != 1`, return `None`, which the export turns into `trap_zero()`;
   - no clone path and no allocation.

   Add `cow_drop_direct(table, h) -> bool`, which requires `rc == 1` and removes the handle and
   the buffer.

   The `rc == 1` check is one load and compare. It is kept as defense in depth: a pass bug
   traps loudly instead of silently corrupting an alias (the model's `InvInPlaceExclusive`).
4. **Exports** (new file `runtime/direct.rs`; same argument and return conventions as the CoW
   twins; invalid handle or `rc != 1` gives `trap_zero()`):

| `InPlaceReuse` / `DirectFree` symbol | CoW / dec-ref twin |
| --- | --- |
| `sal_rt_list_push_unique(h, v) -> len` | `sal_rt_list_push` |
| `sal_rt_list_set_unique(h, i, v) -> 1\|0` | `sal_rt_list_set` |
| `sal_rt_map_set_unique(h, k, v)` | `sal_rt_map_set` |
| `sal_rt_map_remove_unique(h, k)` | `sal_rt_map_remove` |
| `sal_rt_set_insert_unique(h, v)` | `sal_rt_set_insert` |
| `sal_rt_set_remove_unique(h, v)` | `sal_rt_set_remove` |
| `sal_rt_queue_push_unique(h, v)` | `sal_rt_queue_push` |
| `sal_rt_queue_pop_unique(h)` | `sal_rt_queue_pop` |
| `sal_rt_list_drop_direct(h) -> 1\|0` | `sal_rt_list_drop` |
| `sal_rt_map_drop_direct(h)` | `sal_rt_map_drop` |
| `sal_rt_set_drop_direct(h)` | `sal_rt_set_drop` |
| `sal_rt_queue_drop_direct(h)` | `sal_rt_queue_drop` |

Every symbol is registered in `runtime_symbols()` and re-exported from `runtime.rs`, so JIT
registration and `libsal_rt.a` pick it up. `runtime_rt::runtime_symbols_are_complete_and_unique`
gains the 12 names. `Pool` (generational, never aliased) is unchanged; `Own<T>` was later
upgraded to CoW (`CowTable<OwnBox>`) in Wave 3A, paired with Wave 4B-2 `excl_cow` direct paths.
## 4. Wave 1 task split (disjoint file ownership)

**Agent A: MIR uniqueness and reuse pass** (`sal-mir` only)

- Files:
  - new `crates/sal-mir/src/mir/own_pass.rs` (≤ 450 lines; split into `own_pass_*.rs` if needed);
  - new `crates/sal-mir/tests/p114_own_pass.rs`;
  - in `mir.rs`, only `mod own_pass;` and its `pub use` line. `mir.rs` is at 440/450 lines.
- API:
  - `pub fn apply_direct_ownership(module: &mut MirModule) -> Result<OwnPassStats, MirError>`;
  - `pub const DIRECT_RT_SYMBOLS: [(&str, &str); 12]`, mapping each CoW symbol to its direct twin
    (the §3 table).
- First slice: land the signature, a no-op body and the table, so Agent C can wire it
  immediately. Then implement R1–R9 using only `own_state.rs` functions.
- The pass rewrites `Runtime { symbol }` in place. It must run **after** `optimize_mir` /
  `verify_mir`, because `verify_expr` only accepts `BUILTIN_SPECS` symbols. It must run **only**
  in native pipelines, so source emitters never see `_unique` / `_drop_direct`.
- Tests: a straight-line push loop is fully rewritten; a clone followed by a push stays CoW
  (the negative of the planted bug); an `If` arm that clones downgrades after the join; a
  moved-on-one-arm handle drops via the CoW symbol; `read` / `edit` call aliasing per R5; a
  slice borrow blocks mutation; loop fixpoint; idempotence (a second run changes nothing).

**Agent B: direct runtime** (`sal-native/src/runtime*` only)

- Files:
  - `crates/sal-native/src/runtime.rs` (thread-local state, re-exports, `runtime_symbols`);
  - `runtime/cow.rs` (slab, `cow_get_mut_unique`, `cow_drop_direct`);
  - new `runtime/direct.rs` (the 12 exports);
  - `crates/sal-native/tests/runtime_*.rs`.
- Tests: every `_unique` / `_drop_direct` behaves like its twin when `rc == 1` and traps with
  `0` when `rc == 2` (the planted alias); stale and `0` handles fail closed; per-thread
  isolation and zero leaks via `sal_rt_live_allocations`; the `sal-burnin` hammer still passes.
- Perf gate: A/B a 1M-`push` loop with mutex vs thread-local (median of 7). Report the
  speed-up; it must not regress.

**Agent C: LLVM / Cranelift / AOT lowering** (`sal-native` backends only)

- Files:
  - `crates/sal-native/src/jit.rs` / `jit/driver.rs` (call `apply_direct_ownership` in
    `compile_module_native*`);
  - `llvm.rs` (`emit_module_llvm_ir_with`, `compile_module_llvm_object`);
  - `aot.rs` (`compile_module_object`);
  - make sure `rt_call` declares the new externs and that `needs_sal_runtime` still matches them;
  - new `crates/sal-native/tests/p114_direct_own.rs`;
  - `models/check.sh` section 12 (below).
- *(Historical — pre-Phase 2:)* WASM was out of scope in 1.1.4 because `wasm/p112.rs::reject_heap_value`
  rejected heap values; Phase 2 Stage 1 later shipped the lazy WASM linear-memory heap.
- Tests (JIT == LLVM O3 == LLVM Oz == AOT parity on 10+ SAL programs): IR for unique programs
  contains `_unique` / `_drop_direct` and IR for aliased programs does not;
  `sal_rt_live_allocations() == 0` read in a caller frame; no new traps.

**Convergence contract.**

- Symbol names are frozen by §3 and `DIRECT_RT_SYMBOLS`.
- State semantics are frozen by `own_state.rs` and the Quint model.
- B's runtime traps on `rc != 1`, so any A/C mismatch surfaces as a deterministic test failure,
  never as silent aliasing.
## 5. Verification bar

- `cargo test -p sal-mir`, `cargo clippy --workspace --all-targets -- -D warnings`, and
  `sgp analyze orphans` (`total: 0`) on every slice.
- Quint (Agent C adds this to `models/check.sh`, and bumps the model and bug totals in its
  final `printf`):

```bash
printf '\n=== 12. Direct Ownership & Uniqueness Model ===\n'
quint test sal_direct_own.qnt --seed=0x5a1
quint run sal_direct_own.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_direct_own_bug.qnt 0x22 InvExclusiveUnique
```

- Model invariants: `InvInPlaceExclusive` (an in-place write never touches a cell with
  `rc > 1` or a live borrow), `InvDirectFreeExclusive` (likewise for direct frees),
  `InvNoDoubleFree`, `InvNoUseAfterFree`, `InvExactRefcounts` (`rc` = owning locals),
  `InvExclusiveUnique`.
- Optional (any agent): a `proofs/SAL/Mvs/OwnState.lean` mirror of the join table, with
  `decide` proofs of associativity, commutativity and idempotence. Zero `sorry`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# Concurrency in SAL

Today, a host can invoke compiled SAL across multiple OS threads whenever its backend and runtime contracts allow it: give each worker a distinct input shard and independent writable outputs, then combine results in a defined order, or run isolated WASM instances on separate workers. **Phase 3 (planned)** adds lightweight fibers, scoped tasks, and typed channels inside SAL.

## Where data races come from

A data race occurs when two threads access the same memory without synchronization and at least one access writes—for example, two workers reading `10` from a shared counter and both writing `11`.

| Language | How it handles data races | What a programmer manages |
| --- | --- | --- |
| C / C++ | Conflicting non-atomic accesses cause undefined behavior. | Locks, atomics, object lifetimes, and runtime race hunting. |
| Go | Shared-memory races can compile. | Locks, channels, atomics, and a tracing GC. |
| Rust | Safe Rust rules out data races via borrowing and thread-safety bounds. | Borrow splitting, lifetimes, `Send`/`Sync`, and synchronized sharing. |
| **SAL** | Exclusive mutation in the checked core. | `read` / `edit` / `take`. |

## How values keep mutation local

Mutable Value Semantics (MVS) gives `read` callers immutable access, `edit` callers exclusive mutation (down to disjoint field paths), and `take` callers ownership transfer. The checker rejects conflicting aliases and use-after-move, and mutable aliases cannot escape a call—avoiding `'a` annotations while letting independent calls edit disjoint values in parallel.

Copy-on-write shares immutable backing buffers across values: an exclusive owner mutates in place, while a shared buffer clones on write so readers keep their snapshot. Wave 3A extends this model to copy-on-write `Own<T>` boxes (`O(1)` clone, `rc == 1` in-place mutation), and Wave 4B-2's `excl_cow` pass (`crates/sal-mir/src/opt/excl_cow.rs`) proves single-function `Exclusive` (`rc == 1`) boxes so consuming `unbox(take b)` detaches children in place without calling `sal_rt_own_make_unique`. Reference counts and scope exits reclaim memory deterministically without tracing GC. Since SAL 1.1.4, native heap tables for lists, maps, sets, queues, `Own<T>` boxes, pools, strings, bytes, and decimals live in per-thread `thread_local!` state with thread-tagged handles (`HANDLE_TAG_SHIFT = 40`), eliminating runtime lock contention; handles stay thread-affine on the creating thread (while `sal-stdlib-ffi` OS resource `HandleTable`s are process-wide and synchronized). WASM instances each own an isolated linear-memory heap with generational handles. Cross-thread immutable CoW snapshot sharing is planned for Phase 3; embedding safety depends on the host honoring SAL's ownership and effect boundaries. [MVS formal model](../../proofs/SAL/MvsMemory.lean) · [CoW `Own<T>` proof](../../proofs/SAL/Mvs/CowOwn.lean) · [CoW `Own<T>` model](../../models/sal_cow_own.qnt) · [Native runtime](../../crates/sal-native/src/runtime.rs) · [CoW runtime](../../crates/sal-native/src/runtime/cow.rs) · [`Own<T>` runtime](../../crates/sal-native/src/runtime/own.rs)

Pure-by-default calls exclude hidden I/O and ambient mutable state in the checked core, so a pure call with fixed inputs produces deterministic outputs and edits. The 96-core AWS Run 4 burn-in ran **687.3 million concurrent runtime operations** with zero observed races or leaks. [Burn-in scope](FORMAL_VERIFICATION.md#96-core-aws-burn-in)
## Cancellation, `may_suspend`, and planned fibers

- **Cancellation and linear `must` ownership (live stdlib, models & proofs).** Every live linear `must` handle has exactly one accountable owner across every transition—including failed delivery and asynchronous cancellation—where `take` transfers the obligation and consumption discharges it. Shipped stdlib I/O already uses linear `take`-consumed handles in [`stdlib/fs/durable.sal`](../../stdlib/fs/durable.sal) (`StagedWrite` → `SyncedWrite` → `commitRename`). Verified in [ClosuresCancel.lean](../../proofs/SAL/Phase1/ClosuresCancel.lean), [CancelSafety.lean](../../proofs/SAL/Phase1/CancelSafety.lean), [sal_closures_must.qnt](../../models/sal_closures_must.qnt) (`models/sal_closures_*.qnt`), and the planted-bug check [sal_cancel_must_bug.qnt](../../models/sal_cancel_must_bug.qnt).
- **Zero function coloring via `may_suspend` (live compiler & proofs).** `sal-core` derives a `may_suspend` bit per function and propagates it polymorphically through higher-order callbacks so call syntax stays uniform without duplicating sync/async APIs, while effect budgets still govern I/O. Verified in [SuspendPoly.lean](../../proofs/SAL/Phase1/SuspendPoly.lean) and [sal_closures_suspend.qnt](../../models/sal_closures_suspend.qnt).
- **Planned (Phase 3) fiber runtime.** Scoped parent tasks will own spawned children, exchange typed values over channels, signal and join children on cancellation, and suspend lightweight fibers at supported I/O waits on worker threads (with Phase 4+ stackless continuation lowering for hot paths).
## Replay schedules and pin live code

Deterministic simulation testing (DST) fixes initial state, scheduling, and host responses so failing interleavings replay deterministically across message loss, duplication, reordering, clock skew, and crash/restart, catching duplicate execution via delivery tickets. Today, `sal test --replay <trace.itf.json>` replays Quint/Apalache ITF traces directly against executable SAL code (validated by [`models/sal_itf_vault.qnt`](../../models/sal_itf_vault.qnt)). [DST model](../../models/sal_dst_interleaving.qnt) · [Planted replay bug](../../models/sal_dst_interleaving_bug.qnt)

Epoch-pinned hot-swap lets in-flight calls finish on their entry version while an atomic dispatch switch routes new calls to a validated compatible replacement; mismatched ABIs keep current dispatch intact, and old code retires once unpinned. The formal model covers retirement and rollback, and the WASM harness tests concurrent callers under `RwLock`; lock-free publication and SACE dispatch are Phase 3 goals. [Hot-swap model](../../models/sal_hotswap.qnt) · [Lean proofs](../../proofs/SAL/HotSwap.lean) · [WASM harness](../../crates/sal-burnin/src/quality_suites/swap.rs)
## Delivery status

| Capability | Live today | Phase 3 (planned) |
| --- | --- | --- |
| Multicore execution | Host-owned worker threads (thread-affine native handles) and isolated WASM workers. | Scoped SAL tasks, cross-thread immutable CoW snapshots, and work-stealing runtime. |
| Ownership & cancellation | MVS `read`/`edit`/`take`, effect budgets, shipped linear `stdlib/fs/durable.sal` handles, and Lean/Quint cancellation & `must` proofs. | Runtime enforcement of cancellation and channel transfer across tasks. |
| Zero function coloring | Compiler-derived `may_suspend` propagation and higher-order polymorphism + Lean/Quint proofs. | Lightweight fiber suspension at I/O waits. |
| Replay (DST) | Seeded Quint models, planted-bug checks, stress harnesses, and live `sal test --replay <trace.itf.json>` ITF trace replay. | Application-level task replay with injected host effects. |
| Hot-swap | Epoch model, Lean proofs, and concurrent WASM harness. | Lock-free dispatch and epoch retirement in SACE. |

[Design philosophy](PHILOSOPHY.md) · [Systems architecture plan](../design/SYSTEMS_ARCHITECTURE_PLAN.md) · [Roadmap](../ROADMAP.md)

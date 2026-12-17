<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/logo/sal-apollo-mark-dark.svg" />
  <img src="../../assets/logo/sal-apollo-mark-light.svg" alt="SAL" width="40" />
</picture>

# SAL Systems Architecture Plan — CoW `Own<T>`, 2-State RC, Concurrency, Durability & FIR v3

> **Status: Locked architecture plan (Phases 2–3).** Every pillar below is designed to make high-throughput databases, interactive CAD/reactive engines, and distributed services strictly cleaner, faster, and more provable in SAL than in Rust — **without** importing Rust's memory-management types, interior mutability, or lock choreography. See [Philosophy](../explanation/PHILOSOPHY.md), [Concurrency](../explanation/CONCURRENCY.md), and [Roadmap](../ROADMAP.md).

## Non-Negotiable Design Laws (The "Hard No" Boundary)

Every addition in this plan must satisfy SAL's core laws. Reject any design that introduces:

- **Wrapper-type proliferation:** No `Shared<T>`, `Frozen<T>`, `Rc<T>`, `Arc<T>`, or `Weak<T>` in surface syntax. Programmers write normal MVS values (`Own<T>`, `List<T>`, `Map<K, V>`, `Bytes`, `String`, records, choices) with `read` / `edit` / `take`.
- **Interior mutability inside values:** No `OnceLock`, `RefCell`, `Cell`, or `Mutex` hidden inside immutable values. Cache residency and page eviction live strictly at the store/host boundary, never mutated inside a value node.
- **Observable pointer identity:** No raw pointer equality (`Arc::ptr_eq`) or address-dependent semantics. Structural diffing uses explicit deterministic IDs or observationally pure backing-equality short-circuits.
- **Rust-style trait solvers or `'a` lifetimes:** Keep Gleam-style opaque generics, explicit behavior interfaces, and non-escaping views.
- **Unconstrained shared-memory threads:** No raw `thread::spawn` + `Arc<Mutex<T>>` sharing mutable memory across threads.

---

## Pillar 1 · CoW `Own<T>` + Lean-4 2-State Signed Refcount

Unify `Own<T>` onto the same Copy-on-Write model `List`, `Map`, `Set`, and `Queue` already use, and upgrade heap refcounts to a 2-state signed RC word so persistent trees and snapshots scale from 1 core (zero atomics) to 96 cores (zero locks) with **zero new surface types**.

### 1.1 CoW `Own<T>` (Phase 2)

- **Move `Own<T>` onto `CowTable`:** Replace `sal_rt_own_clone`'s $O(N)$ deep clone with an $O(1)$ reference-count bump (identical observable semantics under MVS).
- **Direct-ownership fast path (`own_pass`):** When `own_pass` proves a binding is `Exclusive` (`rc == 1`), emit direct in-place mutation and direct free with zero clone path and zero overhead vs. today.
- **Automatic path-copying on `edit`:** Editing a shared (`rc > 1`) `Own<T>` copies **only that single node** into a fresh `rc == 1` slot and increments `rc` on its immediate child `Own` links ($O(\text{width})$ per level, never deep-copying untouched subtrees). Combined with inline `Array<T, N>` node payloads, a persistent B+tree node is **one contiguous allocation** (zero inner `Vec`, zero `OnceLock`, zero `Box<dyn Fn>`).
- **Iterative $O(1)$-stack drop:** Decrement `rc`; push child `Own` handles onto the explicit worklist only when a node's `rc` reaches `0`. Cycles remain structurally impossible under MVS.
- **`Secret<Own<T>>` invariant:** Secret boxes remain zeroed on final `rc == 0` release (`sal_rt_own_scrub`), matching `Secret<String>` and `Secret<Bytes>` across Native and WASM.
- **Observationally pure `==` short-circuit:** Because SAL forbids interior mutability, two CoW handles referencing the same backing slot are mathematically equal (`slot_a == slot_b => a == b`), allowing $O(1)$ equality short-circuiting without exposing pointer addresses.

### 1.2 2-State Signed Refcount for Cross-Thread Snapshots (Phase 3)

Adopt Lean 4's signed `rc` invariant across all heap objects (`Own`, `List`, `Map`, `Set`, `Queue`, `String`, `Bytes`) so single-threaded and WASM code pays **zero atomic instructions**:

| `rc` state | Domain | Operations |
| --- | --- | --- |
| `rc > 0` (default) | Single-threaded (thread-local) | Non-atomic `rc += 1` / `rc -= 1`; `rc == 1` mutates in place. Zero locks, zero atomics. |
| `rc < 0` (MT immutable) | Cross-thread shared | Atomic refcount updates only; **never mutated in place**. Any `edit` allocates a fresh thread-local `rc = +1` copy of just the touched node on the writing thread. |

- **Incremental $O(\Delta)$ handoff (`mark_shared`):** When a value crosses a Phase 3 task/channel/parallel boundary, `mark_shared(root)` iteratively walks reachable positive-`rc` children, promoting them to the shared slab with negative atomic `rc`, and **stops immediately at any child already marked `< 0`**. Publishing a commit that touched 5 nodes in a 10M-node tree marks only those 5 nodes.
- **Zero lock contention on reads:** Any number of concurrent reader threads read and fork negative-`rc` snapshots with zero `RwLock`, zero poisoned mutexes, and zero data races by construction.
- **Verification gate (required before merge):** Extend [`proofs/SAL/MvsMemory.lean`](../../proofs/SAL/MvsMemory.lean) with value-equivalence proofs for CoW `Own<T>` and `mark_shared` (`rc < 0` immutability + no in-place write), plus a Quint state machine and planted-bug model (`sal_shared_rc_bug.qnt` mutating a `-rc` node in place or forgetting to mark a child) that must fail under `models/check.sh`.

---

## Pillar 2 · Structured Fibers, `EpochWake` & Zero-Code-Change DST (Phase 3)

Replace ad-hoc blocking socket helpers and raw `mio` state-machine boilerplate with one effect-injected structured runtime built directly on SAL's proved `may_suspend` and `CancelSafety.lean` foundations:

- **Single OS readiness backend (`kqueue` / `epoll` / `io_uring`):** Runs lightweight fibers per core (pooled frames in Phase 3; stackless `may_suspend` lowering in Phase 4+). Parked connections consume a small state frame, not an OS thread.
- **Structured `scope` + linear `must` cancellation:** Every spawned fiber is owned by its lexical scope; scope exit or cancellation signals and joins all children, and the `must` checker statically guarantees sockets, locks, and transactions are closed on every cancel path.
- **Mandatory backpressure (`Channel<T>`):** Channels are bounded by default (`send` suspends or returns `Full`).
- **Coalescing external wakeups (`EpochWake`):** A version-counter wake primitive (`notify()` increments epoch; `waitSince(seen) -> newEpoch` suspends until `epoch > seen`). A database commit can wake 10,000 parked subscriber fibers with zero per-commit queuing and automatic coalescing.
- **Zero-code-change Deterministic Simulation Testing (DST):** Because pure SAL forbids ambient clocks, RNG, and I/O, the **exact same compiled code** runs unchanged against either the production OS host or a seeded DST host (virtual clock, deterministic scheduler, packet drop/reorder/duplicate, and simulated disk crashes).

---

## Pillar 3 · Compiler-Certified Deterministic Parallelism (Phase 3)

Eliminate manual `thread::scope` / `AtomicUsize` / `Mutex` speculation boilerplate by turning SAL's static purity into a guaranteed multicore contract:

- **Pure parallel combinators (`parMapOrdered`, `parFold`):** Require callbacks with `effects none` or `effects [alloc]` only (statically forbidding I/O, wall clocks, and shared mutable state).
- **Thread-count-invariant semantics:** `parMapOrdered(items, budget, cancel, f)` speculatively evaluates items on the fixed global work-stealing pool against 2-state RC immutable snapshots, guarantees **bit-identical results, least-indexed error, and exact prefix budget accounting on 1 core or 96 cores**, and halts speculative workers early once the settled prefix fails or exhausts budget.
- **Implicit worker leases:** Nested parallel calls share the calling task's work-stealing pool without spawning OS threads or requiring manual lease threading.
- **Proof-unlocked reductions:** `parFold` uses canonical fixed-shape tree reduction (or unordered reduction when an `associative` `law` is proved by `sal prove`), guaranteeing deterministic results across worker counts.

---

## Pillar 4 · Fail-Closed Durable Storage (`stdlib::fs`) & Crash Simulation (Phase 2–3)

Bring `stdlib::fs` to database/WAL durability grade using SAL's linear `must` handles so POSIX crash-consistency footguns fail at compile time:

- **Linear handles (Phase 2):** `must record File`, `must record Dir`, and `must record FileLock` (impossible to leak descriptors or locks on early `try` returns).
- **Positioned & atomic primitives (Phase 2):** `readExactAt`, `writeAllAt`, `append`, `truncate` (handling `EINTR`/short I/O internally and failing closed on OOB/EOF).
- **Explicit durability separation (Phase 2):** `sync(edit file, SyncStrength::Ordered | PowerLoss) -> Result<AchievedDurability, FsError>` distinguishes write ordering (`fdatasync`) from power-loss durability (`F_FULLFSYNC` / `fsync`) and refuses to silently downgrade `PowerLoss`.
- **Fail-closed directory sync (Phase 2):** Explicit `syncDir(edit dir)` plus strict error propagation in `writeAtomic` (never discarding directory `sync_all` failures).
- **Linear staged replacement (`must record StagedWrite`, Phase 2):** Enforces `stage → sync → commitRename(take staged, edit dir)` at compile time so callers cannot rename an unsynced temp file or abandon it on error.
- **DST power-loss fault injection (Phase 3):** The DST host models write reordering, unsynced directory loss, and torn writes before `PowerLoss` barriers against unmodified SAL code.

---

## Pillar 5 · FIR v3 Value-Semantic Proof Expansion (Phase 2–3)

Because SAL has **no aliasing on `edit`**, **no interior mutability**, and **pure value semantics for containers and CoW `Own<T>`**, FIR v3 verifies real data structures and codecs directly into pure Lean 4 **without separation logic or heap modeling**:

| Stage | FIR addition | Semantic lowering (Lean 4 / SMT) | Unlocks directly |
| --- | --- | --- | --- |
| **FIR 3.1** | `sliceSet` + `Decimal` | Functional update `s.set i v` (sound via MVS exclusivity); `Decimal128` `(mantissa: Int128, scale: UInt8 <= 28)` | `sace-v3/core/tree/diff.sal`, `worth-sal/codec`, financial ledgers, certified check elision |
| **FIR 3.2** | Pure `Bytes`, `String`, `List<T>` | Lean `List` / SMT sequences (`length`, `get`, `set`, `push`, `slice`) | End-to-end binary codecs, WAL framing, canonical JSON, pure graph kernels |
| **FIR 3.3** | CoW `Own<T>` recursive ADTs | Direct Lean 4 `inductive` types (zero cycles, zero pointers) | Production B+tree / Prolly-tree invariants and pure reactive graph transitions proved directly on compiled code |

Effectful `io`/`net`/`ffi` boundaries stay outside FIR by design and are verified via Quint/Apalache protocol models and Phase 3 DST.

---

## Execution Order

1. **Phase 2 (immediate):** `stdlib::fs` fail-closed durability primitives (Pillar 4) + FIR 3.1 (`sliceSet` & `Decimal`, Pillar 5) alongside `sal-ui`/`sal-web`, LSP, SACE Core, and bootstrap.
2. **Phase 2.5 (runtime upgrade):** CoW `Own<T>` on `CowTable` + `own_pass` direct-ownership fast path + `MvsMemory.lean` / Quint proofs (Pillar 1.1), plus FIR 3.2 (`Bytes`/`List` sequences).
3. **Phase 3 (concurrency & proofs):** 2-state signed RC (`mark_shared`, Pillar 1.2), structured fibers + `EpochWake` + DST host (Pillar 2), `parMapOrdered`/`parFold` (Pillar 3), DST storage crash simulator (Pillar 4), and FIR 3.3 CoW `Own<T>` inductive proofs (Pillar 5).

[Pre-bootstrap execution plan](PRE_BOOTSTRAP_EXECUTION_PLAN.md) · [Roadmap](../ROADMAP.md) · [Concurrency](../explanation/CONCURRENCY.md) · [Philosophy](../explanation/PHILOSOPHY.md)

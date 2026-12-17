# SAL 1.1.4: `SAL-7` multi-word container slots (locked contract)

Status: **LOCKED** by Wave 0 (`w0-sal7-slot-contract`). Single sources of truth:

- `crates/sal-mir/src/mir/container_layout.rs`: `elem_slot_layout`, `SlotStorage`,
  `ContainerElemLayout`, `ChildKind`, `words_symbol`, `MAX_SLOT_WORDS`.
- `models/sal_container_slots.qnt`: the slot ownership state machine, with the planted
  negative bug `models/sal_container_slots_bug.qnt` (it must keep failing).

Wave 1 agents compile against these and must not fork their rules. A change needs a new contract
commit that touches the Rust file, the model and this document together.

Implementation status (shipped in 1.1.4; WASM parity shipped in Phase 2 Stage 1): runtime (`runtime/words*.rs`),
LLVM (`llvm/container_words.rs`), Cranelift JIT/AOT (`jit/container_words.rs`), and WASM (`wasm/heap_words*.rs`,
lazily emitted with generational handles and `TargetProfile::WASM.heap = true`) all support multi-word container slots.

## 1. Goals

- Store `Int128`, `UInt128`, records, choices (including the monomorphized `Option` and
  `Result`) and fixed arrays as elements of `List<T>`, `Queue<T>` and `Pool<T>`, as
  `Map<K, V>` keys and values, and as `Set<T>` elements. `Id<T>` stays one packed word for any `T`.
- Zero regressions: no existing single-word `sal_rt_*` function changes its signature, behaviour
  or handle table. A `Word64` slot never reaches a `*_words` entrypoint.
- Still out of scope (fail closed, with a reason): `Own`, `Decimal`, `Slice` / `StrSlice` views,
  `Bytes`, `Pool` and opaque `Handle` words *inside* a multi-word element.

## 2. Slot classification: `elem_slot_layout(mir, ty)`

| `MirType` | Storage | Map key / Set elem |
|---|---|---|
| `Int8`..`Int64`, `UInt8`..`UInt64`, `Bool` | `Word64` | yes (existing rule) |
| `Float32/64`, `Bytes`, `Handle`, `Unit`, `Pool`, `Id` | `Word64` | no |
| `String` *(post-1.1.4 amendment: `ChildKind::Str = 5`)* | `InlineWords { words: 1, has_handles: true }` (owned handle) | no |
| a bare child `List`, `Map`, `Set` or `Queue` (e.g. `List<List<Int>>`) | `InlineWords { words: 1, has_handles: true }` | no |
| `Int128`, `UInt128` | `InlineWords { words: 2, has_handles: false }` | yes |
| `Record`, `Choice`, `Array` | `InlineWords { words: ceil(size_of / 8), has_handles }` | iff every leaf, in every variant, is an integer or `Bool` |
| `Decimal`, `Own`, `Slice`, `StrSlice` (anywhere) | `Err(reason)` | - |
| `Bytes`, `Pool`, `Handle` inside a multi-word value | `Err(reason)` | - |
| over `MAX_SLOT_WORDS` (4096 words, 32 KiB: slots are staged in stack buffers) words, cyclic, unknown, over 16 MiB | `Err(reason)` | - |

- `byte_size` / `byte_align` are the natural `MirModule::size_of` / `align_of` (one
  `layout.rs` authority, no second layout table). A slot is always `slot_words() * 8` bytes.
- `has_handles` is true when some word, in some variant, holds an owned `List`, `Map`, `Set`,
  `Queue`, or `String` handle (`ChildKind::of`). **Post-1.1.4 amendment:** `ChildKind::Str = 5`
  shipped so `String` container elements and record fields are owned `InlineWords` handles with
  `has_handles: true` (reclaimed on container drop on both Native and WASM); `Id` remains a
  packed index. Neither can be a key: `String` compares by content and `Id` keeps today's rule.
- Keys compare canonical words for equality. Floats (`-0.0 == 0.0`, NaN), `String`, `Unit` and
  handles are never keys.
## 3. Canonical word image (all backends, bit-identical)

1. `words = ceil(size_of(T) / 8)`. Word `i` holds bytes `[8i, 8i + 8)` of the value's MIR
   layout image, little-endian. Bytes in `[size_of, words * 8)` are zero.
2. **Pack**: zero an 8-aligned `words * 8` staging buffer. Copy every record field and array
   element at its `layout.rs` offset, recursively. For a **choice**, write the `tag_bytes`-wide
   tag and only the *active* variant's fields, never a whole-value `memcpy`: a stale inactive
   payload would break key equality. `Bool` is one byte, 0 or 1. Narrow integers keep their
   natural width (no extension inside aggregates). `Int128` is the low word, then the high word.
3. **Unpack**: copy exactly `byte_size` bytes out of the `out` buffer into the destination.
   Never write past `size_of(T)` (the same rule as `Own` boxes in `llvm/own.rs`).
4. **kinds** (only when `has_handles`): one byte per word, `ChildKind as u8`:
   `0` plain, `1` List, `2` Map, `3` Set, `4` Queue, `5` Str (`ChildKind::Str`, added post-1.1.4
   for owned `String` elements/fields). Fill it by walking the value like `walk_own`: record
   fields, array elements, and only the *active* variant of a choice. Words of an inactive
   variant, and null (`0`) handles, are `0`. `kinds == null` means all plain.
5. A `Word64` key or value inside a words map is one word, extended exactly like the existing
   single-word ABI.
## 4. Child-handle ownership state machine (`models/sal_container_slots.qnt`)

The runtime owns **one reference per stored child word** (`kinds[i] != 0`, `word != 0`).
"Retain" takes an O(1) CoW alias through that family's existing clone and stores the alias.
"Release" drops the stored alias.

| # | Event | Child effect |
|---|---|---|
| R1 | write (`push`, `set`, map value insert, queue `push`, pool `alloc` / `set`) | retain every new child; the caller keeps its own reference |
| R2 | overwrite (`set`, map `set` on an existing key, pool `set`) | retain the new children **before** releasing the old ones (safe for self-assignment) |
| R3 | remove (map `remove`, pool `free`) | release the removed element's children |
| R4 | queue `pop` | move the children out to the caller (no retain, no release) |
| R5 | read (`get`, `peek`, `key_at`, `val_at`, `get_at`) | **borrowed**, valid until the next mutation or drop of that container through any alias |
| R6 | `sal_rt_words_clone` | O(1) buffer alias, no child change |
| R7 | CoW split (mutation while `rc > 1`) | the private copy retains every live child once |
| R8 | final `sal_rt_words_drop` (`rc` reaches 0), pool drop | release every live child exactly once |

R5 consequence: like `unbox(take = false)`, a borrowed child must never be mutated in place.
MIR takes an alias (`sal_rt_<kind>_clone`) before it binds a borrowed child into a `var`,
passes it as `edit`, or returns it.

Model invariants, which Wave 1 tests must mirror:

- `InvExactWordCount`: every stored slot and every read is exactly `words` words. No tear, no
  truncation.
- `InvRefcountConservation`: `rc(child) == external refs + occurrences in live buffers`.
- `InvNoUseAfterFree`: every handle maps to a live buffer, and every stored or borrowed child
  is live.
- `InvNoLeakedChild`: every live child has an owner.
- `InvBufferRc`: buffer `rc` equals its number of handle aliases.

Planted bug: R8 frees the buffer without releasing its children, so `InvRefcountConservation`
fails.

## 5. C ABI (new entrypoints only; every existing `sal_rt_*` is untouched)

Conventions:

- Every new entrypoint is `#[unsafe(no_mangle)] extern "C"`, and every scalar parameter and
  return is `i64`.
- `src: *const i64` points to exactly `slot_words` readable words. `out: *mut i64` points to
  exactly `slot_words` writable words and is left untouched on a trap. `kinds: *const u8`
  points to `slot_words` bytes, or is null.
- A trap sets the sticky error flag and returns `0` (`trap_zero`). Invalid handles return each
  function's documented "invalid" value, like the single-word twin; a non-null handle that is not
  live (dropped, double-dropped, another thread's) also traps (section 9). Handle `0` is a no-op.
- Words containers live in **new tables** but use the shared `next_handle` space. A single-word
  function handed a words handle (or the reverse) sees an invalid handle.
- A `word_count` outside `1..=MAX_SLOT_WORDS` makes the constructor return `0`.

```rust
// Lifecycle, shared by every words container (dispatch by handle table).
fn sal_rt_words_clone(h: i64) -> i64;                // O(1) CoW alias (R6); 0 if invalid or a pool
fn sal_rt_words_drop(h: i64) -> i64;                 // 1 / 0; final alias releases children (R8)
fn sal_rt_words_rc(h: i64) -> i64;                   // buffer rc (0 if invalid)
fn sal_rt_words_len(h: i64) -> i64;                  // elements / entries / live pool slots
// List<T>
fn sal_rt_list_new_words(word_count: i64) -> i64;
fn sal_rt_list_push_words(h: i64, src: *const i64, kinds: *const u8) -> i64;           // new len (R1)
fn sal_rt_list_get_words(h: i64, idx: i64, out: *mut i64) -> i64;                     // 1 | trap (R5)
fn sal_rt_list_set_words(h: i64, idx: i64, src: *const i64, kinds: *const u8) -> i64;  // 1 | trap, atomic (R2)
// Map<K, V>: insertion-ordered; keys are canonical words and never hold handles
fn sal_rt_map_new_words(key_words: i64, val_words: i64) -> i64;
fn sal_rt_map_set_words(h: i64, key: *const i64, val: *const i64, val_kinds: *const u8) -> i64; // as sal_rt_map_set
fn sal_rt_map_get_words(h: i64, key: *const i64, out: *mut i64) -> i64;   // 1 | trap if absent
fn sal_rt_map_has_words(h: i64, key: *const i64) -> i64;                  // 1 / 0
fn sal_rt_map_remove_words(h: i64, key: *const i64) -> i64;               // 1 / 0 (R3)
fn sal_rt_map_key_at_words(h: i64, idx: i64, out: *mut i64) -> i64;      // 1 | trap
fn sal_rt_map_val_at_words(h: i64, idx: i64, out: *mut i64) -> i64;      // 1 | trap
// Set<T>: insertion-ordered canonical-word elements (no handles)
fn sal_rt_set_new_words(word_count: i64) -> i64;
fn sal_rt_set_insert_words(h: i64, src: *const i64) -> i64;               // as sal_rt_set_insert
fn sal_rt_set_contains_words(h: i64, src: *const i64) -> i64;             // 1 / 0
fn sal_rt_set_remove_words(h: i64, src: *const i64) -> i64;               // as sal_rt_set_remove
fn sal_rt_set_get_at_words(h: i64, idx: i64, out: *mut i64) -> i64;       // 1 | trap
// Queue<T>
fn sal_rt_queue_new_words(word_count: i64) -> i64;
fn sal_rt_queue_push_words(h: i64, src: *const i64, kinds: *const u8) -> i64;  // new len (R1)
fn sal_rt_queue_pop_words(h: i64, out: *mut i64) -> i64;                       // 1 | trap; moves children (R4)
fn sal_rt_queue_peek_words(h: i64, out: *mut i64) -> i64;                      // 1 | trap; borrowed (R5)
// Pool<T> (generational Id, see section 9; no clone)
fn sal_rt_pool_new_words(word_count: i64, capacity: i64) -> i64;   // poolNew: capacity -1 = default 65_536
fn sal_rt_pool_new_bounded_words(word_count: i64, capacity: i64) -> i64;   // poolNewBounded: capacity < 0 traps
fn sal_rt_pool_alloc_words(h: i64, src: *const i64, kinds: *const u8) -> i64;          // Id | -1 (R1)
fn sal_rt_pool_get_words(h: i64, id: i64, out: *mut i64) -> i64;                       // 1 | trap
fn sal_rt_pool_set_words(h: i64, id: i64, src: *const i64, kinds: *const u8) -> i64;   // 1 / 0 (R2)
fn sal_rt_pool_free_words(h: i64, id: i64) -> i64;                                     // 1 / 0 (R3)
fn sal_rt_pool_is_live_words(h: i64, id: i64) -> i64;
fn sal_rt_pool_capacity_words(h: i64) -> i64;
```

- `words_symbol` maps each existing single-word symbol to its twin. `clone`, `drop`, `rc` and
  `len` map to `sal_rt_words_*`, `pool_new` maps to `sal_rt_pool_new_words`, and every other op
  (including `pool_new_bounded`) maps to `{symbol}_words`.
- **Unsafe boundary:** only `runtime/words_ffi.rs` may hold `unsafe` (`from_raw_parts` with
  `// SAFETY:`, null and negative checks, mirroring `sal_rt_str_from_utf8`). The core takes
  `&[i64]`, `&mut [i64]` and `Option<&[u8]>` and is `#![forbid(unsafe_code)]`.
- **WASM:** the same import names and arity. A pointer is a linear-memory byte address
  (zero-extended into the `i64`), and null is `0`. The host bounds-checks
  `ptr + 8 * words <= memory.len()` (trap otherwise), then reads or writes little-endian words.
- `sal_rt_live_allocations` also counts words buffers and pools. That count is 0 when they are
  unused, so existing programs see no change. `reset_runtime_state` clears the new tables, and
  `runtime_symbols` registers every new symbol.

## 6. MIR and lowering contract

- MIR keeps container ops as `MirExprKind::Runtime { symbol: <existing single-word name> }`,
  with aggregate-typed value arguments and results. The container type arguments pick the slot:
  `List`, `Queue`, `Pool` and `Set` use the element. `Map` uses the words variant when the key
  **or** the value is `InlineWords` (`key_words` / `val_words = slot_words()`).
- When the slot is `InlineWords`, a backend calls `words_symbol(symbol)` and passes:
  - `slot_words` constants to constructors,
  - canonical staging-buffer pointers for `src` / `key` / `out`,
  - a `kinds` array if `has_handles`, else null.
- `verify_mir`: `word_problem` / `key_problem` become `elem_slot_layout` / `can_be_map_key`.
  Aggregate `Runtime` arguments and results are allowed only on words-slot container ops.
- Checker (`native_word_violation`): accepts exactly what `elem_slot_layout` accepts, at the AST
  level, and keeps opaque type parameters for MIR after monomorphization.

## 7. Wave 1 split (4 parallel Track A agents) — ✅ Shipped in SAL 1.1.4

All 4 agents share the same rules:

- Commit compiling slices.
- Files stay at or under 450 lines, and symbols at or under 120 lines.
- `$SGP analyze orphans` reports `total: 0`.
- Existing single-word tests stay green.
- No edits to `container_layout.rs` (that is a contract change).

| Agent | Owns (create / edit) | Must prove |
|---|---|---|
| **A1 Runtime** `w1-sal7-runtime` | new `crates/sal-native/src/runtime/{words.rs, words_keyed.rs, words_pool.rs, words_ffi.rs}`; `crates/sal-native/src/runtime.rs` (state fields, `pub use`, `runtime_symbols`, reset, live allocations); new `crates/sal-native/tests/runtime_words.rs`; `models/check.sh` (register section 11 below) | R1 to R8 plus the 5 model invariants as runtime tests (child `sal_rt_list_rc`, zero live allocations after drops, CoW split retains, R2 self-assign, R4 move); `runtime_rt` and `pool_cow_exec` unchanged and green |
| **A2 LLVM** `w1-sal7-llvm` | new `crates/sal-native/src/llvm/container_words.rs`; hook-only edits in `llvm/expr.rs` (`Runtime` dispatch) and the aggregate-result site; new `crates/sal-native/tests/llvm_container_words.rs` | canonical pack (zeroed, active variant only), `kinds` via an active-variant walk, unpack of exactly `byte_size`; IR for existing `List<Int>` programs byte-identical |
| **A3 Cranelift + WASM** `w1-sal7-clif-wasm` | new `crates/sal-native/src/jit/container_words.rs` and `crates/sal-native/src/wasm/container_words.rs`; hook edits in `jit/expr.rs`, `wasm/expr.rs` and `wasm/host.rs` (import signatures, host linear-memory dispatch); new `crates/sal-native/tests/clif_wasm_container_words.rs` | same packing rules as A2; JIT, AOT and WASM agree with LLVM on every case; out-of-bounds WASM pointers trap |
| **A4 Checker / Verifier + C11 / Rust / JS** `w1-sal7-front-emit` | `crates/sal-core/src/checker/wellformed.rs`, `crates/sal-mir/src/mir/{verify_own.rs, verify_expr.rs}`, borrowed-child alias insertion in `crates/sal-mir/src/mir/{intrinsics.rs, poly.rs}`; `crates/sal-emit/src/emit/{c_expr.rs, rust_expr.rs, js_expr.rs}` plus their gates; new `crates/sal-mir/tests/sal7_wellformed.rs` and `crates/sal-emit/tests/sal7_emit_containers.rs` | checker, `verify_mir` and `elem_slot_layout` accept the same set (cross-check over every `MirType` form); emitters keep value semantics (a record with a container field is copied on insert and read); keys only where `can_be_map_key` |

Ordering:

- A2, A3 and A4 build against the signatures above immediately.
- End-to-end execution tests for A2 and A3 land after A1's runtime commit. Before that, they
  assert on IR / CLIF / WASM shape.
- After all four tracks land, the coordinator runs one cross-backend parity matrix:
  `List<Pt>`, `Map<Pt, Shape>`, `Set<Int128>`, `Queue<Option<Int>>`, `Pool<Holder>`,
  CoW split, child drop.
## 8. Verification commands (Ubuntu, `sgp test`)

```bash
cargo test -p sal-mir --lib container_layout
cargo clippy --workspace --all-targets -- -D warnings
cd models && quint test sal_container_slots.qnt --seed=0x5a1
quint run sal_container_slots.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 --seed=0x5a1 --n-threads=1
quint run sal_container_slots_bug.qnt --invariant=InvAll --max-samples=500 --max-steps=40 --seed=0x22 \
  --n-threads=1 --hide=before --invariants InvRefcountConservation   # must report a violation
```

`models/check.sh` section 11 (added by A1):
`quint test` and `quint run` for `sal_container_slots.qnt`, then
`run_bug sal_container_slots_bug.qnt 0x22 InvRefcountConservation`.

## 9. Stress Wave 2A amendments (P0-13, P0-15, P0-17b, P1-07, P1-21, P1-26..28)

- **Bare child containers** (`List<List<T>>`, `Map<K, List<T>>`, `Queue<List<T>>`,
  `Pool<List<T>>`) are one-word `InlineWords` slots with `has_handles`, so R1..R8 retain and
  release them like a record field. `List<Int>` / `Map<Int, Int>` stay `Word64`, byte for byte.
- **R5 transient reads**: MIR aliases a borrowed child only when the read escapes (bound, passed
  as `edit` / `take`, stored, returned, or read across a releasing op on the same root). A read
  consumed in place (`listLength(listGet(xs, 0).fields)`, a match scrutinee, a query) takes no
  alias, so no clone leaks; named bindings keep ownership of their alias.
- **`asSlice` over a multi-word `List`**: sized by `sal_rt_words_len`; a list-backed `sliceGet`
  reads through `sal_rt_list_get_words` on LLVM, Cranelift JIT and AOT alike.
- **Handles**: each thread tags its handles with a process-unique tag, `(tag << 40) | n`, so a
  handle from another thread never names a live container here; handle `0` stays null.
- **Stale handles fail closed**: any non-null handle that is not live in the expected table traps
  (sticky flag, every container op is error-checked), including a second drop; dropping `0` is a
  no-op (MaybeNull).
- **Removal** (`mapRemove`, `setRemove`, words and single-word): tombstones plus compaction once
  tombstones outnumber live entries (>= 32 slots); `mapKeyAt` / `mapValAt` / `setGetAt` index the
  live entries in insertion order, exactly as before.
- **Pools**: `poolNewBounded(cap < 0)` traps for every slot kind. An `Id` is
  `slot | generation << 24` with process-unique generations, so an `Id` of pool A never reads,
  writes or frees a slot of pool B (stale and foreign `Id`s read as stale).
- **Slot limit**: `MAX_SLOT_WORDS` is 4096 words (32 KiB); a larger element is rejected at
  lowering with "container slot limit" instead of overflowing the stack at run time.

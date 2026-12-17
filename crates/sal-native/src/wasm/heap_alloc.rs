//! Segregated-fit free lists + bump allocator over WebAssembly 1.0 linear memory.
//!
//! Every block is 8-byte aligned with an 8-byte header `[size_u32, next_or_magic_u32]` right
//! before its payload: `size` is the payload capacity (a multiple of 8), the second word is
//! [`BLOCK_LIVE`] while allocated and the next free payload pointer (`0` = end) while free.
//! Payloads are zeroed on allocation.
//!
//! Requests up to [`MAX_SMALL`] bytes round up to a power-of-two class (`8 << k`, `k <
//! LARGE_CLASS`) and reuse a freed block of exactly that class in O(1); larger requests take the
//! best-fitting block of the large list. Blocks are never split, so a free block always fits a
//! later request of its own class: a workload that repeats the same allocation pattern (a `List`
//! growing 32 -> 64 -> 128 bytes, then dropped) reuses its blocks and the heap stays flat, where
//! first-fit splitting without coalescing bumped fresh memory every round. `$heap_free` points at
//! the class-head table (`LARGE_CLASS + 1` `u32` heads), carved lazily by the first allocation.

use super::heap_mem::{HEAP_MEMCOPY, HEAP_ZERO};
use super::{BLOCK_HEADER, BLOCK_LIVE, HEAP_BUMP, HEAP_FREE, HeapEnv, HeapHelperSpec, MAX_ALLOC};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// `(size: i32) -> i32`: zeroed payload of at least `size` bytes; traps on a negative or
/// oversized request and on OOM past `max_pages`.
pub(crate) const HEAP_ALLOC: &str = "__sal_heap_alloc";

/// `(ptr: i32)`: returns a live block to the free list (`0` is a no-op); traps on an invalid or
/// already freed pointer.
pub(crate) const HEAP_FREE_FN: &str = "__sal_heap_free";

/// `(ptr: i32)`: zero-scrubs the whole payload, then frees it (`Secret<T>` buffers).
pub(crate) const HEAP_ZERO_FREE: &str = "__sal_heap_zero_free";

/// `(ptr: i32) -> i32`: payload capacity of a live block; traps unless `ptr` is one.
pub(crate) const HEAP_CHECK: &str = "__sal_heap_check";

/// `(ptr: i32, new_size: i32) -> i32`: new block holding the first `min(cap, new_size)` bytes
/// of `ptr` (which is freed); `ptr = 0` allocates.
pub(crate) const HEAP_REALLOC: &str = "__sal_heap_realloc";

/// `(class: i32, need: i32) -> i32`: unlinks a free block of `class` (the large class: the
/// smallest of capacity `>= need`), or `0`.
const HEAP_TAKE_FREE: &str = "__sal_heap_take_free";

/// Largest payload served by a power-of-two class (`8 << (LARGE_CLASS - 1)`).
const MAX_SMALL: i32 = 65_536;

/// Class index of the best-fit large list (also the count of power-of-two classes).
const LARGE_CLASS: i32 = 14;

/// Bytes of the class-head table (one `u32` head per class, padded to 8).
const TABLE_BYTES: i32 = (LARGE_CLASS + 1) * 4 + 4;

/// `(need: i32) -> i32`: carves a fresh block at `$heap_bump`, growing memory as needed.
const HEAP_BUMP_ALLOC: &str = "__sal_heap_bump_alloc";

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls alloc_body
// @sace-calls take_free_body
// @sace-calls bump_body
// @sace-calls check_body
// @sace-calls free_body
// @sace-calls zero_free_body
// @sace-calls realloc_body
/// The allocator family, resolved lazily by [`super::HeapRegistry`].
pub(crate) const ALLOC_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: HEAP_ALLOC, params: &[I32], results: &[I32], locals: &[(3, I32)], build: alloc_body },
    HeapHelperSpec { name: HEAP_TAKE_FREE, params: &[I32, I32], results: &[I32], locals: &[(6, I32)], build: take_free_body },
    HeapHelperSpec { name: HEAP_BUMP_ALLOC, params: &[I32], results: &[I32], locals: &[(1, I32), (1, I64)], build: bump_body },
    HeapHelperSpec { name: HEAP_CHECK, params: &[I32], results: &[I32], locals: &[], build: check_body },
    HeapHelperSpec { name: HEAP_FREE_FN, params: &[I32], results: &[], locals: &[(1, I32)], build: free_body },
    HeapHelperSpec { name: HEAP_ZERO_FREE, params: &[I32], results: &[], locals: &[], build: zero_free_body },
    HeapHelperSpec { name: HEAP_REALLOC, params: &[I32, I32], results: &[I32], locals: &[(2, I32)], build: realloc_body },
];

/// Pushes `ptr - off` for the `i32` in local `ptr` (header words sit below the payload).
fn below(c: &mut CodeBuf, ptr: u32, off: i32) {
    c.local_get(ptr);
    c.i32_const(off);
    c.op(0x6B); // i32.sub
}

/// Pushes the class of the capacity in local `size`: `LARGE_CLASS` above [`MAX_SMALL`], else
/// `ceil(log2(size)) - 3` (`ceil`, the class serving a request) or `floor(log2(size)) - 3` (the
/// class a freed block can serve; equal for the power-of-two capacities this allocator mints).
fn push_class(c: &mut CodeBuf, size: u32, ceil: bool) {
    c.i32_const(LARGE_CLASS);
    if ceil {
        c.i32_const(29);
        c.local_get(size);
        c.i32_const(1);
        c.op(0x6B);
    } else {
        c.i32_const(28);
        c.local_get(size);
    }
    c.op(0x67); // i32.clz
    c.op(0x6B);
    c.local_get(size);
    c.i32_const(MAX_SMALL);
    c.op(0x4B); // i32.gt_u
    c.op(0x1B); // select
}

/// Pushes the address of the class-head word of the class in local `k`.
fn push_head_addr(c: &mut CodeBuf, k: u32) {
    c.global_get(HEAP_FREE);
    c.local_get(k);
    c.i32_const(2);
    c.op(0x74); // i32.shl
    c.op(0x6A);
}

// @sace-calls trap_if_top
// @sace-calls call_internal
// @sace-calls exit
// @sace-calls below
// @sace-calls push_class
/// `HeapAlloc` (param 0 `size`; locals 1 `need`, 2 `p`, 3 `class`).
fn alloc_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(0);
    c.op(0x48); // i32.lt_s
    c.local_get(0);
    c.i32_const(MAX_ALLOC);
    c.op(0x4A); // i32.gt_s
    c.op(0x72); // i32.or
    trap_if_top(c, env.exit());
    c.local_get(0);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(-8);
    c.op(0x71); // i32.and
    c.local_set(1);
    c.local_get(1);
    c.op(0x45); // i32.eqz
    c.if_void();
    c.i32_const(8);
    c.local_set(1);
    c.end();
    // First allocation: carve the zeroed class-head table.
    c.global_get(HEAP_FREE);
    c.op(0x45);
    c.if_void();
    c.i32_const(TABLE_BYTES);
    c.call_internal(HEAP_BUMP_ALLOC);
    c.local_set(2);
    c.local_get(2);
    c.i32_const(TABLE_BYTES);
    c.call_internal(HEAP_ZERO);
    c.local_get(2);
    c.global_set(HEAP_FREE);
    c.end();
    push_class(c, 1, true);
    c.local_set(3);
    c.local_get(3);
    c.i32_const(LARGE_CLASS);
    c.op(0x49); // i32.lt_u: a small class allocates its whole power-of-two capacity
    c.if_void();
    c.i32_const(8);
    c.local_get(3);
    c.op(0x74);
    c.local_set(1);
    c.end();
    c.local_get(3);
    c.local_get(1);
    c.call_internal(HEAP_TAKE_FREE);
    c.local_set(2);
    c.local_get(2);
    c.if_void();
    // A reused block may hold stale bytes: zero its whole capacity.
    c.local_get(2);
    below(c, 2, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.call_internal(HEAP_ZERO);
    c.local_get(2);
    c.ret();
    c.end();
    c.local_get(1);
    c.call_internal(HEAP_BUMP_ALLOC);
}

// @sace-calls below
// @sace-calls push_head_addr
/// `HeapTakeFree` (params 0 `class`, 1 `need`; locals 2 `head`, 3 `prev`, 4 `cur`, 5 `best`,
/// 6 `best_prev`, 7 `best_cap`): pops a small class, or unlinks the best fit of the large list.
fn take_free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    push_head_addr(c, 0);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, 0);
    c.local_set(4);
    c.local_get(0);
    c.i32_const(LARGE_CLASS);
    c.op(0x47); // i32.ne
    c.if_void();
    c.local_get(4);
    c.if_void();
    c.local_get(2);
    below(c, 4, 4);
    c.load_val(I32, 0);
    c.store_val(I32, 0);
    below(c, 4, 4);
    c.i32_const(BLOCK_LIVE);
    c.store_val(I32, 0);
    c.end();
    c.local_get(4);
    c.ret();
    c.end();
    c.i32_const(-1);
    c.local_set(7);
    c.block_void();
    c.loop_void();
    c.local_get(4);
    c.op(0x45);
    c.br_if(1);
    // `need <= cap(cur) < best_cap` (unsigned; `best_cap` starts at `u32::MAX`).
    below(c, 4, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.local_get(1);
    c.op(0x4F); // i32.ge_u
    below(c, 4, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.local_get(7);
    c.op(0x49); // i32.lt_u
    c.op(0x71);
    c.if_void();
    c.local_get(4);
    c.local_set(5);
    c.local_get(3);
    c.local_set(6);
    below(c, 4, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.local_set(7);
    c.end();
    c.local_get(4);
    c.local_set(3);
    below(c, 4, 4);
    c.load_val(I32, 0);
    c.local_set(4);
    c.br(0);
    c.end();
    c.end();
    c.local_get(5);
    c.op(0x45);
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    // Unlink `best` from its predecessor (or the large head), then mark it live.
    c.local_get(6);
    c.if_void();
    below(c, 6, 4);
    below(c, 5, 4);
    c.load_val(I32, 0);
    c.store_val(I32, 0);
    c.else_();
    c.local_get(2);
    below(c, 5, 4);
    c.load_val(I32, 0);
    c.store_val(I32, 0);
    c.end();
    below(c, 5, 4);
    c.i32_const(BLOCK_LIVE);
    c.store_val(I32, 0);
    c.local_get(5);
}

// @sace-calls exit
// @sace-calls trap_if_top
/// `HeapBumpAlloc` (param 0 `need`; locals 1 `hdr`, 2 `end: i64`).
fn bump_body(c: &mut CodeBuf, env: &HeapEnv) {
    let max_bytes = i64::from(env.max_pages) * 65_536;
    c.global_get(HEAP_BUMP);
    c.local_set(1);
    c.local_get(1);
    c.op(0xAD); // i64.extend_i32_u
    c.local_get(0);
    c.op(0xAD);
    c.op(0x7C); // i64.add
    c.i64_const(i64::from(BLOCK_HEADER));
    c.op(0x7C);
    c.local_set(2);
    c.local_get(2);
    c.i64_const(max_bytes);
    c.op(0x56); // i64.gt_u
    trap_if_top(c, env.exit());
    c.local_get(2);
    c.op(0x3F); // memory.size
    c.op(0x00);
    c.op(0xAD);
    c.i64_const(16);
    c.op(0x86); // i64.shl
    c.op(0x56);
    c.if_void();
    c.local_get(2);
    c.i64_const(65_535);
    c.op(0x7C);
    c.i64_const(16);
    c.op(0x88); // i64.shr_u
    c.op(0xA7); // i32.wrap_i64
    c.op(0x3F);
    c.op(0x00);
    c.op(0x6B);
    c.op(0x40); // memory.grow
    c.op(0x00);
    c.i32_const(-1);
    c.op(0x46); // i32.eq
    trap_if_top(c, env.exit());
    c.end();
    c.local_get(1);
    c.local_get(0);
    c.store_val(I32, 0);
    c.local_get(1);
    c.i32_const(BLOCK_LIVE);
    c.store_val(I32, 4);
    c.local_get(2);
    c.op(0xA7);
    c.global_set(HEAP_BUMP);
    c.local_get(1);
    c.i32_const(BLOCK_HEADER);
    c.op(0x6A);
}

// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls below
/// `HeapCheck` (param 0 `ptr`): in `[heap_base + 8, $heap_bump)`, 8-aligned, live header, and
/// `ptr + size <= $heap_bump` (checked as `size <= $heap_bump - ptr`, which cannot overflow), so a
/// forged magic word with an out-of-range size traps.
fn check_body(c: &mut CodeBuf, env: &HeapEnv) {
    let first = i32::try_from(env.heap_base).unwrap_or(i32::MAX).saturating_add(BLOCK_HEADER);
    c.local_get(0);
    c.i32_const(first);
    c.op(0x49); // i32.lt_u
    c.local_get(0);
    c.global_get(HEAP_BUMP);
    c.op(0x4F);
    c.op(0x72);
    c.local_get(0);
    c.i32_const(7);
    c.op(0x71);
    c.op(0x72);
    trap_if_top(c, env.exit());
    below(c, 0, 4);
    c.load_val(I32, 0);
    c.i32_const(BLOCK_LIVE);
    c.op(0x47); // i32.ne
    trap_if_top(c, env.exit());
    c.global_get(HEAP_BUMP);
    c.local_get(0);
    c.op(0x6B);
    below(c, 0, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.op(0x49); // i32.lt_u: `$heap_bump - ptr < size`
    trap_if_top(c, env.exit());
    below(c, 0, BLOCK_HEADER);
    c.load_val(I32, 0);
}

// @sace-calls below
// @sace-calls push_class
// @sace-calls push_head_addr
/// `HeapFree` (param 0 `ptr`; local 1 `size`, then its class): pushes the block on the head of
/// the class it can serve.
fn free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    c.local_get(0);
    c.call_internal(HEAP_CHECK);
    c.local_set(1);
    push_class(c, 1, false);
    c.local_set(1);
    below(c, 0, 4);
    push_head_addr(c, 1);
    c.load_val(I32, 0);
    c.store_val(I32, 0);
    push_head_addr(c, 1);
    c.local_get(0);
    c.store_val(I32, 0);
}

/// `HeapZeroFree` (param 0 `ptr`).
fn zero_free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    c.local_get(0);
    c.local_get(0);
    c.call_internal(HEAP_CHECK);
    c.call_internal(HEAP_ZERO);
    c.local_get(0);
    c.call_internal(HEAP_FREE_FN);
}

/// `HeapRealloc` (params 0 `ptr`, 1 `new_size`; locals 2 `old_cap`, 3 `out`): the old block is
/// zero-scrubbed before it rejoins the free list, so growing a buffer never leaves a copy behind.
fn realloc_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x45);
    c.if_void();
    c.local_get(1);
    c.call_internal(HEAP_ALLOC);
    c.ret();
    c.end();
    c.local_get(0);
    c.call_internal(HEAP_CHECK);
    c.local_set(2);
    c.local_get(1);
    c.call_internal(HEAP_ALLOC);
    c.local_set(3);
    c.local_get(3);
    c.local_get(0);
    c.local_get(2);
    c.local_get(1);
    c.local_get(2);
    c.local_get(1);
    c.op(0x49); // i32.lt_u
    c.op(0x1B); // select: min(old_cap, new_size)
    c.call_internal(HEAP_MEMCOPY);
    // The old block may hold `Secret<Bytes>` / `Secret<String>` plaintext: scrub it before reuse.
    c.local_get(0);
    c.call_internal(HEAP_ZERO_FREE);
    c.local_get(3);
}

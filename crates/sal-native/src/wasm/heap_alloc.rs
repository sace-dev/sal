//! First-fit free-list + bump allocator over WebAssembly 1.0 linear memory.
//!
//! Every block is 8-byte aligned with an 8-byte header `[size_u32, next_or_magic_u32]` right
//! before its payload: `size` is the payload capacity (a multiple of 8), the second word is
//! [`BLOCK_LIVE`] while allocated and the next free payload pointer (`0` = end) while free.
//! Payloads are zeroed on allocation. Free blocks are reused first-fit and split when the rest
//! can hold a header plus 8 bytes; they are not coalesced.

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

/// `(need: i32) -> i32`: unlinks (and splits) the first free block of capacity `>= need`, or `0`.
const HEAP_TAKE_FREE: &str = "__sal_heap_take_free";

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
    HeapHelperSpec { name: HEAP_ALLOC, params: &[I32], results: &[I32], locals: &[(2, I32)], build: alloc_body },
    HeapHelperSpec { name: HEAP_TAKE_FREE, params: &[I32], results: &[I32], locals: &[(4, I32)], build: take_free_body },
    HeapHelperSpec { name: HEAP_BUMP_ALLOC, params: &[I32], results: &[I32], locals: &[(1, I32), (1, I64)], build: bump_body },
    HeapHelperSpec { name: HEAP_CHECK, params: &[I32], results: &[I32], locals: &[], build: check_body },
    HeapHelperSpec { name: HEAP_FREE_FN, params: &[I32], results: &[], locals: &[], build: free_body },
    HeapHelperSpec { name: HEAP_ZERO_FREE, params: &[I32], results: &[], locals: &[], build: zero_free_body },
    HeapHelperSpec { name: HEAP_REALLOC, params: &[I32, I32], results: &[I32], locals: &[(2, I32)], build: realloc_body },
];

/// Pushes `ptr - off` for the `i32` in local `ptr` (header words sit below the payload).
fn below(c: &mut CodeBuf, ptr: u32, off: i32) {
    c.local_get(ptr);
    c.i32_const(off);
    c.op(0x6B); // i32.sub
}

// @sace-calls trap_if_top
// @sace-calls call_internal
// @sace-calls exit
// @sace-calls below
/// `HeapAlloc` (param 0 `size`; locals 1 `need`, 2 `p`).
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
/// `HeapTakeFree` (param 0 `need`; locals 1 `prev`, 2 `cur`, 3 `size`, 4 `rest`).
fn take_free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(HEAP_FREE);
    c.local_set(2);
    c.block_void();
    c.loop_void();
    c.local_get(2);
    c.op(0x45);
    c.br_if(1);
    below(c, 2, BLOCK_HEADER);
    c.load_val(I32, 0);
    c.local_set(3);
    c.local_get(3);
    c.local_get(0);
    c.op(0x4F); // i32.ge_u
    c.if_void();
    c.local_get(3);
    c.local_get(0);
    c.op(0x6B);
    c.i32_const(2 * BLOCK_HEADER);
    c.op(0x4F);
    c.if_void();
    // Split: the rest starts right after `need` payload bytes and inherits `cur`'s link.
    c.local_get(2);
    c.local_get(0);
    c.op(0x6A);
    c.i32_const(BLOCK_HEADER);
    c.op(0x6A);
    c.local_set(4);
    below(c, 4, BLOCK_HEADER);
    c.local_get(3);
    c.local_get(0);
    c.op(0x6B);
    c.i32_const(BLOCK_HEADER);
    c.op(0x6B);
    c.store_val(I32, 0);
    below(c, 4, 4);
    below(c, 2, 4);
    c.load_val(I32, 0);
    c.store_val(I32, 0);
    below(c, 2, BLOCK_HEADER);
    c.local_get(0);
    c.store_val(I32, 0);
    c.else_();
    below(c, 2, 4);
    c.load_val(I32, 0);
    c.local_set(4);
    c.end();
    c.local_get(1);
    c.op(0x45);
    c.if_void();
    c.local_get(4);
    c.global_set(HEAP_FREE);
    c.else_();
    below(c, 1, 4);
    c.local_get(4);
    c.store_val(I32, 0);
    c.end();
    below(c, 2, 4);
    c.i32_const(BLOCK_LIVE);
    c.store_val(I32, 0);
    c.local_get(2);
    c.ret();
    c.end();
    c.local_get(2);
    c.local_set(1);
    below(c, 2, 4);
    c.load_val(I32, 0);
    c.local_set(2);
    c.br(0);
    c.end();
    c.end();
    c.i32_const(0);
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
/// `HeapFree` (param 0 `ptr`).
fn free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    c.local_get(0);
    c.call_internal(HEAP_CHECK);
    c.drop_();
    below(c, 0, 4);
    c.global_get(HEAP_FREE);
    c.store_val(I32, 0);
    c.local_get(0);
    c.global_set(HEAP_FREE);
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

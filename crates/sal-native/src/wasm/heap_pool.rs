//! `Pool<T>` (`tag::POOL`) over the linear-memory heap: the bounded generational slab of
//! `runtime::pool` (`GenArena<i64>`, `sal_rt_pool_*`) with the same packed `Id` encoding.
//!
//! An `Id` packs the slot index in its low [`ID_INDEX_BITS`] bits under a generation that is
//! unique across every pool of the module (the `$pool_gen` heap global, from [`GEN_START`] and
//! below `2^39`, so an `Id` is never negative): a stale `Id` (its slot freed, maybe reused) or a
//! foreign one (minted by another pool) never names a live slot. Freed slots are recycled LIFO.
//!
//! The pool handle's slot owns one block (`ptr`), with `len` = live slots and `cap` = slots the
//! block holds: `[capacity: i64, used: u32, free: u32]` (`used` slots ever handed out, `free` =
//! the recycled slot index + 1, `0` = none), then 16-byte slots `[generation: i64, value: i64]`.
//! A free slot's generation is `-1` and its value word links the next free index + 1.
//!
//! Mirroring the runtime's results: `poolAlloc` returns `-1` when the pool is full (live count
//! at `capacity`, or every index used), `poolSet` / `poolFree` / `poolIsLive` return `0` for a
//! stale or foreign `Id`, and `poolGet` traps on one. A stale pool handle traps; a null one is a
//! silent no-op (`poolGet` traps); a negative `poolNewBounded` capacity traps.
//!
//! The inner pool of a multi-word pool (`heap_words_pool.rs`) holds raw box pointers, so its slot
//! carries `aux == 1` and only the `__sal_ipool_*` twins (`INNER = true`) accept it: every
//! user-facing `sal_rt_pool_*` helper traps on it like on a foreign handle, and vice versa.

use super::heap_alloc::{HEAP_ALLOC, HEAP_REALLOC};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT};
use super::heap_map_core::bump;
use super::heap_queue::ret_if_null;
use super::{HeapEnv, HeapHelperSpec, POOL_GEN, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// Pool block header fields.
const CAPACITY: u32 = 0;

const USED: u32 = 8;
const FREE: u32 = 12;

/// Pool block header bytes; slot `i` starts at `HDR + 16 * i`.
const HDR: u32 = 16;

const HDR_SIZE: i32 = 16;

/// Slot words (offsets past [`HDR`]).
const GEN: u32 = HDR;

const VAL: u32 = HDR + 8;

/// Bits of a packed `Id` holding the slot index.
pub(crate) const ID_INDEX_BITS: i64 = 24;

/// Most slots one pool may address.
const MAX_SLOTS: i32 = 1 << 24;

/// Exclusive generation bound (every packed `Id` stays non-negative).
const MAX_GEN: i64 = 1 << 39;

/// First generation `$pool_gen` hands out (the runtime's first reserved generation block).
pub(crate) const GEN_START: i64 = 4096;

/// `sal_rt_pool_new` capacity (`runtime::pool::DEFAULT_POOL_CAPACITY`).
const DEFAULT_CAPACITY: i64 = 65_536;

/// `() -> i64`: the next module-wide generation, or `-1` once `2^39` are used up. Its presence
/// in a module adds the `$pool_gen` heap global.
pub(crate) const POOL_FRESH_GEN: &str = "__sal_pool_fresh_gen";

/// `(h: i64, id: i64) -> i32`: the slot address of live `id` in pool `h` (validated, trapping on
/// a null or stale handle), or `0` when `id` is stale, foreign, or out of range.
const POOL_FIND: &str = "__sal_pool_find";

/// `(slot: i32) -> i32`: grows the pool block (doubling from 4, capped at the capacity and
/// [`MAX_SLOTS`]), repoints the handle slot at it, and returns it.
const POOL_GROW: &str = "__sal_pool_grow";

const POOL_NEW_BOUNDED: &str = "sal_rt_pool_new_bounded";

/// `[user, inner]` names of [`POOL_FIND`] / [`POOL_NEW_BOUNDED`], indexed by `usize::from(INNER)`
/// (`heap_words_pool.rs` lists the inner twins).
pub(crate) const FIND: [&str; 2] = [POOL_FIND, "__sal_ipool_find"];

pub(crate) const NEW_BOUNDED: [&str; 2] = [POOL_NEW_BOUNDED, "__sal_ipool_new_bounded"];
const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls new_body
// @sace-calls new_bounded_body
// @sace-calls drop_body
// @sace-calls alloc_body
// @sace-calls get_body
// @sace-calls set_body
// @sace-calls free_body
// @sace-calls is_live_body
// @sace-calls len_body
// @sace-calls capacity_body
// @sace-calls fresh_gen_body
// @sace-calls find_body
// @sace-calls grow_body
/// The `Pool<I64>` family: every helper is named after the `sal_rt_pool_*` symbol it implements.
pub(crate) const POOL_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: "sal_rt_pool_new", params: &[], results: &[I64], locals: &[], build: new_body::<false> },
    HeapHelperSpec { name: POOL_NEW_BOUNDED, params: &[I64], results: &[I64], locals: &[(1, I32)], build: new_bounded_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_drop", params: &[I64], results: &[I64], locals: &[(2, I32)], build: drop_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_alloc", params: &[I64, I64], results: &[I64], locals: &[(4, I32), (1, I64)], build: alloc_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_get", params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: get_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_set", params: &[I64, I64, I64], results: &[I64], locals: &[(1, I32)], build: set_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_free", params: &[I64, I64], results: &[I64], locals: &[(3, I32)], build: free_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_is_live", params: &[I64, I64], results: &[I64], locals: &[], build: is_live_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_len", params: &[I64], results: &[I64], locals: &[(2, I32)], build: len_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_capacity", params: &[I64], results: &[I64], locals: &[(2, I32)], build: capacity_body::<false> },
    HeapHelperSpec { name: POOL_FRESH_GEN, params: &[], results: &[I64], locals: &[(1, I64)], build: fresh_gen_body },
    HeapHelperSpec { name: POOL_FIND, params: &[I64, I64], results: &[I32], locals: &[(3, I32)], build: find_body::<false> },
    HeapHelperSpec { name: POOL_GROW, params: &[I32], results: &[I32], locals: &[(4, I32)], build: grow_body },
];

// @sace-calls trap_if_top
// @sace-calls exit
/// Validates pool handle `h` (trapping on a null, stale, or wrong-tag one, and on an inner pool
/// unless `INNER`, or a user pool if `INNER`) and loads its slot address into `slot_l` and its
/// block into `blk`.
fn load_pool<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv, h: u32, slot_l: u32, blk: u32) {
    c.local_get(h);
    c.i32_const(tag::POOL);
    c.call_internal(HANDLE_SLOT);
    c.local_set(slot_l);
    c.local_get(slot_l);
    c.load_val(I32, slot::AUX);
    c.i32_const(i32::from(INNER));
    c.op(0x47); // i32.ne
    trap_if_top(c, env.exit());
    c.local_get(slot_l);
    c.load_val(I32, slot::PTR);
    c.local_set(blk);
}

/// Returns `ret` (an `i32` if `NARROW`, else an `i64`) from the enclosing helper when the `i32`
/// on top of the stack is non-zero.
fn pool_ret_if<const NARROW: bool>(c: &mut CodeBuf, ret: i32) {
    c.if_void();
    if NARROW {
        c.i32_const(ret);
    } else {
        c.i64_const(i64::from(ret));
    }
    c.ret();
    c.end();
}

/// Stores the address of slot `idx` of block `blk` into local `out`.
fn slot_at(c: &mut CodeBuf, blk: u32, idx: u32, out: u32) {
    c.local_get(idx);
    c.i32_const(4);
    c.op(0x74); // i32.shl
    c.local_get(blk);
    c.op(0x6A);
    c.local_set(out);
}

/// `sal_rt_pool_new`: an empty pool of the runtime's default capacity.
pub(crate) fn new_body<const INNER: bool>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.i64_const(DEFAULT_CAPACITY);
    c.call_internal(NEW_BOUNDED[usize::from(INNER)]);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// `sal_rt_pool_new_bounded` (param 0 `capacity`; local 1 `blk`): traps on a negative capacity.
pub(crate) fn new_bounded_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i64_const(0);
    c.op(0x53); // i64.lt_s
    trap_if_top(c, env.exit());
    c.i32_const(HDR_SIZE);
    c.call_internal(HEAP_ALLOC);
    c.local_set(1);
    c.local_get(1);
    c.local_get(0);
    c.store_val(I64, CAPACITY);
    c.i32_const(tag::POOL);
    c.local_get(1);
    c.i32_const(0);
    c.i32_const(0);
    c.i32_const(i32::from(INNER));
    c.call_internal(HANDLE_NEW);
}

// @sace-calls ret_if_null
// @sace-calls load_pool
/// `sal_rt_pool_drop` (param 0 `h`; locals 1 `slot`, 2 `blk`): frees the handle and its block (`1`).
pub(crate) fn drop_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_pool::<INNER>(c, env, 0, 1, 2);
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.i64_const(1);
}

// @sace-calls pool_ret_if
/// `PoolFreshGen` (local 0 `g`).
fn fresh_gen_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(POOL_GEN);
    c.local_set(0);
    c.local_get(0);
    c.i64_const(MAX_GEN);
    c.op(0x59); // i64.ge_s
    pool_ret_if::<false>(c, -1);
    c.local_get(0);
    c.i64_const(1);
    c.op(0x7C);
    c.global_set(POOL_GEN);
    c.local_get(0);
}

// @sace-calls load_pool
// @sace-calls slot_at
// @sace-calls pool_ret_if
/// `PoolFind` (params 0 `h`, 1 `id`; locals 2 `slot`, 3 `blk`, 4 `idx` / slot address).
pub(crate) fn find_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    load_pool::<INNER>(c, env, 0, 2, 3);
    c.local_get(1);
    c.i64_const(0);
    c.op(0x53);
    pool_ret_if::<true>(c, 0);
    c.local_get(1);
    c.i64_const(i64::from(MAX_SLOTS) - 1);
    c.op(0x83); // i64.and
    c.op(0xA7); // i32.wrap_i64
    c.local_set(4);
    c.local_get(4);
    c.local_get(3);
    c.load_val(I32, USED);
    c.op(0x4F); // i32.ge_u
    pool_ret_if::<true>(c, 0);
    slot_at(c, 3, 4, 4);
    c.local_get(4);
    c.load_val(I64, GEN);
    c.local_get(1);
    c.i64_const(ID_INDEX_BITS);
    c.op(0x87); // i64.shr_s
    c.op(0x52); // i64.ne
    pool_ret_if::<true>(c, 0);
    c.local_get(4);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// `sal_rt_pool_get` (params 0 `h`, 1 `id`; local 2 `addr`): traps on a stale or foreign `Id`.
pub(crate) fn get_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(FIND[usize::from(INNER)]);
    c.local_set(2);
    c.local_get(2);
    c.op(0x45);
    trap_if_top(c, env.exit());
    c.local_get(2);
    c.load_val(I64, VAL);
}

// @sace-calls ret_if_null
// @sace-calls pool_ret_if
/// `sal_rt_pool_set` (params 0 `h`, 1 `id`, 2 `val`; local 3 `addr`): `1`, or `0` when stale.
pub(crate) fn set_body<const INNER: bool>(c: &mut CodeBuf, _env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    c.local_get(0);
    c.local_get(1);
    c.call_internal(FIND[usize::from(INNER)]);
    c.local_set(3);
    c.local_get(3);
    c.op(0x45);
    pool_ret_if::<false>(c, 0);
    c.local_get(3);
    c.local_get(2);
    c.store_val(I64, VAL);
    c.i64_const(1);
}

// @sace-calls ret_if_null
/// `sal_rt_pool_is_live` (params 0 `h`, 1 `id`).
pub(crate) fn is_live_body<const INNER: bool>(c: &mut CodeBuf, _env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    c.local_get(0);
    c.local_get(1);
    c.call_internal(FIND[usize::from(INNER)]);
    c.i32_const(0);
    c.op(0x47); // i32.ne
    c.op(0xAD); // i64.extend_i32_u
}

// @sace-calls ret_if_null
// @sace-calls pool_ret_if
// @sace-calls load_pool
// @sace-calls bump
/// `sal_rt_pool_free` (params 0 `h`, 1 `id`; locals 2 `addr`, 3 `slot`, 4 `blk`): kills the
/// slot's generation for good and pushes it on the free list (`1`, or `0` when stale).
pub(crate) fn free_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    c.local_get(0);
    c.local_get(1);
    c.call_internal(FIND[usize::from(INNER)]);
    c.local_set(2);
    c.local_get(2);
    c.op(0x45);
    pool_ret_if::<false>(c, 0);
    load_pool::<INNER>(c, env, 0, 3, 4);
    c.local_get(2);
    c.i64_const(-1);
    c.store_val(I64, GEN);
    c.local_get(2);
    c.local_get(4);
    c.load_val(I32, FREE);
    c.op(0xAD);
    c.store_val(I64, VAL);
    // free = (addr - blk) / 16 + 1
    c.local_get(4);
    c.local_get(2);
    c.local_get(4);
    c.op(0x6B);
    c.i32_const(4);
    c.op(0x76); // i32.shr_u
    c.i32_const(1);
    c.op(0x6A);
    c.store_val(I32, FREE);
    bump(c, 3, slot::LEN, -1);
    c.i64_const(1);
}

// @sace-calls ret_if_null
// @sace-calls load_pool
/// `sal_rt_pool_len` (param 0 `h`; locals 1 `slot`, 2 `blk`): live slots.
pub(crate) fn len_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_pool::<INNER>(c, env, 0, 1, 2);
    c.local_get(1);
    c.load_val(I32, slot::LEN);
    c.op(0xAD);
}

// @sace-calls ret_if_null
// @sace-calls load_pool
/// `sal_rt_pool_capacity` (param 0 `h`; locals 1 `slot`, 2 `blk`): the hard slot capacity.
pub(crate) fn capacity_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_pool::<INNER>(c, env, 0, 1, 2);
    c.local_get(2);
    c.load_val(I64, CAPACITY);
}

// @sace-calls ret_if_null
// @sace-calls load_pool
// @sace-calls pool_ret_if
// @sace-calls slot_at
// @sace-calls bump
/// `sal_rt_pool_alloc` (params 0 `h`, 1 `val`; locals 2 `slot`, 3 `blk`, 4 `idx`, 5 `addr`,
/// 6 `gen: i64`): a recycled (LIFO) or fresh slot under a fresh generation, or `-1` when full.
pub(crate) fn alloc_body<const INNER: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, -1);
    load_pool::<INNER>(c, env, 0, 2, 3);
    // live >= capacity, or no free slot and every index used.
    c.local_get(2);
    c.load_val(I32, slot::LEN);
    c.op(0xAD);
    c.local_get(3);
    c.load_val(I64, CAPACITY);
    c.op(0x59);
    c.local_get(3);
    c.load_val(I32, FREE);
    c.op(0x45);
    c.local_get(3);
    c.load_val(I32, USED);
    c.op(0xAD);
    c.local_get(3);
    c.load_val(I64, CAPACITY);
    c.op(0x59);
    c.local_get(3);
    c.load_val(I32, USED);
    c.i32_const(MAX_SLOTS);
    c.op(0x4F);
    c.op(0x72); // i32.or
    c.op(0x71); // i32.and
    c.op(0x72);
    pool_ret_if::<false>(c, -1);
    c.call_internal(POOL_FRESH_GEN);
    c.local_set(6);
    c.local_get(6);
    c.i64_const(0);
    c.op(0x53);
    pool_ret_if::<false>(c, -1);
    c.local_get(3);
    c.load_val(I32, FREE);
    c.if_void();
    c.local_get(3);
    c.load_val(I32, FREE);
    c.i32_const(1);
    c.op(0x6B);
    c.local_set(4);
    slot_at(c, 3, 4, 5);
    c.local_get(3);
    c.local_get(5);
    c.load_val(I64, VAL);
    c.op(0xA7);
    c.store_val(I32, FREE);
    c.else_();
    c.local_get(3);
    c.load_val(I32, USED);
    c.local_set(4);
    c.local_get(4);
    c.local_get(2);
    c.load_val(I32, slot::CAP);
    c.op(0x46);
    c.if_void();
    c.local_get(2);
    c.call_internal(POOL_GROW);
    c.local_set(3);
    c.end();
    bump(c, 3, USED, 1);
    slot_at(c, 3, 4, 5);
    c.end();
    c.local_get(5);
    c.local_get(6);
    c.store_val(I64, GEN);
    c.local_get(5);
    c.local_get(1);
    c.store_val(I64, VAL);
    bump(c, 2, slot::LEN, 1);
    c.local_get(6);
    c.i64_const(ID_INDEX_BITS);
    c.op(0x86); // i64.shl
    c.local_get(4);
    c.op(0xAD);
    c.op(0x84); // i64.or
}

/// `PoolGrow` (param 0 `slot`; locals 1 `blk`, 2 `cap`, 3 `lim` then `new_cap`, 4 `grown`).
fn grow_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.load_val(I32, slot::PTR);
    c.local_set(1);
    c.local_get(0);
    c.load_val(I32, slot::CAP);
    c.local_set(2);
    // lim = min(capacity, MAX_SLOTS)
    c.local_get(1);
    c.load_val(I64, CAPACITY);
    c.i64_const(i64::from(MAX_SLOTS));
    c.local_get(1);
    c.load_val(I64, CAPACITY);
    c.i64_const(i64::from(MAX_SLOTS));
    c.op(0x53);
    c.op(0x1B); // select
    c.op(0xA7);
    c.local_set(3);
    // grown = cap == 0 ? 4 : cap * 2; new_cap = min(grown, lim)
    c.i32_const(4);
    c.local_get(2);
    c.i32_const(1);
    c.op(0x74);
    c.local_get(2);
    c.op(0x45);
    c.op(0x1B);
    c.local_set(4);
    c.local_get(4);
    c.local_get(3);
    c.local_get(4);
    c.local_get(3);
    c.op(0x49); // i32.lt_u
    c.op(0x1B);
    c.local_set(3);
    c.local_get(1);
    c.local_get(3);
    c.i32_const(4);
    c.op(0x74);
    c.i32_const(HDR_SIZE);
    c.op(0x6A);
    c.call_internal(HEAP_REALLOC);
    c.local_set(1);
    c.local_get(0);
    c.local_get(1);
    c.store_val(I32, slot::PTR);
    c.local_get(0);
    c.local_get(3);
    c.store_val(I32, slot::CAP);
    c.local_get(1);
}

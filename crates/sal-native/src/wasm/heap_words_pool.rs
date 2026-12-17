//! `SAL-7` multi-word `Pool<T>` and the shared `sal_rt_words_{clone,drop,rc,len}` lifecycle of
//! every multi-word handle, matching `runtime/words_pool.rs`.
//!
//! A words pool is a `tag::WORDS_POOL` handle whose slot keeps the slot width in `aux` and, in
//! `len`, an inner `Pool` handle of `heap_pool.rs` (same generational `Id`s, capacity and LIFO
//! slot recycling; it is never counted by `liveAllocations`, so a pool counts once, as natively).
//! The inner pool is marked `aux == 1` and driven only through the `__sal_ipool_*` twins below:
//! the user-facing `sal_rt_pool_*` helpers trap on it, so a forged `Int` handle can neither read
//! nor overwrite its raw box pointers.
//! Each live inner slot's value word points to a heap box of `width` words plus their padded
//! `ChildKind` bytes. Writes retain the new children in the caller's staging buffer before a
//! displaced box releases its own (R1 / R2), `poolFree` and the final drop release them (R3 / R8),
//! reads borrow (R5). A pool is single owner: `sal_rt_words_clone` of one is `0`, its `rc` is `1`.
//!
//! These entrypoints trap in place like the single-word pool ones; the lifecycle ops record the
//! keyed engine's sticky trap and then trap on it.

use super::heap_alloc::{HEAP_ALLOC, HEAP_FREE_FN};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT, add_global};
use super::heap_map_child::{KC_CHECK_VAL, KC_RELEASE_VAL, KC_RETAIN_VAL};
use super::heap_map_core::{I32, I64, KC_LOOKUP, OVERFLOW};
use super::heap_map_life::{KC_CLONE, KC_DROP, KC_LEN, KC_RC};
use super::heap_map_rt::trap_on_sticky;
use super::heap_mem::HEAP_MEMCOPY;
use super::heap_words_common::{M_KC_WORDS, push_kinds_addr, push_slot_bytes, write_slot};
use super::heap_release::HANDLE_OF_INDEX;
use super::heap_pool::{self as pool, FIND, NEW_BOUNDED};
use super::heap_words_keyed::bad_width;
use super::{HeapEnv, HeapHelperSpec, LIVE_ALLOCS, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::CodeBuf;

/// `heap_pool.rs` block layout: `used: u32` at byte 8, then 16-byte slots
/// `[generation: i64, value: i64]` from byte 16 (a free slot's generation is `-1`).
const USED: u32 = 8;

const SLOT_GEN: u32 = 16;
const SLOT_VAL: u32 = 24;

/// `(h: i64)`: releases and frees every live box of words pool `h`.
const POOL_RELEASE_BOXES: &str = "__sal_pool_release_boxes";

/// The inner-pool twins of the `sal_rt_pool_*` helpers (`heap_pool.rs` bodies, `INNER = true`).
const NEW: &str = "__sal_ipool_new";

const ALLOC: &str = "__sal_ipool_alloc";
const GET: &str = "__sal_ipool_get";
const SET: &str = "__sal_ipool_set";
const FREE: &str = "__sal_ipool_free";
const IS_LIVE: &str = "__sal_ipool_is_live";
const IPOOL_LEN: &str = "__sal_ipool_len";
const CAPACITY: &str = "__sal_ipool_capacity";
const IPOOL_DROP: &str = "__sal_ipool_drop";

/// `sal_rt_words_*` operations, indexed by `OP` of [`life_body`].
const CLONE: usize = 0;

const DROP: usize = 1;
const RC: usize = 2;
const LEN: usize = 3;

// @sace-calls new_body
// @sace-calls alloc_body
// @sace-calls get_body
// @sace-calls set_body
// @sace-calls free_body
// @sace-calls forward_body
// @sace-calls release_boxes_body
// @sace-calls life_body
// @sace-calls drop_body
// @sace-calls is_live_body
// @sace-calls len_body
// @sace-calls capacity_body
// @sace-calls find_body
// @sace-calls new_bounded_body
/// The multi-word pool family, the shared words lifecycle, and the inner-pool twins.
pub(crate) const POOL_WORDS_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: "sal_rt_pool_new_words", params: &[I64; 2], results: &[I64], locals: &[(1, I64)], build: new_body::<false> },
    HeapHelperSpec { name: "sal_rt_pool_new_bounded_words", params: &[I64; 2], results: &[I64], locals: &[(1, I64)], build: new_body::<true> },
    HeapHelperSpec { name: "sal_rt_pool_alloc_words", params: &[I64, I32, I32], results: &[I64], locals: &[(2, I32), (2, I64)], build: alloc_body },
    HeapHelperSpec { name: "sal_rt_pool_get_words", params: &[I64, I64, I32], results: &[I64], locals: &[(1, I32), (1, I64)], build: get_body },
    HeapHelperSpec { name: "sal_rt_pool_set_words", params: &[I64, I64, I32, I32], results: &[I64], locals: &[(3, I32), (1, I64)], build: set_body },
    HeapHelperSpec { name: "sal_rt_pool_free_words", params: &[I64; 2], results: &[I64], locals: &[(2, I32), (1, I64)], build: free_body },
    HeapHelperSpec { name: "sal_rt_pool_is_live_words", params: &[I64; 2], results: &[I64], locals: &[(1, I32), (1, I64)], build: forward_body::<2> },
    HeapHelperSpec { name: "sal_rt_pool_capacity_words", params: &[I64], results: &[I64], locals: &[(1, I32), (1, I64)], build: forward_body::<1> },
    HeapHelperSpec { name: POOL_RELEASE_BOXES, params: &[I64], results: &[], locals: &[(6, I32), (1, I64)], build: release_boxes_body },
    HeapHelperSpec { name: "sal_rt_words_clone", params: &[I64], results: &[I64], locals: &[(1, I32), (1, I64), (1, I32), (1, I64)], build: life_body::<CLONE> },
    HeapHelperSpec { name: "sal_rt_words_drop", params: &[I64], results: &[I64], locals: &[(1, I32), (1, I64), (1, I32), (1, I64)], build: life_body::<DROP> },
    HeapHelperSpec { name: "sal_rt_words_rc", params: &[I64], results: &[I64], locals: &[(1, I32), (1, I64), (1, I32), (1, I64)], build: life_body::<RC> },
    HeapHelperSpec { name: "sal_rt_words_len", params: &[I64], results: &[I64], locals: &[(1, I32), (1, I64), (1, I32), (1, I64)], build: life_body::<LEN> },
    HeapHelperSpec { name: NEW, params: &[], results: &[I64], locals: &[], build: pool::new_body::<true> },
    HeapHelperSpec { name: NEW_BOUNDED[1], params: &[I64], results: &[I64], locals: &[(1, I32)], build: pool::new_bounded_body::<true> },
    HeapHelperSpec { name: IPOOL_DROP, params: &[I64], results: &[I64], locals: &[(2, I32)], build: pool::drop_body::<true> },
    HeapHelperSpec { name: ALLOC, params: &[I64, I64], results: &[I64], locals: &[(4, I32), (1, I64)], build: pool::alloc_body::<true> },
    HeapHelperSpec { name: GET, params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: pool::get_body::<true> },
    HeapHelperSpec { name: SET, params: &[I64, I64, I64], results: &[I64], locals: &[(1, I32)], build: pool::set_body::<true> },
    HeapHelperSpec { name: FREE, params: &[I64, I64], results: &[I64], locals: &[(3, I32)], build: pool::free_body::<true> },
    HeapHelperSpec { name: IS_LIVE, params: &[I64, I64], results: &[I64], locals: &[], build: pool::is_live_body::<true> },
    HeapHelperSpec { name: IPOOL_LEN, params: &[I64], results: &[I64], locals: &[(2, I32)], build: pool::len_body::<true> },
    HeapHelperSpec { name: CAPACITY, params: &[I64], results: &[I64], locals: &[(2, I32)], build: pool::capacity_body::<true> },
    HeapHelperSpec { name: FIND[1], params: &[I64, I64], results: &[I32], locals: &[(3, I32)], build: pool::find_body::<true> },
];

/// `if (top) return (i64) ret`.
fn ret_if(c: &mut CodeBuf, ret: i64) {
    c.if_void();
    c.i64_const(ret);
    c.ret();
    c.end();
}

/// Sets local `w` to the slot width and `i64` local `inner` to the inner pool of words pool `h`
/// (param 0; its `len` word holds the inner pool's slot index), trapping on a null, stale or
/// non-words-pool handle.
fn enter_pool(c: &mut CodeBuf, w: u32, inner: u32) {
    c.local_get(0);
    c.i32_const(tag::WORDS_POOL);
    c.call_internal(HANDLE_SLOT);
    c.local_set(w);
    c.local_get(w);
    c.load_val(I32, slot::LEN);
    c.call_internal(HANDLE_OF_INDEX);
    c.local_set(inner);
    c.local_get(w);
    c.load_val(I32, slot::AUX);
    c.local_set(w);
}

/// Pushes the box (`i32`) of live `Id` param 1 of inner pool `inner` (its `get` traps on a
/// stale one).
fn push_box(c: &mut CodeBuf, inner: u32) {
    c.local_get(inner);
    c.local_get(1);
    c.call_internal(GET);
    c.op(0xA7);
}

// @sace-calls push_kinds_addr
/// Releases the children of the box in local `b` (width local `w`) and frees it.
fn release_box(c: &mut CodeBuf, b: u32, w: u32) {
    c.local_get(b);
    push_kinds_addr(c, b, w);
    c.local_get(w);
    c.call_internal(KC_RELEASE_VAL);
    c.local_get(b);
    c.call_internal(HEAP_FREE_FN);
}

// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls push_slot_bytes
// @sace-calls write_slot
/// Checks and retains the staged slot (`src`, `kinds` params, width local `w`; a bad kind byte
/// or dead child traps), then boxes it into local `b`.
fn new_box(c: &mut CodeBuf, env: &HeapEnv, (src, kinds): (u32, u32), w: u32, b: u32) {
    for helper in [KC_CHECK_VAL, KC_RETAIN_VAL] {
        c.local_get(src);
        c.local_get(kinds);
        c.local_get(w);
        c.call_internal(helper);
        if helper == KC_CHECK_VAL {
            c.op(0x45);
            trap_if_top(c, env.exit());
        }
    }
    push_slot_bytes(c, w);
    c.call_internal(HEAP_ALLOC);
    c.local_set(b);
    write_slot(c, b, src, kinds, w);
}

// @sace-calls bad_width
// @sace-calls ret_if
// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls add_global
/// `sal_rt_pool_new_words` / `_new_bounded_words` (`BOUNDED`; params 0 `words`, 1 `capacity`;
/// local 2 `inner`): `capacity == -1` is the default; any other negative capacity is `0`
/// (unbounded) or a trap (bounded, checked before the width); a bad width is `0`.
fn new_body<const BOUNDED: bool>(c: &mut CodeBuf, env: &HeapEnv) {
    if BOUNDED {
        c.local_get(1);
        c.i64_const(0);
        c.op(0x53);
        trap_if_top(c, env.exit());
    }
    bad_width(c, 0);
    ret_if(c, 0);
    c.local_get(1);
    c.i64_const(-1);
    c.op(0x51);
    c.if_void();
    c.call_internal(NEW);
    c.local_set(2);
    c.else_();
    c.local_get(1);
    c.i64_const(0);
    c.op(0x53);
    ret_if(c, 0);
    c.local_get(1);
    c.call_internal(NEW_BOUNDED[1]);
    c.local_set(2);
    c.end();
    c.i32_const(tag::WORDS_POOL);
    c.i32_const(0);
    c.local_get(2);
    c.op(0xA7);
    c.i32_const(0);
    c.local_get(0);
    c.op(0xA7);
    c.call_internal(HANDLE_NEW);
    // The inner pool already counts this pool once.
    add_global(c, LIVE_ALLOCS, -1);
}

// @sace-calls ret_if
// @sace-calls enter_pool
// @sace-calls new_box
/// `sal_rt_pool_alloc_words` (params 0 `h`, 1 `src`, 2 `kinds`; locals 3 `w`, 4 `box`, 5 `id`,
/// 6 `inner`): `-1` for a null handle or a full pool.
fn alloc_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.op(0x50);
    ret_if(c, -1);
    enter_pool(c, 3, 6);
    c.local_get(6);
    c.i64_const(0);
    c.call_internal(ALLOC);
    c.local_set(5);
    c.local_get(5);
    c.i64_const(-1);
    c.op(0x51);
    ret_if(c, -1);
    new_box(c, env, (1, 2), 3, 4);
    c.local_get(6);
    c.local_get(5);
    c.local_get(4);
    c.op(0xAD);
    c.call_internal(SET);
    c.drop_();
    c.local_get(5);
}

// @sace-calls enter_pool
// @sace-calls push_box
/// `sal_rt_pool_get_words` (params 0 `h`, 1 `id`, 2 `out`; locals 3 `w`, 4 `inner`).
fn get_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter_pool(c, 3, 4);
    c.local_get(2);
    push_box(c, 4);
    c.local_get(3);
    c.i32_const(3);
    c.op(0x74);
    c.call_internal(HEAP_MEMCOPY);
    c.i64_const(1);
}

// @sace-calls ret_if
// @sace-calls enter_pool
/// Returns `0` for a null handle, loads locals `w` / `inner`, and returns `0` unless `Id`
/// param 1 is live.
fn enter_live(c: &mut CodeBuf, w: u32, inner: u32) {
    c.local_get(0);
    c.op(0x50);
    ret_if(c, 0);
    enter_pool(c, w, inner);
    c.local_get(inner);
    c.local_get(1);
    c.call_internal(IS_LIVE);
    c.op(0x50);
    ret_if(c, 0);
}

// @sace-calls enter_live
// @sace-calls new_box
// @sace-calls push_box
// @sace-calls release_box
/// `sal_rt_pool_set_words` (params 0 `h`, 1 `id`, 2 `src`, 3 `kinds`; locals 4 `w`, 5 `old`,
/// 6 `box`, 7 `inner`).
fn set_body(c: &mut CodeBuf, env: &HeapEnv) {
    enter_live(c, 4, 7);
    new_box(c, env, (2, 3), 4, 6);
    push_box(c, 7);
    c.local_set(5);
    c.local_get(7);
    c.local_get(1);
    c.local_get(6);
    c.op(0xAD);
    c.call_internal(SET);
    c.drop_();
    release_box(c, 5, 4);
    c.i64_const(1);
}

// @sace-calls enter_live
// @sace-calls push_box
// @sace-calls release_box
/// `sal_rt_pool_free_words` (params 0 `h`, 1 `id`; locals 2 `w`, 3 `old`, 4 `inner`).
fn free_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter_live(c, 2, 4);
    push_box(c, 4);
    c.local_set(3);
    c.local_get(4);
    c.local_get(1);
    c.call_internal(FREE);
    c.drop_();
    release_box(c, 3, 2);
    c.i64_const(1);
}

// @sace-calls ret_if
// @sace-calls enter_pool
/// `sal_rt_pool_is_live_words` (`N = 2`) / `_capacity_words` (`N = 1`) over the inner pool
/// (locals `N` `w`, `N + 1` `inner`); a null handle is `0`.
fn forward_body<const N: u32>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x50);
    ret_if(c, 0);
    enter_pool(c, N, N + 1);
    c.local_get(N + 1);
    if N == 2 {
        c.local_get(1);
    }
    c.call_internal(if N == 2 { IS_LIVE } else { CAPACITY });
}

// @sace-calls enter_pool
// @sace-calls release_box
/// `PoolReleaseBoxes` (param 0 `h`; locals 1 `w`, 2 `blk`, 3 `i`, 4 `used`, 5 `s`, 6 `box`,
/// 7 `inner`).
fn release_boxes_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter_pool(c, 1, 7);
    c.local_get(7);
    c.i32_const(tag::POOL);
    c.call_internal(HANDLE_SLOT);
    c.load_val(I32, slot::PTR);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, USED);
    c.local_set(4);
    c.block_void();
    c.loop_void();
    c.local_get(3);
    c.local_get(4);
    c.op(0x4F);
    c.br_if(1);
    c.local_get(3);
    c.i32_const(4);
    c.op(0x74);
    c.local_get(2);
    c.op(0x6A);
    c.local_set(5);
    c.local_get(5);
    c.load_val(I64, SLOT_GEN);
    c.i64_const(-1);
    c.op(0x52);
    c.if_void();
    c.local_get(5);
    c.load_val(I64, SLOT_VAL);
    c.op(0xA7);
    c.local_set(6);
    release_box(c, 6, 1);
    c.end();
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(3);
    c.br(0);
    c.end();
    c.end();
}

// @sace-calls trap_on_sticky
// @sace-calls enter_pool
// @sace-calls add_global
/// `sal_rt_words_{clone,drop,rc,len}` (param 0 `h`; locals 1 `slot`, 2 `r`, 3 `w`, 4 `inner`):
/// a live words pool takes the pool path (`0` / release every box, then drop the inner pool and
/// the handle / `1` / live slots), every other words handle the keyed engine (a stale non-null
/// handle records `Overflow`); then trap on a sticky error.
fn life_body<const OP: usize>(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(M_KC_WORDS | (1 << tag::WORDS_POOL));
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(1);
    c.local_get(1);
    c.if_void();
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.i32_const(tag::WORDS_POOL);
    c.op(0x46);
    c.local_set(1);
    c.end();
    c.local_get(1);
    c.if_i64();
    match OP {
        CLONE => c.i64_const(0),
        RC => c.i64_const(1),
        LEN => {
            enter_pool(c, 3, 4);
            c.local_get(4);
            c.call_internal(IPOOL_LEN);
        }
        _ => {
            c.local_get(0);
            c.call_internal(POOL_RELEASE_BOXES);
            enter_pool(c, 3, 4);
            c.local_get(4);
            c.call_internal(IPOOL_DROP);
            c.drop_();
            add_global(c, LIVE_ALLOCS, 1);
            c.local_get(0);
            c.call_internal(HANDLE_FREE_SLOT);
            c.i64_const(1);
        }
    }
    c.else_();
    c.local_get(0);
    c.i32_const(M_KC_WORDS);
    if OP == DROP {
        c.i64_const(OVERFLOW);
    }
    c.call_internal([KC_CLONE, KC_DROP, KC_RC, KC_LEN][OP]);
    c.end();
    c.local_set(2);
    trap_on_sticky(c, env);
    c.local_get(2);
}

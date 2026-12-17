//! `Queue<T>` (`tag::QUEUE`) over the linear-memory heap: a copy-on-write FIFO ring buffer of
//! `i64` words matching `runtime::ordered` (`sal_rt_queue_*`) and its direct-ownership twins
//! (`sal_rt_queue_push_unique` / `_pop_unique` / `_drop_direct`).
//!
//! A queue handle's slot keeps `ptr = 0` and its *shared* ring buffer in `aux`, so `queueClone`
//! is an O(1) alias (a fresh handle, buffer `rc += 1`, like `runtime::cow`) and every write
//! through a handle whose buffer is shared first detaches a private copy. Buffer layout:
//! `[rc, head, len, cap: u32]`, then `cap` `i64` slots; element `i` lives at ring index
//! `(head + i) % cap`. A full ring grows geometrically (`cap` 0, 4, 8, ...) and every rebuild
//! (growth or copy-on-write detach) unwraps the ring to `head = 0`. `$live_allocs` counts rings,
//! not aliases, exactly like the native `cow_live_buffers`: a clone adds no allocation, dropping
//! a shared alias frees none, and a copy-on-write detach adds one.
//!
//! Failures trap in place, where the JIT sets the sticky runtime flag and traps on return:
//! `pop` / `peek` of an empty queue (a shared buffer is never split first), a stale or wrong-tag
//! handle, and a `_unique` / `_direct` op on a shared buffer. A null handle is the runtime's
//! silent no-op `0`, except for `pop` / `peek` and the direct ops, which trap on it.

use super::heap_alloc::{HEAP_ALLOC, HEAP_FREE_FN};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT, add_global};
use super::{HeapEnv, HeapHelperSpec, LIVE_ALLOCS, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// Ring buffer header words.
const RC: u32 = 0;

const HEAD: u32 = 4;
const LEN: u32 = 8;
const CAP: u32 = 12;

/// Ring buffer header bytes (element slots start 8-aligned right after it).
const HDR: u32 = 16;

const HDR_SIZE: i32 = 16;

/// Largest ring capacity: `HDR + cap * 8` stays a positive `i32` allocation size.
const MAX_CAP: i32 = 1 << 27;

/// `(slot: i32, new_cap: i32) -> i32`: moves the queue's elements into a fresh unwrapped
/// `rc = 1` ring of `new_cap >= len` slots, releases the old ring (`rc -= 1`, freed at 0),
/// points the slot's `aux` at the new ring, and returns it.
const QUEUE_REBUILD: &str = "__sal_queue_rebuild";

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls new_body
// @sace-calls clone_body
// @sace-calls drop_body
// @sace-calls drop_direct_body
// @sace-calls rc_body
// @sace-calls len_body
// @sace-calls push_body
// @sace-calls push_unique_body
// @sace-calls pop_body
// @sace-calls pop_unique_body
// @sace-calls peek_body
// @sace-calls rebuild_body
/// The `Queue<I64>` family: every helper is named after the `sal_rt_queue_*` symbol it implements.
pub(crate) const QUEUE_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: "sal_rt_queue_new", params: &[], results: &[I64], locals: &[(1, I32)], build: new_body },
    HeapHelperSpec { name: "sal_rt_queue_clone", params: &[I64], results: &[I64], locals: &[(2, I32)], build: clone_body },
    HeapHelperSpec { name: "sal_rt_queue_drop", params: &[I64], results: &[I64], locals: &[(3, I32)], build: drop_body },
    HeapHelperSpec { name: "sal_rt_queue_drop_direct", params: &[I64], results: &[I64], locals: &[(3, I32)], build: drop_direct_body },
    HeapHelperSpec { name: "sal_rt_queue_rc", params: &[I64], results: &[I64], locals: &[(2, I32)], build: rc_body },
    HeapHelperSpec { name: "sal_rt_queue_len", params: &[I64], results: &[I64], locals: &[(2, I32)], build: len_body },
    HeapHelperSpec { name: "sal_rt_queue_push", params: &[I64, I64], results: &[I64], locals: &[(3, I32)], build: push_body },
    HeapHelperSpec { name: "sal_rt_queue_push_unique", params: &[I64, I64], results: &[I64], locals: &[(3, I32)], build: push_unique_body },
    HeapHelperSpec { name: "sal_rt_queue_pop", params: &[I64], results: &[I64], locals: &[(2, I32), (1, I64)], build: pop_body },
    HeapHelperSpec { name: "sal_rt_queue_pop_unique", params: &[I64], results: &[I64], locals: &[(2, I32), (1, I64)], build: pop_unique_body },
    HeapHelperSpec { name: "sal_rt_queue_peek", params: &[I64], results: &[I64], locals: &[(2, I32)], build: peek_body },
    HeapHelperSpec { name: QUEUE_REBUILD, params: &[I32, I32], results: &[I32], locals: &[(4, I32)], build: rebuild_body },
];

/// Returns `ret` from the enclosing helper when the `i64` handle in local `h` is null.
pub(crate) fn ret_if_null(c: &mut CodeBuf, h: u32, ret: i64) {
    c.local_get(h);
    c.op(0x50); // i64.eqz
    c.if_void();
    c.i64_const(ret);
    c.ret();
    c.end();
}

/// Validates queue handle `h` (trapping on a null, stale, or wrong-tag one) and loads its slot
/// address into `slot_l` and its ring buffer into `buf`.
fn load_buf(c: &mut CodeBuf, h: u32, slot_l: u32, buf: u32) {
    c.local_get(h);
    c.i32_const(tag::QUEUE);
    c.call_internal(HANDLE_SLOT);
    c.local_set(slot_l);
    c.local_get(slot_l);
    c.load_val(I32, slot::AUX);
    c.local_set(buf);
}

/// Pushes the address of ring index `(head + i) % cap` of ring `buf` (`i` pushed by `push_i`);
/// the element itself is at offset [`HDR`] from it.
fn ring_addr(c: &mut CodeBuf, buf: u32, push_i: impl FnOnce(&mut CodeBuf)) {
    c.local_get(buf);
    c.load_val(I32, HEAD);
    push_i(c);
    c.op(0x6A);
    c.local_get(buf);
    c.load_val(I32, CAP);
    c.op(0x70); // i32.rem_u
    c.i32_const(3);
    c.op(0x74); // i32.shl
    c.local_get(buf);
    c.op(0x6A);
}

/// Stores `field(buf) + delta` back into `field` of ring `buf`.
fn bump(c: &mut CodeBuf, buf: u32, field: u32, delta: i32) {
    c.local_get(buf);
    c.local_get(buf);
    c.load_val(I32, field);
    c.i32_const(delta);
    c.op(0x6A);
    c.store_val(I32, field);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// Traps unless ring `buf` is uniquely owned (`rc == 1`): the direct ops fail closed on aliases.
fn trap_unless_unique(c: &mut CodeBuf, buf: u32, env: &HeapEnv) {
    c.local_get(buf);
    c.load_val(I32, RC);
    c.i32_const(1);
    c.op(0x47); // i32.ne
    trap_if_top(c, env.exit());
}

// @sace-calls trap_if_top
// @sace-calls exit
/// Traps when ring `buf` holds no element.
fn trap_if_empty(c: &mut CodeBuf, buf: u32, env: &HeapEnv) {
    c.local_get(buf);
    c.load_val(I32, LEN);
    c.op(0x45); // i32.eqz
    trap_if_top(c, env.exit());
}

/// Pushes a fresh `rc = 1` queue handle whose `aux` is ring `buf`.
fn new_handle(c: &mut CodeBuf, buf: u32) {
    c.i32_const(tag::QUEUE);
    c.i32_const(0);
    c.i32_const(0);
    c.i32_const(0);
    c.local_get(buf);
    c.call_internal(HANDLE_NEW);
}

// @sace-calls new_handle
/// `sal_rt_queue_new` (local 0 `buf`): an empty `cap = 0` ring with `rc = 1`.
fn new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.i32_const(HDR_SIZE);
    c.call_internal(HEAP_ALLOC);
    c.local_set(0);
    c.local_get(0);
    c.i32_const(1);
    c.store_val(I32, RC);
    new_handle(c, 0);
}

// @sace-calls ret_if_null
// @sace-calls load_buf
// @sace-calls trap_if_top
// @sace-calls bump
// @sace-calls new_handle
// @sace-calls add_global
/// `sal_rt_queue_clone` (param 0 `h`; locals 1 `slot`, 2 `buf`): a new handle sharing the ring
/// (`HandleNew` counted the alias; the shared ring is already counted once).
fn clone_body(c: &mut CodeBuf, env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_buf(c, 0, 1, 2);
    c.local_get(2);
    c.load_val(I32, RC);
    c.i32_const(i32::MAX);
    c.op(0x46);
    trap_if_top(c, env.exit());
    bump(c, 2, RC, 1);
    new_handle(c, 2);
    add_global(c, LIVE_ALLOCS, -1);
}

// @sace-calls drop_impl
/// `sal_rt_queue_drop`: frees the handle, and the ring when its last alias goes (`1`).
fn drop_body(c: &mut CodeBuf, env: &HeapEnv) {
    drop_impl(c, env, false);
}

// @sace-calls drop_impl
/// `sal_rt_queue_drop_direct`: [`drop_body`] that traps unless the ring is unique.
fn drop_direct_body(c: &mut CodeBuf, env: &HeapEnv) {
    drop_impl(c, env, true);
}

// @sace-calls ret_if_null
// @sace-calls load_buf
// @sace-calls trap_unless_unique
// @sace-calls add_global
/// Drop (param 0 `h`; locals 1 `slot`, 2 `buf`, 3 `rc`): a still-shared ring stays counted
/// (`HandleFreeSlot` uncounts the alias, so add it back).
fn drop_impl(c: &mut CodeBuf, env: &HeapEnv, direct: bool) {
    if !direct {
        ret_if_null(c, 0, 0);
    }
    load_buf(c, 0, 1, 2);
    if direct {
        trap_unless_unique(c, 2, env);
    }
    c.local_get(2);
    c.load_val(I32, RC);
    c.i32_const(1);
    c.op(0x6B);
    c.local_set(3);
    c.local_get(2);
    c.local_get(3);
    c.store_val(I32, RC);
    c.local_get(3);
    c.op(0x45);
    c.if_void();
    c.local_get(2);
    c.call_internal(HEAP_FREE_FN);
    c.else_();
    add_global(c, LIVE_ALLOCS, 1);
    c.end();
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.i64_const(1);
}

// @sace-calls ret_if_null
// @sace-calls load_buf
/// `sal_rt_queue_rc` (param 0 `h`; locals 1 `slot`, 2 `buf`): the ring's alias count.
fn rc_body(c: &mut CodeBuf, _env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_buf(c, 0, 1, 2);
    c.local_get(2);
    c.load_val(I32, RC);
    c.op(0xAD); // i64.extend_i32_u
}

// @sace-calls ret_if_null
// @sace-calls load_buf
/// `sal_rt_queue_len` (param 0 `h`; locals 1 `slot`, 2 `buf`).
fn len_body(c: &mut CodeBuf, _env: &HeapEnv) {
    ret_if_null(c, 0, 0);
    load_buf(c, 0, 1, 2);
    c.local_get(2);
    c.load_val(I32, LEN);
    c.op(0xAD);
}

// @sace-calls push_impl
/// `sal_rt_queue_push`: enqueues at the back (copy-on-write), returning the new length.
fn push_body(c: &mut CodeBuf, env: &HeapEnv) {
    push_impl(c, env, false);
}

// @sace-calls push_impl
/// `sal_rt_queue_push_unique`: [`push_body`] that traps unless the ring is unique.
fn push_unique_body(c: &mut CodeBuf, env: &HeapEnv) {
    push_impl(c, env, true);
}

// @sace-calls ret_if_null
// @sace-calls load_buf
// @sace-calls trap_unless_unique
// @sace-calls ring_addr
// @sace-calls bump
/// Push (params 0 `h`, 1 `val`; locals 2 `slot`, 3 `buf`, 4 `cap`): a shared or full ring is
/// rebuilt first (grown when full), so the write never touches another alias's ring.
fn push_impl(c: &mut CodeBuf, env: &HeapEnv, direct: bool) {
    if !direct {
        ret_if_null(c, 0, 0);
    }
    load_buf(c, 0, 2, 3);
    if direct {
        trap_unless_unique(c, 3, env);
    }
    c.local_get(3);
    c.load_val(I32, CAP);
    c.local_set(4);
    c.local_get(3);
    c.load_val(I32, RC);
    c.i32_const(1);
    c.op(0x4B); // i32.gt_u
    c.local_get(3);
    c.load_val(I32, LEN);
    c.local_get(4);
    c.op(0x46);
    c.op(0x72); // i32.or
    c.if_void();
    c.local_get(2);
    // new cap = full ? (cap == 0 ? 4 : cap * 2) : cap
    c.i32_const(4);
    c.local_get(4);
    c.i32_const(1);
    c.op(0x74);
    c.local_get(4);
    c.op(0x45);
    c.op(0x1B); // select
    c.local_get(4);
    c.local_get(3);
    c.load_val(I32, LEN);
    c.local_get(4);
    c.op(0x46);
    c.op(0x1B);
    c.call_internal(QUEUE_REBUILD);
    c.local_set(3);
    c.end();
    ring_addr(c, 3, |c| {
        c.local_get(3);
        c.load_val(I32, LEN);
    });
    c.local_get(1);
    c.store_val(I64, HDR);
    bump(c, 3, LEN, 1);
    c.local_get(3);
    c.load_val(I32, LEN);
    c.op(0xAD);
}

// @sace-calls pop_impl
/// `sal_rt_queue_pop`: dequeues the front (copy-on-write); traps when empty.
fn pop_body(c: &mut CodeBuf, env: &HeapEnv) {
    pop_impl(c, env, false);
}

// @sace-calls pop_impl
/// `sal_rt_queue_pop_unique`: [`pop_body`] that traps unless the ring is unique.
fn pop_unique_body(c: &mut CodeBuf, env: &HeapEnv) {
    pop_impl(c, env, true);
}

// @sace-calls load_buf
// @sace-calls trap_unless_unique
// @sace-calls trap_if_empty
// @sace-calls ring_addr
// @sace-calls bump
/// Pop (param 0 `h`; locals 1 `slot`, 2 `buf`, 3 `val: i64`): the empty check runs before a
/// shared ring is detached, so a trapping pop never splits it.
fn pop_impl(c: &mut CodeBuf, env: &HeapEnv, direct: bool) {
    load_buf(c, 0, 1, 2);
    if direct {
        trap_unless_unique(c, 2, env);
    }
    trap_if_empty(c, 2, env);
    c.local_get(2);
    c.load_val(I32, RC);
    c.i32_const(1);
    c.op(0x4B);
    c.if_void();
    c.local_get(1);
    c.local_get(2);
    c.load_val(I32, CAP);
    c.call_internal(QUEUE_REBUILD);
    c.local_set(2);
    c.end();
    ring_addr(c, 2, |c| c.i32_const(0));
    c.load_val(I64, HDR);
    c.local_set(3);
    c.local_get(2);
    c.local_get(2);
    c.load_val(I32, HEAD);
    c.i32_const(1);
    c.op(0x6A);
    c.local_get(2);
    c.load_val(I32, CAP);
    c.op(0x70);
    c.store_val(I32, HEAD);
    bump(c, 2, LEN, -1);
    c.local_get(3);
}

// @sace-calls load_buf
// @sace-calls trap_if_empty
// @sace-calls ring_addr
/// `sal_rt_queue_peek` (param 0 `h`; locals 1 `slot`, 2 `buf`): the front; traps when empty.
fn peek_body(c: &mut CodeBuf, env: &HeapEnv) {
    load_buf(c, 0, 1, 2);
    trap_if_empty(c, 2, env);
    ring_addr(c, 2, |c| c.i32_const(0));
    c.load_val(I64, HDR);
}

// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls ring_addr
// @sace-calls bump
// @sace-calls add_global
/// `QueueRebuild` (params 0 `slot`, 1 `new_cap`; locals 2 `old`, 3 `new`, 4 `i`, 5 `len`):
/// detaching from a shared ring counts the new one.
fn rebuild_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(1);
    c.i32_const(MAX_CAP);
    c.op(0x4B);
    trap_if_top(c, env.exit());
    c.local_get(0);
    c.load_val(I32, slot::AUX);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, LEN);
    c.local_set(5);
    c.local_get(1);
    c.i32_const(3);
    c.op(0x74);
    c.i32_const(HDR_SIZE);
    c.op(0x6A);
    c.call_internal(HEAP_ALLOC);
    c.local_set(3);
    for (field, local) in [(RC, None), (LEN, Some(5)), (CAP, Some(1))] {
        c.local_get(3);
        match local {
            Some(l) => c.local_get(l),
            None => c.i32_const(1),
        }
        c.store_val(I32, field);
    }
    c.block_void();
    c.loop_void();
    c.local_get(4);
    c.local_get(5);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    c.local_get(4);
    c.i32_const(3);
    c.op(0x74);
    c.local_get(3);
    c.op(0x6A);
    ring_addr(c, 2, |c| c.local_get(4));
    c.load_val(I64, HDR);
    c.store_val(I64, HDR);
    c.local_get(4);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(4);
    c.br(0);
    c.end();
    c.end();
    c.local_get(2);
    c.load_val(I32, RC);
    c.i32_const(1);
    c.op(0x4B);
    c.if_void();
    bump(c, 2, RC, -1);
    add_global(c, LIVE_ALLOCS, 1);
    c.else_();
    c.local_get(2);
    c.call_internal(HEAP_FREE_FN);
    c.end();
    c.local_get(0);
    c.local_get(3);
    c.store_val(I32, slot::AUX);
    c.local_get(3);
}

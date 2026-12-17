//! COW handle table and sticky runtime-flag helpers over the linear-memory heap.
//!
//! Handles are nonzero `i64` ids `(gen << 32) | index` (`0` = null, matching `runtime::cow`):
//! handle `h` owns slot `index - 1` of the table at `$htab_ptr` (see [`super::slot`] /
//! [`super::tag`]) while the slot's `gen` equals `h >> 32`. The table starts at 16 slots and
//! doubles through `HeapRealloc`, so a slot address from `HandleSlotAddr` is only valid until the
//! next `HandleNew`. Free slots form a LIFO list (of indices) threaded through their `rc` word;
//! reusing one bumps its generation, so a stale handle traps (or releases as a no-op) instead of
//! aliasing the slot's new owner; a slot freed at generation `u32::MAX` is retired, never reused.

use super::{HTAB_CAP, HTAB_FREE, HTAB_PTR, HeapEnv, HeapHelperSpec, LIVE_ALLOCS, LIVE_STRINGS, STICKY_TRAP, slot, tag};
use super::heap_alloc::{HEAP_CHECK, HEAP_FREE_FN, HEAP_REALLOC, HEAP_ZERO_FREE};
use super::heap_bytes::SECRET_AUX;
use super::heap_release::{ANY_LIVE, HANDLE_LIVE};
use super::heap_str::IMMORTAL_RC;
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// `(tag, ptr, len, cap, aux: i32) -> i64`: a fresh handle with `rc = 1` owning block `ptr`
/// (`0` or a live block); traps on a tag outside `1..=tag::MAX`.
pub(crate) const HANDLE_NEW: &str = "__sal_handle_new";

/// `(h: i64, expected_tag: i32) -> i32`: slot address of live handle `h`; traps on a null,
/// out-of-range, freed, stale-generation, or (unless `tag::ANY`) wrong-tag handle.
pub(crate) const HANDLE_SLOT: &str = "__sal_handle_slot";

/// `(h: i64, expected_tag: i32) -> i64`: `rc += 1` (traps at `u32::MAX`), returns `h`.
pub(crate) const HANDLE_INC: &str = "__sal_handle_inc";

/// `(h: i64, expected_tag: i32) -> i64`: the handle's reference count.
pub(crate) const HANDLE_RC: &str = "__sal_handle_rc";

/// `(h: i64)`: frees the slot's block and the slot whatever its `rc` (traps on a dead handle).
pub(crate) const HANDLE_FREE_SLOT: &str = "__sal_handle_free_slot";

/// `(h: i64, keep: i64) -> i64`: `sal_rt_handle_release`: `rc -= 1`, freeing at `0`; a null, `keep`,
/// stale, out-of-range or immortal (`rc >= IMMORTAL_RC`) handle is a no-op. `1` if released.
pub(crate) const HANDLE_RELEASE: &str = "__sal_handle_release";

/// `()`: doubles the table and threads the new slots onto the (empty) free list.
const HANDLE_GROW: &str = "__sal_handle_grow";

/// Largest handle table (slots).
const MAX_SLOTS: i32 = 1 << 22;

/// `() -> i64` runtime counters / sticky flag (`sal_rt_*` signatures of `RT_MANIFEST`).
pub(crate) const RT_LIVE_ALLOCATIONS: &str = "__sal_rt_live_allocations";

pub(crate) const RT_LIVE_STRINGS: &str = "__sal_rt_live_strings";
pub(crate) const RT_HAS_ARITH_ERROR: &str = "__sal_rt_has_arith_error";
pub(crate) const RT_SET_ARITH_ERROR: &str = "__sal_rt_set_arith_error";
pub(crate) const RT_TAKE_ARITH_ERROR: &str = "__sal_rt_take_arith_error";

/// `(code: i64) -> i64`: records `code` (`1..=6`, else `Overflow` = 1) unless one is pending.
pub(crate) const RT_SET_TRAP: &str = "__sal_rt_set_trap";

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls new_body
// @sace-calls grow_body
// @sace-calls slot_body
// @sace-calls inc_body
// @sace-calls rc_body
// @sace-calls free_slot_body
// @sace-calls release_body
/// The handle-table family.
pub(crate) const HANDLE_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: HANDLE_NEW, params: &[I32; 5], results: &[I64], locals: &[(3, I32)], build: new_body },
    HeapHelperSpec { name: HANDLE_GROW, params: &[], results: &[], locals: &[(4, I32)], build: grow_body },
    HeapHelperSpec { name: HANDLE_SLOT, params: &[I64, I32], results: &[I32], locals: &[(1, I32)], build: slot_body },
    HeapHelperSpec { name: HANDLE_INC, params: &[I64, I32], results: &[I64], locals: &[(1, I32)], build: inc_body },
    HeapHelperSpec { name: HANDLE_RC, params: &[I64, I32], results: &[I64], locals: &[], build: rc_body },
    HeapHelperSpec { name: HANDLE_FREE_SLOT, params: &[I64], results: &[], locals: &[(2, I32)], build: free_slot_body },
    HeapHelperSpec { name: HANDLE_RELEASE, params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: release_body },
];

// @sace-calls live_allocs_body
// @sace-calls live_strings_body
// @sace-calls has_arith_body
// @sace-calls set_arith_body
// @sace-calls set_trap_body
// @sace-calls take_arith_body
/// The sticky-flag / counter family.
pub(crate) const RT_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: RT_LIVE_ALLOCATIONS, params: &[], results: &[I64], locals: &[], build: live_allocs_body },
    HeapHelperSpec { name: RT_LIVE_STRINGS, params: &[], results: &[I64], locals: &[], build: live_strings_body },
    HeapHelperSpec { name: RT_HAS_ARITH_ERROR, params: &[], results: &[I64], locals: &[], build: has_arith_body },
    HeapHelperSpec { name: RT_SET_ARITH_ERROR, params: &[], results: &[I64], locals: &[], build: set_arith_body },
    HeapHelperSpec { name: RT_SET_TRAP, params: &[I64], results: &[I64], locals: &[], build: set_trap_body },
    HeapHelperSpec { name: RT_TAKE_ARITH_ERROR, params: &[], results: &[I64], locals: &[], build: take_arith_body },
];

/// Pushes the slot address of the handle (`i64`) in local `h` (its low 32 bits), unchecked.
pub(crate) fn slot_addr(c: &mut CodeBuf, h: u32) {
    c.global_get(HTAB_PTR);
    c.local_get(h);
    c.op(0xA7); // i32.wrap_i64
    c.i32_const(1);
    c.op(0x6B);
    c.i32_const(slot::BYTES);
    c.op(0x6C); // i32.mul
    c.op(0x6A);
}

// @sace-calls add_global
/// Adds `delta` to `$live_strings` when the `i32` tag in local `t` is `tag::STR`, else to
/// `$live_allocs`.
fn bump_live(c: &mut CodeBuf, t: u32, delta: i64) {
    c.local_get(t);
    c.i32_const(tag::STR);
    c.op(0x46);
    c.if_void();
    add_global(c, LIVE_STRINGS, delta);
    c.else_();
    add_global(c, LIVE_ALLOCS, delta);
    c.end();
}

pub(crate) fn add_global(c: &mut CodeBuf, global: u32, delta: i64) {
    c.global_get(global);
    c.i64_const(delta);
    c.op(0x7C);
    c.global_set(global);
}

// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls bump_live
/// `HandleNew` (params 0..=4 `tag, ptr, len, cap, aux`; locals 5 `index`, 6 `slot`, 7 `gen`).
fn new_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(1);
    c.op(0x48);
    c.local_get(0);
    c.i32_const(tag::MAX);
    c.op(0x4A);
    c.op(0x72);
    trap_if_top(c, env.exit());
    c.local_get(1);
    c.if_void();
    c.local_get(1);
    c.call_internal(HEAP_CHECK);
    c.drop_();
    c.end();
    c.global_get(HTAB_FREE);
    c.op(0x45);
    c.if_void();
    c.call_internal(HANDLE_GROW);
    c.end();
    c.global_get(HTAB_FREE);
    c.local_set(5);
    c.global_get(HTAB_PTR);
    c.local_get(5);
    c.i32_const(1);
    c.op(0x6B);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.op(0x6A);
    c.local_set(6);
    c.local_get(6);
    c.load_val(I32, slot::RC);
    c.global_set(HTAB_FREE);
    // `gen + 1` (fresh slot: `1`); never wraps, as `HandleFreeSlot` retires `u32::MAX` slots.
    c.local_get(6);
    c.load_val(I32, slot::GEN);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(7);
    for (field, local) in [(slot::TAG, Some(0)), (slot::RC, None), (slot::PTR, Some(1)), (slot::LEN, Some(2)), (slot::CAP, Some(3)), (slot::AUX, Some(4)), (slot::GEN, Some(7))] {
        c.local_get(6);
        match local {
            Some(l) => c.local_get(l),
            None => c.i32_const(1),
        }
        c.store_val(I32, field);
    }
    bump_live(c, 0, 1);
    c.local_get(7);
    c.op(0xAD);
    c.i64_const(32);
    c.op(0x86); // i64.shl
    c.local_get(5);
    c.op(0xAD);
    c.op(0x84); // i64.or
}

// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls call_internal
/// `HandleGrow` (locals 0 `old`, 1 `new`, 2 `i`, 3 `slot`).
fn grow_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.global_get(HTAB_CAP);
    c.local_set(0);
    c.i32_const(16);
    c.local_get(0);
    c.i32_const(1);
    c.op(0x74); // i32.shl
    c.local_get(0);
    c.op(0x45);
    c.op(0x1B); // select
    c.local_set(1);
    c.local_get(1);
    c.i32_const(MAX_SLOTS);
    c.op(0x4B);
    trap_if_top(c, env.exit());
    c.global_get(HTAB_PTR);
    c.local_get(1);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.call_internal(HEAP_REALLOC);
    c.global_set(HTAB_PTR);
    c.local_get(0);
    c.local_set(2);
    c.block_void();
    c.loop_void();
    c.local_get(2);
    c.local_get(1);
    c.op(0x4F);
    c.br_if(1);
    // Slot `i` (handle `i + 1`) links to handle `i + 2`, the last one to `0`.
    c.global_get(HTAB_PTR);
    c.local_get(2);
    c.i32_const(slot::BYTES);
    c.op(0x6C);
    c.op(0x6A);
    c.local_set(3);
    c.local_get(3);
    c.local_get(2);
    c.i32_const(2);
    c.op(0x6A);
    c.i32_const(0);
    c.local_get(2);
    c.i32_const(1);
    c.op(0x6A);
    c.local_get(1);
    c.op(0x49);
    c.op(0x1B);
    c.store_val(I32, slot::RC);
    c.local_get(2);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(2);
    c.br(0);
    c.end();
    c.end();
    c.local_get(0);
    c.i32_const(1);
    c.op(0x6A);
    c.global_set(HTAB_FREE);
    c.local_get(1);
    c.global_set(HTAB_CAP);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// `HandleSlotAddr` (params 0 `h`, 1 `expected_tag`; local 2 `slot`): `HandleLive` with the
/// mask of `expected_tag` (every live tag for `tag::ANY`), trapping on `0`.
fn slot_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(ANY_LIVE);
    c.i32_const(1);
    c.local_get(1);
    c.op(0x74); // i32.shl
    c.local_get(1);
    c.i32_const(tag::ANY);
    c.op(0x46);
    c.op(0x1B); // select
    c.call_internal(HANDLE_LIVE);
    c.local_set(2);
    c.local_get(2);
    c.op(0x45);
    trap_if_top(c, env.exit());
    c.local_get(2);
}

// @sace-calls exit
// @sace-calls trap_if_top
/// `HandleInc` (params 0 `h`, 1 `expected_tag`; local 2 `slot`).
fn inc_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(HANDLE_SLOT);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, slot::RC);
    c.i32_const(-1);
    c.op(0x46);
    trap_if_top(c, env.exit());
    c.local_get(2);
    c.local_get(2);
    c.load_val(I32, slot::RC);
    c.i32_const(1);
    c.op(0x6A);
    c.store_val(I32, slot::RC);
    c.local_get(0);
}

/// `HandleRc` (params 0 `h`, 1 `expected_tag`).
fn rc_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(HANDLE_SLOT);
    c.load_val(I32, slot::RC);
    c.op(0xAD);
}

// @sace-calls bump_live
/// `HandleFreeSlot` (param 0 `h`; locals 1 `slot`, 2 `tag`): frees `ptr` (zero-scrubbed first for a
/// secret `String` / `Bytes`), zeroes the slot but `gen`, pushes its index unless retired at `u32::MAX`.
fn free_slot_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::ANY);
    c.call_internal(HANDLE_SLOT);
    c.local_set(1);
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.local_set(2);
    // A `Secret<String>` / `Secret<Bytes>` buffer (`aux` bit `SECRET_AUX`) is zeroed first.
    c.local_get(2);
    c.i32_const(tag::STR);
    c.op(0x6B);
    c.i32_const(1);
    c.op(0x4D); // i32.le_u: the `String` and `Bytes` tags are adjacent
    c.local_get(1);
    c.load_val(I32, slot::AUX);
    c.i32_const(SECRET_AUX);
    c.op(0x71);
    c.op(0x71);
    c.if_void();
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.call_internal(HEAP_ZERO_FREE);
    c.else_();
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.call_internal(HEAP_FREE_FN);
    c.end();
    bump_live(c, 2, -1);
    for off in [0, 8, 16] {
        c.local_get(1);
        c.i64_const(0);
        c.store_val(I64, off);
    }
    c.local_get(1);
    c.load_val(I32, slot::GEN);
    c.i32_const(-1);
    c.op(0x47); // i32.ne
    c.if_void();
    c.local_get(1);
    c.global_get(HTAB_FREE);
    c.store_val(I32, slot::RC);
    c.local_get(0);
    c.op(0xA7);
    c.global_set(HTAB_FREE);
    c.end();
}

/// `HandleRelease` (params 0 `h`, 1 `keep`; local 2 `slot`): a stale or immortal handle is a no-op.
fn release_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(ANY_LIVE);
    c.call_internal(HANDLE_LIVE);
    c.local_set(2);
    c.local_get(0);
    c.local_get(1);
    c.op(0x51); // i64.eq
    c.local_get(2);
    c.op(0x45);
    c.op(0x72);
    c.local_get(2);
    c.load_val(I32, slot::RC);
    c.i32_const(IMMORTAL_RC);
    c.op(0x4F); // i32.ge_u
    c.op(0x72);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(2);
    c.load_val(I32, slot::RC);
    c.i32_const(1);
    c.op(0x4D); // i32.le_u
    c.if_void();
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.else_();
    c.local_get(2);
    c.local_get(2);
    c.load_val(I32, slot::RC);
    c.i32_const(1);
    c.op(0x6B);
    c.store_val(I32, slot::RC);
    c.end();
    c.i64_const(1);
}

/// `sal_rt_live_allocations`: live non-`String` handles.
fn live_allocs_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(LIVE_ALLOCS);
}

/// `sal_rt_live_strings`: live `String` handles.
fn live_strings_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(LIVE_STRINGS);
}

/// `sal_rt_has_arith_error`: the pending code (`0` = none).
fn has_arith_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(STICKY_TRAP);
}

/// `sal_rt_set_arith_error`: records `Overflow` (1) unless an error is pending; returns `0`.
fn set_arith_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(STICKY_TRAP);
    c.op(0x50); // i64.eqz
    c.if_void();
    c.i64_const(1);
    c.global_set(STICKY_TRAP);
    c.end();
    c.i64_const(0);
}

/// `sal_rt_set_trap(code)` (param 0): like [`set_arith_body`] with `code` when it is `1..=6`.
fn set_trap_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(STICKY_TRAP);
    c.op(0x50);
    c.if_void();
    c.local_get(0);
    c.i64_const(1);
    c.local_get(0);
    c.i64_const(1);
    c.op(0x7D);
    c.i64_const(6);
    c.op(0x54); // i64.lt_u
    c.op(0x1B);
    c.global_set(STICKY_TRAP);
    c.end();
    c.i64_const(0);
}

/// `sal_rt_take_arith_error`: returns the pending code and clears it.
fn take_arith_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.global_get(STICKY_TRAP);
    c.i64_const(0);
    c.global_set(STICKY_TRAP);
}

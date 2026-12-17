//! Keyed-container handle lifecycle (`clone` / `drop` / `rc` / `len`) over the shared buffers of
//! `heap_map_core.rs`: a clone is a fresh alias handle on the same buffer, a drop detaches its
//! handle and frees the buffer (releasing every child, R8) only with the last alias.

use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, add_global};
use super::heap_map_child::KC_RELEASE_ALL;
use super::heap_map_core::{I32, I64, KC_LOOKUP, OVERFLOW, bump, hdr, ret0_if_zero};
use super::{HeapEnv, HeapHelperSpec, LIVE_ALLOCS, slot};
use crate::wasm::encode::CodeBuf;

/// `(h: i64, mask: i32) -> i64`: a fresh alias handle of `h` (`0` if not live).
pub(crate) const KC_CLONE: &str = "__sal_kc_clone";

/// `(h: i64, mask: i32, code: i64) -> i64`: drops one alias (the last one releases every child
/// and frees the buffer): `1`, or `0` if not live.
pub(crate) const KC_DROP: &str = "__sal_kc_drop";

/// `(h: i64, mask: i32) -> i64`: the buffer reference count (`0` if not live).
pub(crate) const KC_RC: &str = "__sal_kc_rc";

/// `(h: i64, mask: i32) -> i64`: live entries (`0` if not live).
pub(crate) const KC_LEN: &str = "__sal_kc_len";

// @sace-calls clone_body
// @sace-calls drop_body
// @sace-calls field_body
/// The keyed lifecycle family.
pub(crate) const KEYED_LIFE_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: KC_CLONE, params: &[I64, I32], results: &[I64], locals: &[(2, I32)], build: clone_body },
    HeapHelperSpec { name: KC_DROP, params: &[I64, I32, I64], results: &[I64], locals: &[(2, I32)], build: drop_body },
    HeapHelperSpec { name: KC_RC, params: &[I64, I32], results: &[I64], locals: &[(1, I32)], build: field_body::<{ hdr::RC }> },
    HeapHelperSpec { name: KC_LEN, params: &[I64, I32], results: &[I64], locals: &[(1, I32)], build: field_body::<{ hdr::LEN }> },
];

// @sace-calls bump
// @sace-calls ret0_if_zero
// @sace-calls add_global
/// `KcClone` (params 0 `h`, 1 `mask`; locals 2 `slot`, 3 `buf`).
fn clone_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(2);
    ret0_if_zero(c, 2);
    c.local_get(2);
    c.load_val(I32, slot::PTR);
    c.local_set(3);
    bump(c, 3, hdr::RC, 1);
    c.local_get(2);
    c.load_val(I32, slot::TAG);
    c.local_get(3);
    c.i32_const(0);
    c.i32_const(0);
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
    add_global(c, LIVE_ALLOCS, -1);
}

// @sace-calls bump
// @sace-calls ret0_if_zero
// @sace-calls add_global
/// `KcDrop` (params 0 `h`, 1 `mask`, 2 `code`; locals 3 `slot`, 4 `buf`).
fn drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.local_get(2);
    c.call_internal(KC_LOOKUP);
    c.local_set(3);
    ret0_if_zero(c, 3);
    c.local_get(3);
    c.load_val(I32, slot::PTR);
    c.local_set(4);
    c.local_get(4);
    c.load_val(I32, hdr::RC);
    c.i32_const(1);
    c.op(0x4B);
    c.if_void();
    // Another alias keeps the buffer: detach it so `HandleFreeSlot` only frees the slot.
    bump(c, 4, hdr::RC, -1);
    c.local_get(3);
    c.i32_const(0);
    c.store_val(I32, slot::PTR);
    add_global(c, LIVE_ALLOCS, 1);
    c.else_();
    c.local_get(4);
    c.call_internal(KC_RELEASE_ALL);
    c.end();
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.i64_const(1);
}

// @sace-calls ret0_if_zero
/// `KcRc` / `KcLen` (params 0 `h`, 1 `mask`; local 2 `slot`): header field `OFF` of live `h`
/// (`0` if not live).
fn field_body<const OFF: u32>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(2);
    ret0_if_zero(c, 2);
    c.local_get(2);
    c.load_val(I32, slot::PTR);
    c.load_val(I32, OFF);
    c.op(0xAD);
}

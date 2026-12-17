//! Keyed-container operations over pointer-passed key / value words, shared by single-word
//! `Map` / `Set` (through shadow-stack scratch) and the `SAL-7` `*_words` entrypoints. Results
//! and sticky traps follow `runtime/collections.rs`, `runtime/ordered.rs` and
//! `runtime/words_keyed.rs`: writes copy a shared buffer first, absent keys never split one.

use super::heap_map_child::{KC_CHECK_VAL, KC_RELEASE_VAL, KC_RETAIN_VAL};
use super::heap_map_core::{
    BOUNDS, I32, I64, KC_FIND, KC_ISOLATE, KC_LOOKUP, KC_RESERVE, OVERFLOW, bump, entry_addr, hdr, key_bytes, ret0_if_zero, sticky,
};
use super::heap_mem::{HEAP_MEMCOPY, HEAP_ZERO};
use super::{HeapEnv, HeapHelperSpec, slot};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, SP_GLOBAL_IDX};

/// `(h: i64, mask, key, val, kinds: i32) -> i64`: insert or overwrite `key -> val` (children
/// retained before a displaced value is released): `1`, or `0` with a sticky trap.
pub(crate) const KC_SET: &str = "__sal_kc_set";

/// `(h: i64, mask, key, out: i32) -> i64`: copies the value of `key` to `out`: `1`, or `0`
/// with the sticky `Overflow` trap (absent key or dead handle, null included).
pub(crate) const KC_GET: &str = "__sal_kc_get";

/// `(h: i64, mask, key: i32) -> i64`: `1` if `key` is present, else `0`.
pub(crate) const KC_HAS: &str = "__sal_kc_has";

/// `(h: i64, mask, key: i32) -> i64`: removes `key` keeping the order of the rest: `1` / `0`.
pub(crate) const KC_REMOVE: &str = "__sal_kc_remove";

/// `(h: i64, mask, key: i32) -> i64`: appends a new set element: `1`, or `0` if present.
pub(crate) const KC_INSERT: &str = "__sal_kc_insert";

/// `(h: i64, mask: i32, idx: i64, out, which: i32, invalid: i64) -> i64`: copies the key
/// (`which = 0`) or value (`1`) at insertion position `idx` to `out`: `1`, or `0` with sticky
/// `invalid` (dead handle) / `Bounds` (index out of range).
pub(crate) const KC_AT: &str = "__sal_kc_at";

// @sace-calls set_body
// @sace-calls get_body
// @sace-calls has_body
// @sace-calls remove_body
// @sace-calls insert_body
// @sace-calls at_body
/// The keyed-operation family.
pub(crate) const KEYED_OP_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: KC_SET, params: &[I64, I32, I32, I32, I32], results: &[I64], locals: &[(9, I32)], build: set_body },
    HeapHelperSpec { name: KC_GET, params: &[I64, I32, I32, I32], results: &[I64], locals: &[(3, I32)], build: get_body },
    HeapHelperSpec { name: KC_HAS, params: &[I64, I32, I32], results: &[I64], locals: &[(1, I32)], build: has_body },
    HeapHelperSpec { name: KC_REMOVE, params: &[I64, I32, I32], results: &[I64], locals: &[(7, I32)], build: remove_body },
    HeapHelperSpec { name: KC_INSERT, params: &[I64, I32, I32], results: &[I64], locals: &[(3, I32)], build: insert_body },
    HeapHelperSpec { name: KC_AT, params: &[I64, I32, I64, I32, I32, I64], results: &[I64], locals: &[(5, I32)], build: at_body },
];

// @sace-calls ret0_if_zero
/// `slot = KcLookup(h = param 0, mask = param 1, Overflow)` into local `slot`, returning `0`
/// when it is not live.
fn lookup_or_ret0(c: &mut CodeBuf, slot_local: u32) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(slot_local);
    ret0_if_zero(c, slot_local);
}

/// Loads the buffer of the slot in local `slot_local` into local `buf`.
fn load_buf(c: &mut CodeBuf, slot_local: u32, buf: u32) {
    c.local_get(slot_local);
    c.load_val(I32, slot::PTR);
    c.local_set(buf);
}

/// Pushes `local a + local b`.
fn add2(c: &mut CodeBuf, a: u32, b: u32) {
    c.local_get(a);
    c.local_get(b);
    c.op(0x6A);
}

// @sace-calls sticky
// @sace-calls lookup_or_ret0
// @sace-calls load_buf
// @sace-calls key_bytes
// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls add2
// @sace-calls set_store
/// `KcSet` (params 0 `h`, 1 `mask`, 2 `key`, 3 `val`, 4 `kinds`; locals 5 `slot`, 6 `buf`,
/// 7 `vw`, 8 `tmp`, 9 `tsize`, 10 `idx`, 11 `p`, 12 `kw8`, 13 `vb`).
fn set_body(c: &mut CodeBuf, env: &HeapEnv) {
    lookup_or_ret0(c, 5);
    load_buf(c, 5, 6);
    c.local_get(6);
    c.load_val(I32, hdr::VW);
    c.local_set(7);
    key_bytes(c, 6);
    c.local_set(12);
    c.local_get(3);
    c.local_get(4);
    c.local_get(7);
    c.call_internal(KC_CHECK_VAL);
    c.op(0x45);
    c.if_void();
    sticky(c, OVERFLOW);
    c.i64_const(0);
    c.ret();
    c.end();
    // vb = vw * 8 + align8(vw) (value words + kind bytes); tsize = align16(vb).
    c.local_get(7);
    c.i32_const(3);
    c.op(0x74);
    c.local_get(7);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(-8);
    c.op(0x71);
    c.op(0x6A);
    c.local_set(13);
    c.local_get(13);
    c.i32_const(15);
    c.op(0x6A);
    c.i32_const(-16);
    c.op(0x71);
    c.local_set(9);
    c.global_get(SP_GLOBAL_IDX);
    c.local_get(9);
    c.op(0x49);
    trap_if_top(c, env.exit());
    c.global_get(SP_GLOBAL_IDX);
    c.local_get(9);
    c.op(0x6B);
    c.local_set(8);
    c.local_get(8);
    c.global_set(SP_GLOBAL_IDX);
    // The new slot (words, then kind bytes) is staged and its children retained first (R2).
    c.local_get(8);
    c.local_get(3);
    c.local_get(7);
    c.i32_const(3);
    c.op(0x74);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(8);
    c.local_get(7);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_set(11);
    c.local_get(11);
    c.local_get(13);
    c.local_get(7);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6B);
    c.call_internal(HEAP_ZERO);
    c.local_get(4);
    c.if_void();
    c.local_get(11);
    c.local_get(4);
    c.local_get(7);
    c.call_internal(HEAP_MEMCOPY);
    c.end();
    c.local_get(8);
    c.local_get(11);
    c.local_get(7);
    c.call_internal(KC_RETAIN_VAL);
    set_store(c);
    c.local_get(8);
    c.local_get(9);
    c.op(0x6A);
    c.global_set(SP_GLOBAL_IDX);
    c.i64_const(1);
}

// @sace-calls entry_addr
// @sace-calls add2
// @sace-calls bump
/// Second half of [`set_body`]: isolate, then overwrite (releasing the old children) or append.
fn set_store(c: &mut CodeBuf) {
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.local_set(6);
    c.local_get(6);
    c.local_get(2);
    c.call_internal(KC_FIND);
    c.local_set(10);
    c.local_get(10);
    c.i32_const(0);
    c.op(0x4E);
    c.if_void();
    entry_addr(c, 6, 10);
    c.local_set(11);
    add2(c, 11, 12);
    add2(c, 11, 12);
    c.local_get(7);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_get(7);
    c.call_internal(KC_RELEASE_VAL);
    c.else_();
    c.local_get(0);
    c.call_internal(KC_RESERVE);
    c.local_set(6);
    c.local_get(6);
    c.load_val(I32, hdr::LEN);
    c.local_set(10);
    entry_addr(c, 6, 10);
    c.local_set(11);
    c.local_get(11);
    c.local_get(2);
    c.local_get(12);
    c.call_internal(HEAP_MEMCOPY);
    bump(c, 6, hdr::LEN, 1);
    c.end();
    add2(c, 11, 12);
    c.local_get(8);
    c.local_get(13);
    c.call_internal(HEAP_MEMCOPY);
}

// @sace-calls sticky
// @sace-calls entry_addr
// @sace-calls key_bytes
/// `KcGet` (params 0 `h`, 1 `mask`, 2 `key`, 3 `out`; locals 4 `slot`, 5 `buf`, 6 `idx`).
fn get_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(4);
    c.i32_const(-1);
    c.local_set(6);
    c.local_get(4);
    c.if_void();
    load_buf(c, 4, 5);
    c.local_get(5);
    c.local_get(2);
    c.call_internal(KC_FIND);
    c.local_set(6);
    c.end();
    c.local_get(6);
    c.i32_const(0);
    c.op(0x48);
    c.if_void();
    sticky(c, OVERFLOW);
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(3);
    entry_addr(c, 5, 6);
    key_bytes(c, 5);
    c.op(0x6A);
    c.local_get(5);
    c.load_val(I32, hdr::VW);
    c.i32_const(3);
    c.op(0x74);
    c.call_internal(HEAP_MEMCOPY);
    c.i64_const(1);
}

// @sace-calls lookup_or_ret0
/// `KcHas` (params 0 `h`, 1 `mask`, 2 `key`; local 3 `slot`).
fn has_body(c: &mut CodeBuf, _env: &HeapEnv) {
    lookup_or_ret0(c, 3);
    c.local_get(3);
    c.load_val(I32, slot::PTR);
    c.local_get(2);
    c.call_internal(KC_FIND);
    c.i32_const(0);
    c.op(0x4E);
    c.op(0xAD);
}

// @sace-calls key_bytes
// @sace-calls lookup_or_ret0
// @sace-calls entry_addr
// @sace-calls bump
/// `KcRemove` (params 0 `h`, 1 `mask`, 2 `key`; locals 3 `slot`, 4 `buf`, 5 `idx`, 6 `p`,
/// 7 `esz`, 8 `kw8`, 9 `vw`).
fn remove_body(c: &mut CodeBuf, _env: &HeapEnv) {
    lookup_or_ret0(c, 3);
    c.local_get(3);
    c.load_val(I32, slot::PTR);
    c.local_get(2);
    c.call_internal(KC_FIND);
    c.local_set(5);
    c.local_get(5);
    c.i32_const(0);
    c.op(0x48);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.local_set(4);
    c.local_get(4);
    c.load_val(I32, hdr::ESZ);
    c.local_set(7);
    key_bytes(c, 4);
    c.local_set(8);
    c.local_get(4);
    c.load_val(I32, hdr::VW);
    c.local_set(9);
    entry_addr(c, 4, 5);
    c.local_set(6);
    add2(c, 6, 8);
    add2(c, 6, 8);
    c.local_get(9);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_get(9);
    c.call_internal(KC_RELEASE_VAL);
    c.local_get(6);
    add2(c, 6, 7);
    c.local_get(4);
    c.load_val(I32, hdr::LEN);
    c.local_get(5);
    c.op(0x6B);
    c.i32_const(1);
    c.op(0x6B);
    c.local_get(7);
    c.op(0x6C);
    c.call_internal(HEAP_MEMCOPY);
    bump(c, 4, hdr::LEN, -1);
    c.i64_const(1);
}

// @sace-calls key_bytes
// @sace-calls lookup_or_ret0
// @sace-calls entry_addr
// @sace-calls bump
/// `KcInsert` (params 0 `h`, 1 `mask`, 2 `key`; locals 3 `slot`, 4 `buf`, 5 `idx`).
fn insert_body(c: &mut CodeBuf, _env: &HeapEnv) {
    lookup_or_ret0(c, 3);
    c.local_get(3);
    c.load_val(I32, slot::PTR);
    c.local_get(2);
    c.call_internal(KC_FIND);
    c.i32_const(0);
    c.op(0x4E);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.drop_();
    c.local_get(0);
    c.call_internal(KC_RESERVE);
    c.local_set(4);
    c.local_get(4);
    c.load_val(I32, hdr::LEN);
    c.local_set(5);
    entry_addr(c, 4, 5);
    c.local_get(2);
    key_bytes(c, 4);
    c.call_internal(HEAP_MEMCOPY);
    bump(c, 4, hdr::LEN, 1);
    c.i64_const(1);
}

// @sace-calls sticky
// @sace-calls entry_addr
// @sace-calls key_bytes
/// `KcAt` (params 0 `h`, 1 `mask`, 2 `idx`, 3 `out`, 4 `which`, 5 `invalid`; locals 6 `slot`,
/// 7 `buf`, 8 `i`, 9 `src`, 10 `len`).
fn at_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.local_get(5);
    c.call_internal(KC_LOOKUP);
    c.local_set(6);
    c.local_get(6);
    c.op(0x45);
    c.if_void();
    c.local_get(5);
    c.call_internal(super::heap_handles::RT_SET_TRAP);
    c.drop_();
    c.i64_const(0);
    c.ret();
    c.end();
    load_buf(c, 6, 7);
    c.local_get(2);
    c.i64_const(0);
    c.op(0x53);
    c.local_get(2);
    c.local_get(7);
    c.load_val(I32, hdr::LEN);
    c.op(0xAD);
    c.op(0x59);
    c.op(0x72);
    c.if_void();
    sticky(c, BOUNDS);
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(2);
    c.op(0xA7);
    c.local_set(8);
    entry_addr(c, 7, 8);
    c.local_set(9);
    key_bytes(c, 7);
    c.local_set(10);
    c.local_get(4);
    c.if_void();
    c.local_get(9);
    c.local_get(10);
    c.op(0x6A);
    c.local_set(9);
    c.local_get(7);
    c.load_val(I32, hdr::VW);
    c.i32_const(3);
    c.op(0x74);
    c.local_set(10);
    c.end();
    c.local_get(3);
    c.local_get(9);
    c.local_get(10);
    c.call_internal(HEAP_MEMCOPY);
    c.i64_const(1);
}

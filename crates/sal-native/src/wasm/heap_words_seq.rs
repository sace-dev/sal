//! `SAL-7` multi-word sequences on the keyed engine of `heap_map_core.rs`: `List<T>` whose
//! elements own child handles (`tag::WORDS_LIST`) and every multi-word `Queue<T>`
//! (`tag::WORDS_QUEUE`), matching `runtime/words.rs` (`seq_push`, `list_get`, `list_set`,
//! `queue_pop`, `queue_peek`) rule for rule.
//!
//! A sequence is a keyed buffer with no key words (`kw = 0`): entry `i` is element `i` in order,
//! `vw` value words followed by its `vw` `ChildKind` bytes padded to 8. Clones share the buffer
//! (`rc`), the first write through a shared handle copies it and retains every child of the copy
//! (R7, `KcIsolate`), and the last alias releases them (R8, `KcDrop`). A write retains its new
//! children in the caller's staging buffer before anything is displaced (R1 / R2), a pop moves the
//! front slot's aliases to the caller (R4), and reads borrow (R5, `KcAt`). Plain multi-word lists
//! keep the in-place layout of `heap_list.rs` (`List`-backed slices read it directly).
//!
//! Sticky ABI like `heap_map_ops.rs`: a stale non-null handle records `Overflow` and returns `0`;
//! the lowering-facing entrypoints of `heap_words_common.rs` then trap.

use super::heap_map_child::{KC_CHECK_VAL, KC_RELEASE_VAL, KC_RETAIN_VAL};
use super::heap_map_core::{I32, I64, KC_ISOLATE, KC_LOOKUP, KC_NEW, KC_RESERVE, OVERFLOW, bump, entry_addr, hdr, ret0_if_zero, sticky};
use super::heap_mem::HEAP_MEMCOPY;
use super::heap_words_common::{push_kinds_addr, write_slot};
use super::heap_words_keyed::bad_width;
use super::{HeapEnv, HeapHelperSpec, slot, tag};
use crate::wasm::encode::CodeBuf;

/// `(words: i64) -> i64`: an empty handle-owning list (`0` for a width outside
/// `1..=MAX_SLOT_WORDS`).
pub(crate) const SEQ_LIST_NEW: &str = "__sal_seq_list_new";

/// `(words: i64) -> i64`: an empty multi-word queue (`0` for a bad width).
pub(crate) const SEQ_QUEUE_NEW: &str = "__sal_seq_queue_new";

/// `(h: i64, mask, src, kinds: i32) -> i64`: appends the slot at `src` (R1): the new length.
pub(crate) const SEQ_PUSH: &str = "__sal_seq_push";

/// `(h: i64, mask: i32, idx: i64, src, kinds: i32) -> i64`: overwrites element `idx` (R2): `1`;
/// out of bounds (or a null handle) is the runtime's no-op `0`, which never splits a buffer.
pub(crate) const SEQ_SET: &str = "__sal_seq_set";

/// `(h: i64, mask, out: i32) -> i64`: moves the front slot's words to `out` (R4): `1`, or `0`
/// with the sticky `Overflow` trap when empty or dead (null included).
pub(crate) const SEQ_POP: &str = "__sal_seq_pop";

// @sace-calls new_body
// @sace-calls push_body
// @sace-calls set_body
// @sace-calls pop_body
/// The multi-word sequence family.
pub(crate) const SEQ_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: SEQ_LIST_NEW, params: &[I64], results: &[I64], locals: &[], build: new_body::<{ tag::WORDS_LIST }> },
    HeapHelperSpec { name: SEQ_QUEUE_NEW, params: &[I64], results: &[I64], locals: &[], build: new_body::<{ tag::WORDS_QUEUE }> },
    HeapHelperSpec { name: SEQ_PUSH, params: &[I64, I32, I32, I32], results: &[I64], locals: &[(4, I32)], build: push_body },
    HeapHelperSpec { name: SEQ_SET, params: &[I64, I32, I64, I32, I32], results: &[I64], locals: &[(5, I32)], build: set_body },
    HeapHelperSpec { name: SEQ_POP, params: &[I64, I32, I32], results: &[I64], locals: &[(4, I32)], build: pop_body },
];

// @sace-calls bad_width
/// `KcNew(TAG, kw = 0, vw = param 0)` after the width check.
fn new_body<const TAG: i32>(c: &mut CodeBuf, _env: &HeapEnv) {
    bad_width(c, 0);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.i32_const(TAG);
    c.i32_const(0);
    c.local_get(0);
    c.op(0xA7);
    c.call_internal(KC_NEW);
}

// @sace-calls ret0_if_zero
/// Sets local `s` to the slot of live `h` (param 0, tag in param 1's mask) and local `vw` to its
/// value words; returns `0` when dead (recording `Overflow` unless null).
fn enter(c: &mut CodeBuf, s: u32, vw: u32) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(s);
    ret0_if_zero(c, s);
    c.local_get(s);
    c.load_val(I32, slot::PTR);
    c.load_val(I32, hdr::VW);
    c.local_set(vw);
}

// @sace-calls overflow_if_top
/// Checks the staged slot (`src`, `kinds` params, `vw` local), recording `Overflow` and returning
/// `0` on a bad kind byte or dead child, then retains its children in place (R1).
fn check_and_retain(c: &mut CodeBuf, src: u32, kinds: u32, vw: u32) {
    for helper in [KC_CHECK_VAL, KC_RETAIN_VAL] {
        c.local_get(src);
        c.local_get(kinds);
        c.local_get(vw);
        c.call_internal(helper);
        if helper == KC_CHECK_VAL {
            c.op(0x45);
            overflow_if_top(c);
        }
    }
}

// @sace-calls enter
// @sace-calls check_and_retain
// @sace-calls entry_addr
// @sace-calls write_slot
// @sace-calls bump
/// `SeqPush` (params 0 `h`, 1 `mask`, 2 `src`, 3 `kinds`; locals 4 `slot`, 5 `vw`, 6 `buf`, 7 `p`).
fn push_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter(c, 4, 5);
    check_and_retain(c, 2, 3, 5);
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.drop_();
    c.local_get(0);
    c.call_internal(KC_RESERVE);
    c.local_set(6);
    c.local_get(6);
    c.load_val(I32, hdr::LEN);
    c.local_set(7);
    entry_addr(c, 6, 7);
    c.local_set(7);
    write_slot(c, 7, 2, 3, 5);
    bump(c, 6, hdr::LEN, 1);
    c.local_get(6);
    c.load_val(I32, hdr::LEN);
    c.op(0xAD);
}

// @sace-calls enter
// @sace-calls check_and_retain
// @sace-calls entry_addr
// @sace-calls push_kinds_addr
// @sace-calls write_slot
/// `SeqSet` (params 0 `h`, 1 `mask`, 2 `idx`, 3 `src`, 4 `kinds`; locals 5 `slot`, 6 `vw`,
/// 7 `buf`, 8 `i`, 9 `p`): the new children are retained before the old ones are released.
fn set_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter(c, 5, 6);
    c.local_get(2);
    c.local_get(5);
    c.load_val(I32, slot::PTR);
    c.load_val(I32, hdr::LEN);
    c.op(0xAD);
    c.op(0x5A); // i64.ge_u (a negative index is out of bounds)
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    check_and_retain(c, 3, 4, 6);
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.local_set(7);
    c.local_get(2);
    c.op(0xA7);
    c.local_set(8);
    entry_addr(c, 7, 8);
    c.local_set(9);
    c.local_get(9);
    push_kinds_addr(c, 9, 6);
    c.local_get(6);
    c.call_internal(KC_RELEASE_VAL);
    write_slot(c, 9, 3, 4, 6);
    c.i64_const(1);
}

// @sace-calls sticky
/// `if (top) { record Overflow; return 0 }`.
fn overflow_if_top(c: &mut CodeBuf) {
    c.if_void();
    sticky(c, OVERFLOW);
    c.i64_const(0);
    c.ret();
    c.end();
}

// @sace-calls overflow_if_top
// @sace-calls bump
/// `SeqPop` (params 0 `h`, 1 `mask`, 2 `out`; locals 3 `slot`, 4 `buf`, 5 `esz`, 6 `p`).
fn pop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_LOOKUP);
    c.local_set(3);
    // A dead handle (null included) and an empty queue both record `Overflow`.
    c.local_get(3);
    c.op(0x45);
    overflow_if_top(c);
    c.local_get(3);
    c.load_val(I32, slot::PTR);
    c.local_set(4);
    c.local_get(4);
    c.load_val(I32, hdr::LEN);
    c.op(0x45);
    overflow_if_top(c);
    c.local_get(0);
    c.call_internal(KC_ISOLATE);
    c.local_set(4);
    c.local_get(4);
    c.load_val(I32, hdr::ESZ);
    c.local_set(5);
    c.local_get(4);
    c.i32_const(hdr::BYTES);
    c.op(0x6A);
    c.local_set(6);
    c.local_get(2);
    c.local_get(6);
    c.local_get(4);
    c.load_val(I32, hdr::VW);
    c.i32_const(3);
    c.op(0x74);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(6);
    c.local_get(6);
    c.local_get(5);
    c.op(0x6A);
    c.local_get(4);
    c.load_val(I32, hdr::LEN);
    c.i32_const(1);
    c.op(0x6B);
    c.local_get(5);
    c.op(0x6C);
    c.call_internal(HEAP_MEMCOPY);
    bump(c, 4, hdr::LEN, -1);
    c.i64_const(1);
}

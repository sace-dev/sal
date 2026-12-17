//! Whole-tree `Own<T>` helpers: node-list collection, free, deep clone, drop and scrub, all with
//! loops over the intrusive `cap` list (no recursion, see [`super`]). List and clone links are
//! `u32` slot indices, turned back into generational handles by `HANDLE_OF_INDEX`.

use super::super::heap_release::HANDLE_OF_INDEX;
use super::{
    HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT, HEAP_ALLOC, HEAP_FREE_FN, HEAP_MEMCOPY, HEAP_ZERO_FREE, HeapEnv, I32, I64,
    OWN_COLLECT, OWN_FREE_LIST, OWN_PROBE, PENDING, SECRET, box_bytes, clear_field, field, for_words,
    if_child_link, is_child, load_box, set_aux, slot, slot_of, tag, trap_if_top, word_at,
};
use crate::wasm::encode::CodeBuf;

/// `while cur != 0 { body }` over the `i64` local `cur`; `body` must advance `cur`.
fn for_list(c: &mut CodeBuf, cur: u32, body: impl FnOnce(&mut CodeBuf)) {
    c.block_void();
    c.loop_void();
    c.local_get(cur);
    c.op(0x50);
    c.br_if(1);
    body(c);
    c.br(0);
    c.end();
    c.end();
}

/// Pushes the live handle linked by the `u32` slot-index field `at` of local `s` (`0` = none).
fn own_link_handle(c: &mut CodeBuf, s: u32, at: u32) {
    field(c, s, at);
    c.call_internal(HANDLE_OF_INDEX);
}

// @sace-calls own_link_handle
/// `cur = cap(s)` for the slot address in local `s`.
fn advance(c: &mut CodeBuf, s: u32, cur: u32) {
    own_link_handle(c, s, slot::CAP);
    c.local_set(cur);
}

// @sace-calls slot_of
// @sace-calls set_aux
// @sace-calls clear_field
// @sace-calls for_list
// @sace-calls for_words
// @sace-calls if_child_link
// @sace-calls load_box
// @sace-calls advance
// @sace-calls trap_if_top
// @sace-calls exit
/// `OwnCollect` (params 0 `root`, 1 `strict`; locals 2 `cur`, 3 `tail`, 4 `slot`, 5 `ptr`,
/// 6 `len`, 7 `i`, 8 `child`, 9 `child_slot`): a breadth-first walk that appends each live,
/// not yet pending child at the list tail.
pub(super) fn collect_body(c: &mut CodeBuf, env: &HeapEnv) {
    let exit = env.exit();
    slot_of(c, 0);
    c.local_set(4);
    set_aux(c, 4, -1, PENDING);
    clear_field(c, 4, slot::CAP);
    c.local_get(0);
    c.local_set(2);
    c.local_get(0);
    c.local_set(3);
    for_list(c, 2, |c| {
        slot_of(c, 2);
        c.local_set(4);
        load_box(c, 4, 5, 6);
        for_words(c, 6, 7, |c| {
            if_child_link(c, 5, 6, 7, 8, |c| {
                c.local_get(8);
                c.call_internal(OWN_PROBE);
                c.local_set(9);
                c.local_get(9);
                c.op(0x45);
                c.if_void();
                c.local_get(1);
                trap_if_top(c, exit);
                c.else_();
                field(c, 9, slot::AUX);
                c.i32_const(PENDING);
                c.op(0x71);
                c.if_void();
                c.local_get(1);
                trap_if_top(c, exit);
                c.else_();
                set_aux(c, 9, -1, PENDING);
                clear_field(c, 9, slot::CAP);
                slot_of(c, 3);
                c.local_get(8);
                c.op(0xA7);
                c.store_val(I32, slot::CAP);
                c.local_get(8);
                c.local_set(3);
                c.end();
                c.end();
            });
        });
        slot_of(c, 2);
        c.local_set(4);
        advance(c, 4, 2);
    });
}

// @sace-calls for_list
// @sace-calls slot_of
// @sace-calls advance
// @sace-calls field
// @sace-calls clear_field
// @sace-calls own_link_handle
/// `OwnFreeList` (param 0 `cur`; locals 1 `slot`, 2 `next`).
pub(super) fn free_list_body(c: &mut CodeBuf, _env: &HeapEnv) {
    for_list(c, 0, |c| {
        slot_of(c, 0);
        c.local_set(1);
        own_link_handle(c, 1, slot::CAP);
        c.local_set(2);
        field(c, 1, slot::AUX);
        c.i32_const(SECRET);
        c.op(0x71);
        c.if_void();
        field(c, 1, slot::PTR);
        c.call_internal(HEAP_ZERO_FREE);
        c.else_();
        field(c, 1, slot::PTR);
        c.call_internal(HEAP_FREE_FN);
        c.end();
        clear_field(c, 1, slot::PTR);
        c.local_get(0);
        c.call_internal(HANDLE_FREE_SLOT);
        c.local_get(2);
        c.local_set(0);
    });
}

/// `sal_rt_own_drop` (param 0 `h`): null is a no-op (`0`), a stale handle traps.
pub(super) fn drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x50);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(0);
    c.i32_const(tag::OWN);
    c.call_internal(HANDLE_SLOT);
    c.drop_();
    c.local_get(0);
    c.i32_const(0);
    c.call_internal(OWN_COLLECT);
    c.local_get(0);
    c.call_internal(OWN_FREE_LIST);
    c.i64_const(1);
}

// @sace-calls set_aux
// @sace-calls load_box
// @sace-calls for_words
// @sace-calls is_child
// @sace-calls word_at
/// `sal_rt_own_scrub` (param 0 `h`; locals 1 `slot`, 2 `ptr`, 3 `len`, 4 `i`): invalid handles
/// are a no-op.
pub(super) fn scrub_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(OWN_PROBE);
    c.local_set(1);
    c.local_get(1);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    set_aux(c, 1, -1, SECRET);
    load_box(c, 1, 2, 3);
    for_words(c, 3, 4, |c| {
        is_child(c, 2, 3, 4);
        c.op(0x45);
        c.if_void();
        word_at(c, 2, 4);
        c.i64_const(0);
        c.store_val(I64, 0);
        c.end();
    });
}

// @sace-calls for_list
// @sace-calls slot_of
// @sace-calls box_bytes
// @sace-calls field
// @sace-calls advance
// @sace-calls for_words
// @sace-calls if_child_link
// @sace-calls word_at
// @sace-calls load_box
// @sace-calls set_aux
// @sace-calls clear_field
// @sace-calls own_link_handle
/// `sal_rt_own_clone` (param 0 `h`; locals 1 `cur`, 2 `slot`, 3 `ptr`, 4 `len`, 5 `copy_ptr`,
/// 6 `copy`, 7 `i`, 8 `child`): a strict collection (dead, cyclic or aliased children trap),
/// one copy per listed box parked in its source's `rc` word, child links repointed at the
/// copies, then every source restored (`rc = 1`, `cap = 0`, not pending).
pub(super) fn clone_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::OWN);
    c.call_internal(HANDLE_SLOT);
    c.drop_();
    c.local_get(0);
    c.i32_const(1);
    c.call_internal(OWN_COLLECT);
    let restart = |c: &mut CodeBuf| {
        c.local_get(0);
        c.local_set(1);
    };
    restart(c);
    for_list(c, 1, |c| {
        slot_of(c, 1);
        c.local_set(2);
        field(c, 2, slot::LEN);
        c.local_set(4);
        box_bytes(c, 4);
        c.call_internal(HEAP_ALLOC);
        c.local_set(5);
        c.local_get(5);
        field(c, 2, slot::PTR);
        box_bytes(c, 4);
        c.call_internal(HEAP_MEMCOPY);
        c.i32_const(tag::OWN);
        c.local_get(5);
        c.local_get(4);
        c.i32_const(0);
        field(c, 2, slot::AUX);
        c.i32_const(SECRET);
        c.op(0x71);
        c.call_internal(HANDLE_NEW);
        c.local_set(6);
        // `HandleNew` may have moved the table.
        slot_of(c, 1);
        c.local_set(2);
        c.local_get(2);
        c.local_get(6);
        c.op(0xA7);
        c.store_val(I32, slot::RC);
        advance(c, 2, 1);
    });
    restart(c);
    for_list(c, 1, |c| {
        slot_of(c, 1);
        c.local_set(2);
        own_link_handle(c, 2, slot::RC);
        c.local_set(6);
        advance(c, 2, 1);
        slot_of(c, 6);
        c.local_set(2);
        load_box(c, 2, 3, 4);
        for_words(c, 4, 7, |c| {
            if_child_link(c, 3, 4, 7, 8, |c| {
                word_at(c, 3, 7);
                slot_of(c, 8);
                c.load_val(I32, slot::RC);
                c.call_internal(HANDLE_OF_INDEX);
                c.store_val(I64, 0);
            });
        });
    });
    slot_of(c, 0);
    c.local_set(2);
    own_link_handle(c, 2, slot::RC);
    c.local_set(6);
    restart(c);
    for_list(c, 1, |c| {
        slot_of(c, 1);
        c.local_set(2);
        advance(c, 2, 1);
        c.local_get(2);
        c.i32_const(1);
        c.store_val(I32, slot::RC);
        clear_field(c, 2, slot::CAP);
        set_aux(c, 2, !PENDING, 0);
    });
    c.local_get(6);
}

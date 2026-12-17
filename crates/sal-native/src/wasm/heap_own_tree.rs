//! Whole-tree copy-on-write `Own<T>` helpers: reference release onto a node list, free, `O(1)`
//! clone, single-node path copy (`make_unique`), drop, scrub and the child-slot writes, all with loops over the
//! intrusive `cap` list (no recursion, see [`super`]). List links are `u32` slot indices, turned
//! back into generational handles by `HANDLE_OF_INDEX`.

use super::super::heap_handles::HANDLE_INC;
use super::super::heap_release::HANDLE_OF_INDEX;
use super::{
    HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT, HEAP_ALLOC, HEAP_FREE_FN, HEAP_MEMCOPY, HEAP_ZERO_FREE, HeapEnv, I32, I64,
    OWN_COLLECT, OWN_FREE_LIST, OWN_IS_PENDING, OWN_PROBE, OWN_WORD_ADDR, PENDING, SECRET, box_bytes, clear_field, field,
    for_words, if_child_link, is_child, load_box, set_aux, slot, slot_of, tag, trap_if_top, trap_unless_unique,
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

// @sace-calls field
/// `rc(s) -= 1` for the slot address in local `s`, leaving the new count in `i32` local `rc`.
fn dec_rc(c: &mut CodeBuf, s: u32, rc: u32) {
    field(c, s, slot::RC);
    c.i32_const(1);
    c.op(0x6B); // i32.sub
    c.local_set(rc);
    c.local_get(s);
    c.local_get(rc);
    c.store_val(I32, slot::RC);
}

// @sace-calls slot_of
// @sace-calls dec_rc
// @sace-calls set_aux
// @sace-calls clear_field
// @sace-calls for_list
// @sace-calls for_words
// @sace-calls if_child_link
// @sace-calls load_box
// @sace-calls advance
/// `OwnCollect` (param 0 `root`; locals 1 `cur`, 2 `tail`, 3 `slot`, 4 `ptr`, 5 `len`, 6 `i`,
/// 7 `child`, 8 `child_slot`, 9 `rc`): a breadth-first release that appends each live, not yet
/// pending child whose `rc` reaches `0` at the list tail.
pub(super) fn collect_body(c: &mut CodeBuf, _env: &HeapEnv) {
    slot_of(c, 0);
    c.local_set(3);
    dec_rc(c, 3, 9);
    c.local_get(9);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    set_aux(c, 3, -1, PENDING);
    clear_field(c, 3, slot::CAP);
    c.local_get(0);
    c.local_set(1);
    c.local_get(0);
    c.local_set(2);
    for_list(c, 1, |c| {
        slot_of(c, 1);
        c.local_set(3);
        load_box(c, 3, 4, 5);
        for_words(c, 5, 6, |c| {
            if_child_link(c, 4, 5, 6, 7, |c| {
                c.local_get(7);
                c.call_internal(OWN_PROBE);
                c.local_set(8);
                c.local_get(8);
                c.if_void();
                field(c, 8, slot::AUX);
                c.i32_const(PENDING);
                c.op(0x71);
                c.op(0x45);
                c.if_void();
                dec_rc(c, 8, 9);
                c.local_get(9);
                c.op(0x45);
                c.if_void();
                set_aux(c, 8, -1, PENDING);
                clear_field(c, 8, slot::CAP);
                slot_of(c, 2);
                c.local_get(7);
                c.op(0xA7);
                c.store_val(I32, slot::CAP);
                c.local_get(7);
                c.local_set(2);
                c.end();
                c.end();
                c.end();
            });
        });
        slot_of(c, 1);
        c.local_set(3);
        advance(c, 3, 1);
    });
    c.local_get(0);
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
///
/// Deliberately stricter than the native `runtime::own::sal_rt_own_drop`, which returns `0` for
/// a dead non-null handle (pinned by `runtime_p112`): natively every alias is a distinct handle,
/// so a dead one names no box, while here every clone is the *same* generational handle, so a
/// drop through a dead one means a reference count went wrong and fails closed like the native
/// container drops (`cow_drop_live`). Compiled code only drops live handles.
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
    c.call_internal(OWN_COLLECT);
    c.call_internal(OWN_FREE_LIST);
    c.i64_const(1);
}

// @sace-calls set_aux
/// `sal_rt_own_scrub` (param 0 `h`; local 1 `slot`): sets the sticky `SECRET` mark on a live box
/// and nothing else (invalid handles are a no-op). Zeroing waits for the final `rc == 0` release
/// (`OwnFreeList`) or the trap-time `HeapScrubSecrets`: an `rc == 1` box may still be read
/// through a shared parent (`own(own(secret))` aliased by an `O(1)` clone of the outer box).
pub(super) fn scrub_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(OWN_PROBE);
    c.local_set(1);
    c.local_get(1);
    c.if_void();
    set_aux(c, 1, -1, SECRET);
    c.end();
}

/// `sal_rt_own_clone` (param 0 `h`): `rc += 1` on a live box (`HandleInc` traps on a null, dead
/// or saturated handle), returning `h` itself.
pub(super) fn clone_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::OWN);
    c.call_internal(HANDLE_INC);
}

// @sace-calls field
// @sace-calls load_box
// @sace-calls box_bytes
// @sace-calls for_words
// @sace-calls if_child_link
// @sace-calls slot_of
// @sace-calls dec_rc
/// `sal_rt_own_make_unique` (param 0 `h`; locals 1 `slot`, 2 `ptr`, 3 `len`, 4 `copy_ptr`, 5 `i`,
/// 6 `child`, 7 `copy`): `h` when `rc == 1`; else a fresh block registered at once as a new
/// `rc == 1` handle keeping the `SECRET` bit (while still unwritten, so `$trap_wipe`'s
/// `HeapScrubSecrets` reaches the copy if anything below traps), then the words and child mask
/// copied in, `rc += 1` on each child link (`HandleInc` traps on a dead one) and `rc -= 1` on
/// `h` (still `>= 1`, so nothing is freed).
pub(super) fn make_unique_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::OWN);
    c.call_internal(HANDLE_SLOT);
    c.local_set(1);
    field(c, 1, slot::RC);
    c.i32_const(1);
    c.op(0x46); // i32.eq
    c.if_void();
    c.local_get(0);
    c.ret();
    c.end();
    load_box(c, 1, 2, 3);
    box_bytes(c, 3);
    c.call_internal(HEAP_ALLOC);
    c.local_set(4);
    c.i32_const(tag::OWN);
    c.local_get(4);
    c.local_get(3);
    c.i32_const(0);
    field(c, 1, slot::AUX);
    c.i32_const(SECRET);
    c.op(0x71);
    c.call_internal(HANDLE_NEW);
    c.local_set(7);
    // `HandleNew` may have moved the table: reload the source slot and box.
    slot_of(c, 0);
    c.local_set(1);
    load_box(c, 1, 2, 3);
    c.local_get(4);
    c.local_get(2);
    box_bytes(c, 3);
    c.call_internal(HEAP_MEMCOPY);
    for_words(c, 3, 5, |c| {
        if_child_link(c, 4, 3, 5, 6, |c| {
            c.local_get(6);
            c.i32_const(tag::OWN);
            c.call_internal(HANDLE_INC);
            c.drop_();
        });
    });
    dec_rc(c, 1, 5);
    c.local_get(7);
}

// @sace-calls slot_of
// @sace-calls trap_unless_unique
// @sace-calls load_box
// @sace-calls is_child
/// Shared prologue of set / take: locals 2+`o` `addr`, 3+`o` `slot`, 4+`o` `ptr`, 5+`o` `len`,
/// 6+`o` `i` for params 0 `h`, 1 `word`; traps on a shared box; pushes "word is a marked child
/// slot".
fn child_prologue(c: &mut CodeBuf, o: u32, env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.call_internal(OWN_WORD_ADDR);
    c.local_set(2 + o);
    slot_of(c, 0);
    c.local_set(3 + o);
    trap_unless_unique(c, 3 + o, env);
    load_box(c, 3 + o, 4 + o, 5 + o);
    c.local_get(1);
    c.op(0xA7);
    c.local_set(6 + o);
    is_child(c, 4 + o, 5 + o, 6 + o);
}

// @sace-calls child_prologue
// @sace-calls trap_if_top
// @sace-calls exit
/// `sal_rt_own_set_word` (params 0 `h`, 1 `word`, 2 `val`; locals 3 `addr`, 4 `slot`, 5 `ptr`,
/// 6 `len`, 7 `i`, 8 `old`, then the release list). Overwriting a child slot releases the
/// displaced live child, trapping first on a self-cycle or when that release frees `h` or
/// `val`. This includes `val == old`: a clone is the same handle here, so storing `clone(c)`
/// over `c` (`rc == 2`) drops `rc` back to `1`, while an unowned duplicate (`rc == 1`) leaves
/// `val` pending and fails closed.
pub(super) fn set_body(c: &mut CodeBuf, env: &HeapEnv) {
    child_prologue(c, 1, env);
    c.if_void();
    c.local_get(2);
    c.local_get(0);
    c.op(0x51); // i64.eq
    trap_if_top(c, env.exit());
    c.local_get(3);
    c.load_val(I64, 0);
    c.local_set(8);
    c.local_get(8);
    c.call_internal(OWN_PROBE);
    c.if_void();
    c.local_get(8);
    c.call_internal(OWN_COLLECT);
    c.local_set(8);
    c.local_get(0);
    c.call_internal(OWN_IS_PENDING);
    c.local_get(2);
    c.call_internal(OWN_IS_PENDING);
    c.op(0x72);
    trap_if_top(c, env.exit());
    c.local_get(8);
    c.call_internal(OWN_FREE_LIST);
    c.end();
    c.end();
    c.local_get(3);
    c.local_get(2);
    c.store_val(I64, 0);
    c.i64_const(1);
}

// @sace-calls child_prologue
// @sace-calls trap_if_top
// @sace-calls exit
/// `sal_rt_own_take_child` (params 0 `h`, 1 `word`; locals 2 `addr`, 3 `slot`, 4 `ptr`, 5 `len`,
/// 6 `i`, 7 `child`): traps on an unmarked slot.
pub(super) fn take_body(c: &mut CodeBuf, env: &HeapEnv) {
    child_prologue(c, 0, env);
    c.op(0x45);
    trap_if_top(c, env.exit());
    c.local_get(2);
    c.load_val(I64, 0);
    c.local_set(7);
    c.local_get(2);
    c.i64_const(0);
    c.store_val(I64, 0);
    c.local_get(7);
}

//! `List<T>` handles over the WebAssembly 1.0 heap, matching `runtime::collections` /
//! `runtime::words_ffi` copy-on-write semantics.
//!
//! Every alias is its own `tag::LIST` handle slot `[tag, rc = 1, ptr, len, cap, aux]` holding
//! `aux`-word slots (`1` for `Word64` elements, more for plain `SAL-7` multi-word ones); the
//! handle-owning `tag::WORDS_LIST` lists of `heap_words_seq.rs` use the keyed layout and are
//! rejected here like any foreign handle. Aliases made by `listClone` share one buffer block: `ptr` is its payload, whose first `u32` is the
//! *buffer* reference count (`listRefCount`), followed by `cap` slots of `aux` 8-byte words each.
//! A mutation through a shared buffer first detaches a private copy (`rc > 1`), growth doubles
//! the capacity (`max(4, cap * 2)`) through `HeapRealloc`, and `$live_allocs` counts buffers,
//! not aliases, exactly like `sal_rt_live_allocations`.
//!
//! Out-of-bounds reads, stale / foreign handles and an element byte count outside
//! `0..=aux * 8` trap; an out-of-bounds `listSet` is the runtime's atomic no-op `0`. Slots above `len` are always zero (blocks are allocated zeroed and
//! lists never shrink), so a multi-word push copies only the element's natural bytes.

use super::heap_alloc::{HEAP_ALLOC, HEAP_REALLOC};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW, HANDLE_SLOT};
use super::heap_mem::{HEAP_MEMCOPY, HEAP_ZERO};
use super::{HeapEnv, HeapHelperSpec, LIVE_ALLOCS, MAX_ALLOC, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// `(tag: i32, words: i32) -> i64`: an empty list (fresh `rc = 1` buffer) of `words`-word slots.
pub(crate) const LIST_NEW: &str = "__sal_list_new";

/// `(h: i64) -> i64`: a new alias sharing `h`'s buffer (buffer `rc += 1`).
pub(crate) const LIST_CLONE: &str = "__sal_list_clone";

/// `(h: i64) -> i64`: frees the alias (and the buffer at `rc == 0`); `1`.
pub(crate) const LIST_DROP: &str = "__sal_list_drop";

/// `(h: i64) -> i64`: the buffer reference count.
pub(crate) const LIST_RC: &str = "__sal_list_rc";

/// `(h: i64) -> i64`: the element count.
pub(crate) const LIST_LEN: &str = "__sal_list_len";

/// `(h: i64, idx: i64) -> i32`: address of element `idx`; traps unless `0 <= idx < len`. Valid
/// until the next mutation of any alias.
pub(crate) const LIST_ELEM_PTR: &str = "__sal_list_elem_ptr";

/// `(h: i64, word: i64) -> i64`: appends one `Word64` element, returning the new length.
pub(crate) const LIST_PUSH: &str = "__sal_list_push";

/// `(h: i64, src: i32, bytes: i32) -> i64`: appends the `bytes`-byte element at `src`.
pub(crate) const LIST_PUSH_WORDS: &str = "__sal_list_push_words";

/// `(h: i64, idx: i64, word: i64) -> i64`: overwrites element `idx` (`1`, or `0` out of bounds).
pub(crate) const LIST_SET: &str = "__sal_list_set";

/// `(h: i64, idx: i64, src: i32, bytes: i32) -> i64`: [`LIST_SET`] of a multi-word element.
pub(crate) const LIST_SET_WORDS: &str = "__sal_list_set_words";

/// `(h: i64) -> i32`: slot address of a live `tag::LIST` handle (traps on any other handle,
/// `tag::WORDS_LIST` included: its keyed buffer has no in-place slots).
const LIST_SLOT: &str = "__sal_list_slot";

/// `(slot: i32)`: gives the alias at `slot` a private buffer when it shares one.
const LIST_DETACH: &str = "__sal_list_detach";

/// `(h: i64) -> i32`: detaches, grows when full, bumps `len`, and returns the new slot address.
const LIST_PUSH_SLOT: &str = "__sal_list_push_slot";

/// Buffer header bytes (`[rc_u32, pad_u32]`) before slot 0.
const BUF_HEADER: i32 = 8;

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls new_body
// @sace-calls slot_body
// @sace-calls clone_body
// @sace-calls drop_body
// @sace-calls rc_body
// @sace-calls len_body
// @sace-calls elem_ptr_body
// @sace-calls detach_body
// @sace-calls push_slot_body
// @sace-calls push_body
// @sace-calls push_words_body
// @sace-calls set_body
// @sace-calls set_words_body
/// The `List` family, resolved lazily by [`super::HeapRegistry`].
pub(crate) const LIST_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: LIST_NEW, params: &[I32, I32], results: &[I64], locals: &[(1, I32)], build: new_body },
    HeapHelperSpec { name: LIST_SLOT, params: &[I64], results: &[I32], locals: &[(1, I32)], build: slot_body },
    HeapHelperSpec { name: LIST_CLONE, params: &[I64], results: &[I64], locals: &[(6, I32)], build: clone_body },
    HeapHelperSpec { name: LIST_DROP, params: &[I64], results: &[I64], locals: &[(2, I32)], build: drop_body },
    HeapHelperSpec { name: LIST_RC, params: &[I64], results: &[I64], locals: &[], build: rc_body },
    HeapHelperSpec { name: LIST_LEN, params: &[I64], results: &[I64], locals: &[], build: len_body },
    HeapHelperSpec { name: LIST_ELEM_PTR, params: &[I64, I64], results: &[I32], locals: &[(1, I32)], build: elem_ptr_body },
    HeapHelperSpec { name: LIST_DETACH, params: &[I32], results: &[], locals: &[(2, I32)], build: detach_body },
    HeapHelperSpec { name: LIST_PUSH_SLOT, params: &[I64], results: &[I32], locals: &[(2, I32), (1, I64)], build: push_slot_body },
    HeapHelperSpec { name: LIST_PUSH, params: &[I64, I64], results: &[I64], locals: &[], build: push_body },
    HeapHelperSpec { name: LIST_PUSH_WORDS, params: &[I64, I32, I32], results: &[I64], locals: &[], build: push_words_body },
    HeapHelperSpec { name: LIST_SET, params: &[I64, I64, I64], results: &[I64], locals: &[(1, I32)], build: set_body },
    HeapHelperSpec { name: LIST_SET_WORDS, params: &[I64, I64, I32, I32], results: &[I64], locals: &[(2, I32)], build: set_words_body },
];

/// Adds `delta` to the buffer reference count of payload `p` (an `i32` local).
fn add_buf_rc(c: &mut CodeBuf, p: u32, delta: i32) {
    c.local_get(p);
    c.local_get(p);
    c.load_val(I32, 0);
    c.i32_const(delta);
    c.op(0x6A);
    c.store_val(I32, 0);
}

/// Adds `delta` to `$live_allocs` (aliases share one counted buffer).
fn add_live(c: &mut CodeBuf, delta: i64) {
    c.global_get(LIVE_ALLOCS);
    c.i64_const(delta);
    c.op(0x7C);
    c.global_set(LIVE_ALLOCS);
}

/// Pushes `count * aux * 8` (`count` = slot field `field` of slot local `s`) as an `i32`.
fn span_bytes(c: &mut CodeBuf, s: u32, field: u32) {
    c.local_get(s);
    c.load_val(I32, field);
    c.local_get(s);
    c.load_val(I32, slot::AUX);
    c.op(0x6C);
    c.i32_const(3);
    c.op(0x74);
}

/// Pushes the address of the slot whose `i32` index `push_idx` pushes, in the list at slot `s`.
fn elem_addr(c: &mut CodeBuf, s: u32, push_idx: impl FnOnce(&mut CodeBuf)) {
    c.local_get(s);
    c.load_val(I32, slot::PTR);
    c.i32_const(BUF_HEADER);
    c.op(0x6A);
    push_idx(c);
    c.local_get(s);
    c.load_val(I32, slot::AUX);
    c.op(0x6C);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
}

/// Pushes `1` when the `i64` index in local `idx` is not below the `len` of slot local `s`
/// (negative indices compare as huge unsigned values).
fn index_oob(c: &mut CodeBuf, idx: u32, s: u32) {
    c.local_get(idx);
    c.local_get(s);
    c.load_val(I32, slot::LEN);
    c.op(0xAD);
    c.op(0x5A); // i64.ge_u
}

/// Sets local `s` to the slot of the `List` handle in param 0.
fn enter(c: &mut CodeBuf, s: u32) {
    c.local_get(0);
    c.call_internal(LIST_SLOT);
    c.local_set(s);
}

/// `ListNew` (params 0 `tag`, 1 `words`; local 2 `p`).
fn new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.i32_const(BUF_HEADER);
    c.call_internal(HEAP_ALLOC);
    c.local_set(2);
    c.local_get(2);
    c.i32_const(1);
    c.store_val(I32, 0);
    c.local_get(0);
    c.local_get(2);
    c.i32_const(0);
    c.i32_const(0);
    c.local_get(1);
    c.call_internal(HANDLE_NEW);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// `ListSlot` (param 0 `h`; local 1 `s`).
fn slot_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::ANY);
    c.call_internal(HANDLE_SLOT);
    c.local_set(1);
    c.local_get(1);
    c.load_val(I32, slot::TAG);
    c.i32_const(tag::LIST);
    c.op(0x47);
    trap_if_top(c, env.exit());
    c.local_get(1);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// Traps unless the element byte count in param `bytes` is within `0..=aux * 8` of the list in
/// param 0 (a negative count compares as a huge unsigned one), before any copy or zeroing.
fn check_elem_bytes(c: &mut CodeBuf, env: &HeapEnv, bytes: u32) {
    c.local_get(bytes);
    c.local_get(0);
    c.call_internal(LIST_SLOT);
    c.load_val(I32, slot::AUX);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x4B); // i32.gt_u
    trap_if_top(c, env.exit());
}

// @sace-calls enter
// @sace-calls add_buf_rc
// @sace-calls add_live
/// `ListClone` (param 0 `h`; locals 1 `s`, 2 `p`, 3 `len`, 4 `cap`, 5 `aux`, 6 `tag`). The slot
/// fields are read before `HandleNew`, which may move the handle table.
fn clone_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter(c, 1);
    for (field, local) in [(slot::TAG, 6), (slot::PTR, 2), (slot::LEN, 3), (slot::CAP, 4), (slot::AUX, 5)] {
        c.local_get(1);
        c.load_val(I32, field);
        c.local_set(local);
    }
    add_buf_rc(c, 2, 1);
    for local in [6, 2, 3, 4, 5] {
        c.local_get(local);
    }
    c.call_internal(HANDLE_NEW);
    add_live(c, -1);
}

// @sace-calls enter
// @sace-calls add_buf_rc
// @sace-calls add_live
/// `ListDrop` (param 0 `h`; locals 1 `s`, 2 `p`): a shared buffer loses one reference and stays
/// (the slot forgets it before `HandleFreeSlot` frees `ptr`).
fn drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter(c, 1);
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, 0);
    c.i32_const(1);
    c.op(0x4B); // i32.gt_u
    c.if_void();
    add_buf_rc(c, 2, -1);
    c.local_get(1);
    c.i32_const(0);
    c.store_val(I32, slot::PTR);
    add_live(c, 1);
    c.end();
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.i64_const(1);
}

/// `ListRc` (param 0 `h`).
fn rc_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(LIST_SLOT);
    c.load_val(I32, slot::PTR);
    c.load_val(I32, 0);
    c.op(0xAD);
}

/// `ListLen` (param 0 `h`).
fn len_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(LIST_SLOT);
    c.load_val(I32, slot::LEN);
    c.op(0xAD);
}

// @sace-calls enter
// @sace-calls index_oob
// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls elem_addr
/// `ListElemPtr` (params 0 `h`, 1 `idx`; local 2 `s`).
fn elem_ptr_body(c: &mut CodeBuf, env: &HeapEnv) {
    enter(c, 2);
    index_oob(c, 1, 2);
    trap_if_top(c, env.exit());
    elem_addr(c, 2, |c| {
        c.local_get(1);
        c.op(0xA7);
    });
}

// @sace-calls span_bytes
// @sace-calls add_buf_rc
// @sace-calls add_live
/// `ListDetach` (param 0 `s`; locals 1 `p`, 2 `np`): copies the `len` live slots into a fresh
/// `cap`-slot buffer owned by this alias alone.
fn detach_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.load_val(I32, slot::PTR);
    c.local_set(1);
    c.local_get(1);
    c.load_val(I32, 0);
    c.i32_const(1);
    c.op(0x4B);
    c.if_void();
    span_bytes(c, 0, slot::CAP);
    c.i32_const(BUF_HEADER);
    c.op(0x6A);
    c.call_internal(HEAP_ALLOC);
    c.local_set(2);
    for local in [2, 1] {
        c.local_get(local);
        c.i32_const(BUF_HEADER);
        c.op(0x6A);
    }
    span_bytes(c, 0, slot::LEN);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(2);
    c.i32_const(1);
    c.store_val(I32, 0);
    add_buf_rc(c, 1, -1);
    c.local_get(0);
    c.local_get(2);
    c.store_val(I32, slot::PTR);
    add_live(c, 1);
    c.end();
}

// @sace-calls enter
// @sace-calls trap_if_top
// @sace-calls exit
// @sace-calls elem_addr
/// `ListPushSlot` (param 0 `h`; locals 1 `s`, 2 `new_cap`, 3 `bytes: i64`).
fn push_slot_body(c: &mut CodeBuf, env: &HeapEnv) {
    enter(c, 1);
    c.local_get(1);
    c.call_internal(LIST_DETACH);
    c.local_get(1);
    c.load_val(I32, slot::LEN);
    c.local_get(1);
    c.load_val(I32, slot::CAP);
    c.op(0x46);
    c.if_void();
    // new_cap = max(4, cap * 2); bytes = 8 + new_cap * aux * 8, checked in 64 bits.
    c.local_get(1);
    c.load_val(I32, slot::CAP);
    c.i32_const(1);
    c.op(0x74);
    c.local_set(2);
    c.local_get(2);
    c.i32_const(4);
    c.local_get(2);
    c.i32_const(4);
    c.op(0x4B);
    c.op(0x1B); // select
    c.local_set(2);
    c.local_get(2);
    c.op(0xAD);
    c.local_get(1);
    c.load_val(I32, slot::AUX);
    c.op(0xAD);
    c.op(0x7E);
    c.i64_const(8);
    c.op(0x7E);
    c.i64_const(i64::from(BUF_HEADER));
    c.op(0x7C);
    c.local_set(3);
    c.local_get(3);
    c.i64_const(i64::from(MAX_ALLOC));
    c.op(0x56); // i64.gt_u
    trap_if_top(c, env.exit());
    c.local_get(1);
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.local_get(3);
    c.op(0xA7);
    c.call_internal(HEAP_REALLOC);
    c.store_val(I32, slot::PTR);
    c.local_get(1);
    c.local_get(2);
    c.store_val(I32, slot::CAP);
    c.end();
    elem_addr(c, 1, |c| {
        c.local_get(1);
        c.load_val(I32, slot::LEN);
    });
    c.local_get(1);
    c.local_get(1);
    c.load_val(I32, slot::LEN);
    c.i32_const(1);
    c.op(0x6A);
    c.store_val(I32, slot::LEN);
}

/// `ListPush` (params 0 `h`, 1 `word`).
fn push_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(LIST_PUSH_SLOT);
    c.local_get(1);
    c.store_val(I64, 0);
    c.local_get(0);
    c.call_internal(LIST_LEN);
}

// @sace-calls check_elem_bytes
/// `ListPushWords` (params 0 `h`, 1 `src`, 2 `bytes`).
fn push_words_body(c: &mut CodeBuf, env: &HeapEnv) {
    check_elem_bytes(c, env, 2);
    c.local_get(0);
    c.call_internal(LIST_PUSH_SLOT);
    c.local_get(1);
    c.local_get(2);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(0);
    c.call_internal(LIST_LEN);
}

// @sace-calls enter
// @sace-calls index_oob
/// Sets local `s` to param 0's slot and returns `0` early when param 1 is out of bounds; then
/// detaches the alias so the write stays private.
fn enter_write(c: &mut CodeBuf, s: u32) {
    enter(c, s);
    index_oob(c, 1, s);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(s);
    c.call_internal(LIST_DETACH);
}

/// Pushes the address of element param 1 in the list at slot local `s`.
fn write_addr(c: &mut CodeBuf, s: u32) {
    elem_addr(c, s, |c| {
        c.local_get(1);
        c.op(0xA7);
    });
}

// @sace-calls enter_write
// @sace-calls write_addr
/// `ListSet` (params 0 `h`, 1 `idx`, 2 `word`; local 3 `s`).
fn set_body(c: &mut CodeBuf, _env: &HeapEnv) {
    enter_write(c, 3);
    write_addr(c, 3);
    c.local_get(2);
    c.store_val(I64, 0);
    c.i64_const(1);
}

// @sace-calls check_elem_bytes
// @sace-calls enter_write
// @sace-calls write_addr
/// `ListSetWords` (params 0 `h`, 1 `idx`, 2 `src`, 3 `bytes`; locals 4 `s`, 5 `at`): copies the
/// element, then zeroes the rest of its slot.
fn set_words_body(c: &mut CodeBuf, env: &HeapEnv) {
    check_elem_bytes(c, env, 3);
    enter_write(c, 4);
    write_addr(c, 4);
    c.local_set(5);
    c.local_get(5);
    c.local_get(2);
    c.local_get(3);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(5);
    c.local_get(3);
    c.op(0x6A);
    c.local_get(4);
    c.load_val(I32, slot::AUX);
    c.i32_const(3);
    c.op(0x74);
    c.local_get(3);
    c.op(0x6B);
    c.call_internal(HEAP_ZERO);
    c.i64_const(1);
}

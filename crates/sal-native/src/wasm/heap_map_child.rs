//! Child-handle ownership (`SAL-7` rules R1 / R2 / R3 / R7 / R8 of `runtime/words.rs`) for the
//! keyed-engine buffers (`Map` / `Set` values and the multi-word sequences of
//! `heap_words_seq.rs`) and multi-word pool boxes: a value word whose kind byte is non-zero holds
//! an owned alias of a child container of that `ChildKind` (`List` = 1, `Map` = 2, `Set` = 3,
//! `Queue` = 4, single- or multi-word) or its own `String` (`Str` = 5), retained and released
//! through the tag dispatch of
//! `heap_words_common.rs`. A child that is not live, or not of its kind, fails the whole value
//! with the sticky `Overflow` trap.

use super::heap_map_core::{I32, I64, KC_LOOKUP, hdr, key_bytes};
use super::heap_words_common::{CHILD_CLONE, CHILD_DROP, KIND_MASKS};
use super::{HeapEnv, HeapHelperSpec};
use crate::wasm::encode::CodeBuf;

/// `(words, kinds, vw: i32) -> i32`: `1` when every kind byte is a `ChildKind` and every
/// non-null child is a live keyed container of its kind (`kinds = 0`: all plain).
pub(crate) const KC_CHECK_VAL: &str = "__sal_kc_check_val";

/// `(words, kinds, vw: i32)`: replaces every child word with a fresh alias (checked first).
pub(crate) const KC_RETAIN_VAL: &str = "__sal_kc_retain_val";

/// `(words, kinds, vw: i32)`: drops every child alias (silently skipping dead ones).
pub(crate) const KC_RELEASE_VAL: &str = "__sal_kc_release_val";

/// `(buf: i32)`: [`KC_RETAIN_VAL`] over every entry value (R7 copy-on-write split).
pub(crate) const KC_RETAIN_ALL: &str = "__sal_kc_retain_all";

/// `(buf: i32)`: [`KC_RELEASE_VAL`] over every entry value (R8 last alias dropped).
pub(crate) const KC_RELEASE_ALL: &str = "__sal_kc_release_all";

/// Largest `ChildKind` byte (`Str`).
const MAX_KIND: i32 = 5;

// @sace-calls check_val_body
// @sace-calls retain_val_body
// @sace-calls release_val_body
// @sace-calls all_body
/// The child-ownership family.
pub(crate) const KEYED_CHILD_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: KC_CHECK_VAL, params: &[I32; 3], results: &[I32], locals: &[(3, I32)], build: check_val_body },
    HeapHelperSpec { name: KC_RETAIN_VAL, params: &[I32; 3], results: &[], locals: &[(3, I32)], build: retain_val_body },
    HeapHelperSpec { name: KC_RELEASE_VAL, params: &[I32; 3], results: &[], locals: &[(3, I32)], build: release_val_body },
    HeapHelperSpec { name: KC_RETAIN_ALL, params: &[I32], results: &[], locals: &[(6, I32)], build: all_body::<true> },
    HeapHelperSpec { name: KC_RELEASE_ALL, params: &[I32], results: &[], locals: &[(6, I32)], build: all_body::<false> },
];

/// Pushes the tag mask a child of the (non-plain, at most `Str`) kind in local `k` may have.
fn kind_mask(c: &mut CodeBuf, k: u32) {
    for mask in &KIND_MASKS[1..] {
        c.i32_const(*mask);
    }
    for kind in [4, 3, 2, 1] {
        c.local_get(k);
        c.i32_const(kind);
        c.op(0x46);
        c.op(0x1B);
    }
}

/// Loops over value words (params 0 `words`, 1 `kinds`, 2 `vw`; locals 3 `i`, 4 `k`, 5 `addr`)
/// running `body` for each child (non-zero kind and word). `check` returns `i32 0` on a kind
/// byte above `Str` and `i32 1` when `kinds` is null; otherwise a null `kinds` returns.
fn for_children(c: &mut CodeBuf, check: bool, body: fn(&mut CodeBuf)) {
    c.local_get(1);
    c.op(0x45);
    c.if_void();
    if check {
        c.i32_const(1);
    }
    c.ret();
    c.end();
    c.block_void();
    c.loop_void();
    c.local_get(3);
    c.local_get(2);
    c.op(0x4F);
    c.br_if(1);
    c.local_get(1);
    c.local_get(3);
    c.op(0x6A);
    c.wasm_load_mem(I32, 1, 0);
    c.local_set(4);
    if check {
        c.local_get(4);
        c.i32_const(MAX_KIND);
        c.op(0x4B);
        c.if_void();
        c.i32_const(0);
        c.ret();
        c.end();
    }
    c.local_get(0);
    c.local_get(3);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_set(5);
    c.local_get(4);
    c.i32_const(0);
    c.op(0x47);
    c.local_get(5);
    c.load_val(I64, 0);
    c.i64_const(0);
    c.op(0x52);
    c.op(0x71);
    c.if_void();
    body(c);
    c.end();
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(3);
    c.br(0);
    c.end();
    c.end();
}

// @sace-calls for_children
// @sace-calls kind_mask
/// `KcCheckVal`: a dead child, or one not of its kind, fails the whole value (nothing retained).
fn check_val_body(c: &mut CodeBuf, _env: &HeapEnv) {
    for_children(c, true, |c| {
        c.local_get(5);
        c.load_val(I64, 0);
        kind_mask(c, 4);
        c.i64_const(0);
        c.call_internal(KC_LOOKUP);
        c.op(0x45);
        c.if_void();
        c.i32_const(0);
        c.ret();
        c.end();
    });
    c.i32_const(1);
}

// @sace-calls for_children
// @sace-calls kind_mask
/// `KcRetainVal`: stores a fresh alias over each child word.
fn retain_val_body(c: &mut CodeBuf, _env: &HeapEnv) {
    for_children(c, false, |c| {
        c.local_get(5);
        c.local_get(5);
        c.load_val(I64, 0);
        kind_mask(c, 4);
        c.call_internal(CHILD_CLONE);
        c.store_val(I64, 0);
    });
}

// @sace-calls for_children
/// `KcReleaseVal`: drops each child alias without recording a trap.
fn release_val_body(c: &mut CodeBuf, _env: &HeapEnv) {
    for_children(c, false, |c| {
        c.local_get(5);
        c.load_val(I64, 0);
        c.call_internal(CHILD_DROP);
    });
}

// @sace-calls key_bytes
/// Runs `val_helper(p + kw8, p + kw8 + vw * 8, vw)` for every entry `p` of the buffer in param
/// 0 (locals 1 `i`, 2 `p`, 3 `n`, 4 `kw8`, 5 `vw`, 6 `esz`); sets (`vw = 0`) do nothing.
fn for_entries(c: &mut CodeBuf, val_helper: &'static str) {
    c.local_get(0);
    c.load_val(I32, hdr::VW);
    c.local_set(5);
    c.local_get(5);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    c.local_get(0);
    c.load_val(I32, hdr::LEN);
    c.local_set(3);
    c.local_get(0);
    c.load_val(I32, hdr::ESZ);
    c.local_set(6);
    key_bytes(c, 0);
    c.local_set(4);
    c.local_get(0);
    c.i32_const(hdr::BYTES);
    c.op(0x6A);
    c.local_set(2);
    c.block_void();
    c.loop_void();
    c.local_get(1);
    c.local_get(3);
    c.op(0x4F);
    c.br_if(1);
    c.local_get(2);
    c.local_get(4);
    c.op(0x6A);
    c.local_get(2);
    c.local_get(4);
    c.op(0x6A);
    c.local_get(5);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
    c.local_get(5);
    c.call_internal(val_helper);
    c.local_get(2);
    c.local_get(6);
    c.op(0x6A);
    c.local_set(2);
    c.local_get(1);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(1);
    c.br(0);
    c.end();
    c.end();
}

// @sace-calls for_entries
/// `KcRetainAll` (`RETAIN`) / `KcReleaseAll`.
fn all_body<const RETAIN: bool>(c: &mut CodeBuf, _env: &HeapEnv) {
    for_entries(c, if RETAIN { KC_RETAIN_VAL } else { KC_RELEASE_VAL });
}

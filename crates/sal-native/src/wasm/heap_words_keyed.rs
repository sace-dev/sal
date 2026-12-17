//! `SAL-7` multi-word keyed containers (`tag::WORDS_MAP` / `tag::WORDS_SET`): the
//! `sal_rt_map_*_words` / `sal_rt_set_*_words` entrypoints of `RT_MANIFEST`
//! (`runtime/words_ffi.rs`, `runtime/words_keyed.rs`) plus the shared `sal_rt_words_*`
//! lifecycle ops for keyed words handles. Pointer arguments are linear-memory addresses
//! (`i32`) of 8-byte words; a null (`0`) `kinds` means every value word is plain.
//!
//! Scope: these sticky-ABI `__sal_rt_*` helpers (and their `__sal_rt_words_*` lifecycle ops)
//! accept keyed words handles only; lowered code reaches every multi-word family, pools included,
//! through the trapping entrypoints of `heap_words_common.rs` / `heap_words_pool.rs`.

use super::heap_map::{CLONE, DROP, LEN, RC, life_body};
use super::heap_map_core::{BOUNDS, I32, I64, KC_NEW, M_WMAP, M_WSET};
use super::heap_map_ops::{KC_AT, KC_GET, KC_HAS, KC_INSERT, KC_REMOVE, KC_SET};
use super::{HeapEnv, HeapHelperSpec, tag};
use crate::wasm::encode::CodeBuf;
use sal_core::builtins::slot_rules::MAX_SLOT_WORDS;

pub(crate) const RT_MAP_NEW_WORDS: &str = "__sal_rt_map_new_words";
pub(crate) const RT_MAP_SET_WORDS: &str = "__sal_rt_map_set_words";
pub(crate) const RT_MAP_GET_WORDS: &str = "__sal_rt_map_get_words";
pub(crate) const RT_MAP_HAS_WORDS: &str = "__sal_rt_map_has_words";
pub(crate) const RT_MAP_REMOVE_WORDS: &str = "__sal_rt_map_remove_words";
pub(crate) const RT_MAP_KEY_AT_WORDS: &str = "__sal_rt_map_key_at_words";
pub(crate) const RT_MAP_VAL_AT_WORDS: &str = "__sal_rt_map_val_at_words";
pub(crate) const RT_SET_NEW_WORDS: &str = "__sal_rt_set_new_words";
pub(crate) const RT_SET_INSERT_WORDS: &str = "__sal_rt_set_insert_words";
pub(crate) const RT_SET_CONTAINS_WORDS: &str = "__sal_rt_set_contains_words";
pub(crate) const RT_SET_REMOVE_WORDS: &str = "__sal_rt_set_remove_words";
pub(crate) const RT_SET_GET_AT_WORDS: &str = "__sal_rt_set_get_at_words";
pub(crate) const RT_WORDS_CLONE: &str = "__sal_rt_words_clone";
pub(crate) const RT_WORDS_DROP: &str = "__sal_rt_words_drop";
pub(crate) const RT_WORDS_RC: &str = "__sal_rt_words_rc";
pub(crate) const RT_WORDS_LEN: &str = "__sal_rt_words_len";

/// Keyed words tags accepted by the shared lifecycle ops.
const M_WKEYED: i32 = M_WMAP | M_WSET;

/// Pointer-argument helpers, indexed by `OP` of [`forward_body`].
const PTR_OPS: [&str; 6] = [KC_SET, KC_GET, KC_HAS, KC_REMOVE, KC_INSERT, KC_AT];

const SET: usize = 0;
const GET: usize = 1;
const HAS: usize = 2;
const REMOVE: usize = 3;
const INSERT: usize = 4;

// @sace-calls new_words_body
// @sace-calls forward_body
// @sace-calls at_words_body
// @sace-calls life_body
/// The multi-word keyed family.
pub(crate) const WORDS_KEYED_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: RT_MAP_NEW_WORDS, params: &[I64; 2], results: &[I64], locals: &[], build: new_words_body::<{ tag::WORDS_MAP }, true> },
    HeapHelperSpec { name: RT_MAP_SET_WORDS, params: &[I64, I32, I32, I32], results: &[I64], locals: &[], build: forward_body::<M_WMAP, SET, 4> },
    HeapHelperSpec { name: RT_MAP_GET_WORDS, params: &[I64, I32, I32], results: &[I64], locals: &[], build: forward_body::<M_WMAP, GET, 3> },
    HeapHelperSpec { name: RT_MAP_HAS_WORDS, params: &[I64, I32], results: &[I64], locals: &[], build: forward_body::<M_WMAP, HAS, 2> },
    HeapHelperSpec { name: RT_MAP_REMOVE_WORDS, params: &[I64, I32], results: &[I64], locals: &[], build: forward_body::<M_WMAP, REMOVE, 2> },
    HeapHelperSpec { name: RT_MAP_KEY_AT_WORDS, params: &[I64, I64, I32], results: &[I64], locals: &[], build: at_words_body::<M_WMAP, 0> },
    HeapHelperSpec { name: RT_MAP_VAL_AT_WORDS, params: &[I64, I64, I32], results: &[I64], locals: &[], build: at_words_body::<M_WMAP, 1> },
    HeapHelperSpec { name: RT_SET_NEW_WORDS, params: &[I64], results: &[I64], locals: &[], build: new_words_body::<{ tag::WORDS_SET }, false> },
    HeapHelperSpec { name: RT_SET_INSERT_WORDS, params: &[I64, I32], results: &[I64], locals: &[], build: forward_body::<M_WSET, INSERT, 2> },
    HeapHelperSpec { name: RT_SET_CONTAINS_WORDS, params: &[I64, I32], results: &[I64], locals: &[], build: forward_body::<M_WSET, HAS, 2> },
    HeapHelperSpec { name: RT_SET_REMOVE_WORDS, params: &[I64, I32], results: &[I64], locals: &[], build: forward_body::<M_WSET, REMOVE, 2> },
    HeapHelperSpec { name: RT_SET_GET_AT_WORDS, params: &[I64, I64, I32], results: &[I64], locals: &[], build: at_words_body::<M_WSET, 0> },
    HeapHelperSpec { name: RT_WORDS_CLONE, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_WKEYED, CLONE> },
    HeapHelperSpec { name: RT_WORDS_DROP, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_WKEYED, DROP> },
    HeapHelperSpec { name: RT_WORDS_RC, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_WKEYED, RC> },
    HeapHelperSpec { name: RT_WORDS_LEN, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_WKEYED, LEN> },
];

/// Pushes `1` when the `i64` width in local `l` is outside `1..=MAX_SLOT_WORDS`.
pub(crate) fn bad_width(c: &mut CodeBuf, l: u32) {
    c.local_get(l);
    c.i64_const(1);
    c.op(0x7D);
    c.i64_const(i64::from(MAX_SLOT_WORDS));
    c.op(0x5A); // i64.ge_u
}

// @sace-calls bad_width
/// `KcNew(TAG, kw = param 0, vw = param 1 if TWO else 0)` after the width checks (`0` for a
/// bad width, no trap).
fn new_words_body<const TAG: i32, const TWO: bool>(c: &mut CodeBuf, _env: &HeapEnv) {
    bad_width(c, 0);
    if TWO {
        bad_width(c, 1);
        c.op(0x72);
    }
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.i32_const(TAG);
    c.local_get(0);
    c.op(0xA7);
    if TWO {
        c.local_get(1);
        c.op(0xA7);
    } else {
        c.i32_const(0);
    }
    c.call_internal(KC_NEW);
}

/// `PTR_OPS[OP](h = param 0, MASK, params 1..N)`.
fn forward_body<const MASK: i32, const OP: usize, const N: u32>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(MASK);
    for p in 1..N {
        c.local_get(p);
    }
    c.call_internal(PTR_OPS[OP]);
}

/// `KcAt(h = param 0, MASK, idx = param 1, out = param 2, WHICH, Bounds)` (a dead handle and an
/// out-of-range position both record `Bounds`, as `words_out` does).
fn at_words_body<const MASK: i32, const WHICH: i32>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(MASK);
    c.local_get(1);
    c.local_get(2);
    c.i32_const(WHICH);
    c.i64_const(BOUNDS);
    c.call_internal(PTR_OPS[5]);
}

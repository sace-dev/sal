//! Single-word `Map<Int, Int>` (`tag::MAP`) and `Set<Int>` (`tag::SET`): the `sal_rt_map_*` /
//! `sal_rt_set_*` entrypoints of `RT_MANIFEST` (`runtime/collections.rs`, `runtime/ordered.rs`) over the keyed engine (`heap_map_core.rs` / `heap_map_ops.rs`).
//! Keys and values travel through 16 bytes of shadow-stack scratch; iteration (`mapKeyAt` /
//! `mapValAt`) is insertion-ordered, an overwrite keeps its position, `mapGet` of an absent
//! key records the sticky `Overflow` trap, and out-of-range positions record `Bounds`. Set elements
//! keep insertion order (`setGetAt`); inserting a present element or removing an absent one never
//! splits a shared buffer.
//!
//! The entrypoint bodies are const-generic builders shared by both families and `heap_words_keyed.rs`: `MASK` is the
//! accepted tag mask and `OP` indexes the engine helper ([`LIFE_OPS`] / [`KEY_OPS`]).

use super::heap_map_core::{I32, I64, KC_NEW, M_MAP, M_SET, OVERFLOW, scratch_pop, scratch_push};
use super::heap_map_life::{KC_CLONE, KC_DROP, KC_LEN, KC_RC};
use super::heap_map_ops::{KC_AT, KC_GET, KC_HAS, KC_INSERT, KC_REMOVE, KC_SET};
use super::{HeapEnv, HeapHelperSpec, tag};
use crate::wasm::encode::CodeBuf;

pub(crate) const RT_MAP_NEW: &str = "__sal_rt_map_new";
pub(crate) const RT_MAP_CLONE: &str = "__sal_rt_map_clone";
pub(crate) const RT_MAP_DROP: &str = "__sal_rt_map_drop";
pub(crate) const RT_MAP_RC: &str = "__sal_rt_map_rc";
pub(crate) const RT_MAP_SET: &str = "__sal_rt_map_set";
pub(crate) const RT_MAP_GET: &str = "__sal_rt_map_get";
pub(crate) const RT_MAP_HAS: &str = "__sal_rt_map_has";
pub(crate) const RT_MAP_LEN: &str = "__sal_rt_map_len";
pub(crate) const RT_MAP_REMOVE: &str = "__sal_rt_map_remove";
pub(crate) const RT_MAP_KEY_AT: &str = "__sal_rt_map_key_at";
pub(crate) const RT_MAP_VAL_AT: &str = "__sal_rt_map_val_at";

/// One-handle lifecycle helpers, indexed by `OP` of [`life_body`].
pub(crate) const LIFE_OPS: [&str; 4] = [KC_CLONE, KC_DROP, KC_RC, KC_LEN];

pub(crate) const CLONE: usize = 0;
pub(crate) const DROP: usize = 1;
pub(crate) const RC: usize = 2;
pub(crate) const LEN: usize = 3;

/// One-key helpers, indexed by `OP` of [`key_body`].
pub(crate) const KEY_OPS: [&str; 3] = [KC_HAS, KC_REMOVE, KC_INSERT];

pub(crate) const HAS: usize = 0;
pub(crate) const REMOVE: usize = 1;
pub(crate) const INSERT: usize = 2;

/// Scratch bytes of one word-op (two words, 16-aligned).
const SCRATCH: i32 = 16;

// @sace-calls new_body
// @sace-calls life_body
// @sace-calls set_body
// @sace-calls get_body
// @sace-calls key_body
// @sace-calls at_body
/// The single-word `Map` family.
pub(crate) const MAP_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: RT_MAP_NEW, params: &[], results: &[I64], locals: &[], build: new_body::<{ tag::MAP }, 1> },
    HeapHelperSpec { name: RT_MAP_CLONE, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_MAP, CLONE> },
    HeapHelperSpec { name: RT_MAP_DROP, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_MAP, DROP> },
    HeapHelperSpec { name: RT_MAP_RC, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_MAP, RC> },
    HeapHelperSpec { name: RT_MAP_SET, params: &[I64; 3], results: &[I64], locals: &[(1, I32)], build: set_body },
    HeapHelperSpec { name: RT_MAP_GET, params: &[I64; 2], results: &[I64], locals: &[(1, I32), (1, I64)], build: get_body },
    HeapHelperSpec { name: RT_MAP_HAS, params: &[I64; 2], results: &[I64], locals: &[(1, I32)], build: key_body::<M_MAP, HAS> },
    HeapHelperSpec { name: RT_MAP_LEN, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_MAP, LEN> },
    HeapHelperSpec { name: RT_MAP_REMOVE, params: &[I64; 2], results: &[I64], locals: &[(1, I32)], build: key_body::<M_MAP, REMOVE> },
    HeapHelperSpec { name: RT_MAP_KEY_AT, params: &[I64; 2], results: &[I64], locals: &[(1, I32), (1, I64)], build: at_body::<M_MAP, 0> },
    HeapHelperSpec { name: RT_MAP_VAL_AT, params: &[I64; 2], results: &[I64], locals: &[(1, I32), (1, I64)], build: at_body::<M_MAP, 1> },
];

pub(crate) const RT_SET_NEW: &str = "__sal_rt_set_new";
pub(crate) const RT_SET_CLONE: &str = "__sal_rt_set_clone";
pub(crate) const RT_SET_DROP: &str = "__sal_rt_set_drop";
pub(crate) const RT_SET_RC: &str = "__sal_rt_set_rc";
pub(crate) const RT_SET_INSERT: &str = "__sal_rt_set_insert";
pub(crate) const RT_SET_CONTAINS: &str = "__sal_rt_set_contains";
pub(crate) const RT_SET_REMOVE: &str = "__sal_rt_set_remove";
pub(crate) const RT_SET_LEN: &str = "__sal_rt_set_len";
pub(crate) const RT_SET_GET_AT: &str = "__sal_rt_set_get_at";

// @sace-calls new_body
// @sace-calls life_body
// @sace-calls key_body
// @sace-calls at_body
/// The single-word `Set` family.
pub(crate) const SET_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: RT_SET_NEW, params: &[], results: &[I64], locals: &[], build: new_body::<{ tag::SET }, 0> },
    HeapHelperSpec { name: RT_SET_CLONE, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_SET, CLONE> },
    HeapHelperSpec { name: RT_SET_DROP, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_SET, DROP> },
    HeapHelperSpec { name: RT_SET_RC, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_SET, RC> },
    HeapHelperSpec { name: RT_SET_INSERT, params: &[I64; 2], results: &[I64], locals: &[(1, I32)], build: key_body::<M_SET, INSERT> },
    HeapHelperSpec { name: RT_SET_CONTAINS, params: &[I64; 2], results: &[I64], locals: &[(1, I32)], build: key_body::<M_SET, HAS> },
    HeapHelperSpec { name: RT_SET_REMOVE, params: &[I64; 2], results: &[I64], locals: &[(1, I32)], build: key_body::<M_SET, REMOVE> },
    HeapHelperSpec { name: RT_SET_LEN, params: &[I64], results: &[I64], locals: &[], build: life_body::<M_SET, LEN> },
    HeapHelperSpec { name: RT_SET_GET_AT, params: &[I64; 2], results: &[I64], locals: &[(1, I32), (1, I64)], build: at_body::<M_SET, 0> },
];

/// `KcNew(TAG, 1, VW)`: an empty single-word map (`VW = 1`) or set (`VW = 0`).
pub(crate) fn new_body<const TAG: i32, const VW: i32>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.i32_const(TAG);
    c.i32_const(1);
    c.i32_const(VW);
    c.call_internal(KC_NEW);
}

/// `LIFE_OPS[OP](h = param 0, MASK)` (`KcDrop` also gets `Overflow`).
pub(crate) fn life_body<const MASK: i32, const OP: usize>(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(MASK);
    if OP == DROP {
        c.i64_const(OVERFLOW);
    }
    c.call_internal(LIFE_OPS[OP]);
}

// @sace-calls scratch_push
// @sace-calls scratch_pop
/// `KEY_OPS[OP](h = param 0, MASK, &[param 1])` through scratch at local 2.
pub(crate) fn key_body<const MASK: i32, const OP: usize>(c: &mut CodeBuf, env: &HeapEnv) {
    scratch_push(c, env, SCRATCH, 2);
    c.local_get(2);
    c.local_get(1);
    c.store_val(I64, 0);
    c.local_get(0);
    c.i32_const(MASK);
    c.local_get(2);
    c.call_internal(KEY_OPS[OP]);
    scratch_pop(c, SCRATCH, 2);
}

// @sace-calls scratch_pop
/// Pushes the scratch word at `at + off` when the `i64` status in local `r` is non-zero, else
/// `0`, then releases the scratch.
fn word_or_zero(c: &mut CodeBuf, at: u32, off: u32, r: u32) {
    c.local_get(at);
    c.load_val(I64, off);
    c.i64_const(0);
    c.local_get(r);
    c.op(0x50);
    c.op(0x45);
    c.op(0x1B);
    scratch_pop(c, SCRATCH, at);
}

// @sace-calls scratch_push
// @sace-calls word_or_zero
/// `KcAt(h = param 0, MASK, idx = param 1, scratch, WHICH, Overflow)` returning the word
/// (locals 2 `at`, 3 `r`).
pub(crate) fn at_body<const MASK: i32, const WHICH: i32>(c: &mut CodeBuf, env: &HeapEnv) {
    scratch_push(c, env, SCRATCH, 2);
    c.local_get(0);
    c.i32_const(MASK);
    c.local_get(1);
    c.local_get(2);
    c.i32_const(WHICH);
    c.i64_const(OVERFLOW);
    c.call_internal(KC_AT);
    c.local_set(3);
    word_or_zero(c, 2, 0, 3);
}

// @sace-calls scratch_push
// @sace-calls scratch_pop
/// `sal_rt_map_set(h, key, val)` (params 0..=2; local 3 `at`).
fn set_body(c: &mut CodeBuf, env: &HeapEnv) {
    scratch_push(c, env, SCRATCH, 3);
    for (off, param) in [(0, 1), (8, 2)] {
        c.local_get(3);
        c.local_get(param);
        c.store_val(I64, off);
    }
    c.local_get(0);
    c.i32_const(M_MAP);
    c.local_get(3);
    c.local_get(3);
    c.i32_const(8);
    c.op(0x6A);
    c.i32_const(0);
    c.call_internal(KC_SET);
    scratch_pop(c, SCRATCH, 3);
}

// @sace-calls scratch_push
// @sace-calls word_or_zero
/// `sal_rt_map_get(h, key)` (params 0, 1; locals 2 `at`, 3 `r`).
fn get_body(c: &mut CodeBuf, env: &HeapEnv) {
    scratch_push(c, env, SCRATCH, 2);
    c.local_get(2);
    c.local_get(1);
    c.store_val(I64, 0);
    c.local_get(0);
    c.i32_const(M_MAP);
    c.local_get(2);
    c.local_get(2);
    c.i32_const(8);
    c.op(0x6A);
    c.call_internal(KC_GET);
    c.local_set(3);
    word_or_zero(c, 2, 8, 3);
}

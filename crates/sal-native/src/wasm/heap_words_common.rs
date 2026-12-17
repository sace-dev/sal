//! Shared `SAL-7` multi-word plumbing of the WebAssembly heap: child-handle retention / release
//! for every container family a slot word may own (`ChildKind` `List` / `Map` / `Set` /
//! `Queue`, single- or multi-word), and the lowering-facing `sal_rt_{map,set,list,queue}_*_words`
//! entrypoints of `RT_MANIFEST` (`runtime/words_ffi.rs`).
//!
//! A child handle is dispatched on its slot tag: `tag::LIST` (`heap_list.rs`) and `tag::QUEUE`
//! (`heap_queue.rs`) use their family's clone / drop, every keyed-engine buffer (`Map` / `Set`
//! and the `WORDS_*` buffers of `heap_map_core.rs`) uses `KcClone` / `KcDrop`, whose final drop
//! releases its own children (R8). The entrypoints forward to the sticky-ABI engine helpers and
//! then trap in place on a recorded runtime error, where the JIT sets the sticky flag and traps
//! on return. Pointer arguments are linear-memory addresses (`i32`); a null `kinds` means every
//! word is plain.

use super::heap_list::{LIST_CLONE, LIST_DROP};
use super::heap_map_core::{BOUNDS, I32, I64, KC_LOOKUP, M_KEYED, M_MAP, M_SET, M_WMAP, M_WSET, OVERFLOW};
use super::heap_map_life::{KC_CLONE, KC_DROP};
use super::heap_map_ops::{KC_AT, KC_GET, KC_HAS, KC_INSERT, KC_REMOVE, KC_SET};
use super::heap_map_rt::trap_on_sticky;
use super::heap_mem::{HEAP_MEMCOPY, HEAP_ZERO};
use super::heap_words_keyed::{RT_MAP_NEW_WORDS, RT_SET_NEW_WORDS};
use super::heap_words_seq::{SEQ_LIST_NEW, SEQ_POP, SEQ_PUSH, SEQ_QUEUE_NEW, SEQ_SET};
use super::{HeapEnv, HeapHelperSpec, slot, tag};
use crate::wasm::encode::{CodeBuf, ValType};

/// Tag masks of the sequence families (`1 << tag`).
pub(crate) const M_LIST: i32 = 1 << tag::LIST;

pub(crate) const M_QUEUE: i32 = 1 << tag::QUEUE;
pub(crate) const M_WLIST: i32 = 1 << tag::WORDS_LIST;
pub(crate) const M_WQUEUE: i32 = 1 << tag::WORDS_QUEUE;

/// Multi-word buffers of the keyed engine (`sal_rt_words_*` handles other than pools).
pub(crate) const M_KC_WORDS: i32 = M_WMAP | M_WSET | M_WLIST | M_WQUEUE;

/// Every keyed-engine buffer tag.
pub(crate) const M_KC_ALL: i32 = M_KEYED | M_WLIST | M_WQUEUE;

/// Every tag a child word may name.
const M_CHILD: i32 = M_KC_ALL | M_LIST | M_QUEUE;

/// Child tag masks indexed by `ChildKind` byte (`Plain` = 0 has none).
pub(crate) const KIND_MASKS: [i32; 5] = [0, M_LIST | M_WLIST, M_MAP | M_WMAP, M_SET | M_WSET, M_QUEUE | M_WQUEUE];

/// `(h: i64, mask: i32) -> i64`: a fresh alias of live child `h` (tag in `mask`), else `0`.
pub(crate) const CHILD_CLONE: &str = "__sal_child_clone";

/// `(h: i64)`: drops one alias of child `h` (a dead handle is a silent no-op).
pub(crate) const CHILD_DROP: &str = "__sal_child_drop";

// @sace-calls child_clone_body
// @sace-calls child_drop_body
/// The child-dispatch family.
pub(crate) const CHILD_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: CHILD_CLONE, params: &[I64, I32], results: &[I64], locals: &[(1, I32)], build: child_clone_body },
    HeapHelperSpec { name: CHILD_DROP, params: &[I64], results: &[], locals: &[(1, I32)], build: child_drop_body },
];

/// Sets local `s` to the slot of the live handle in param 0 whose tag is in `mask` (`0` if dead,
/// no sticky trap) and returns `ret` (`None`: nothing) when it is dead.
fn live_slot_or_ret(c: &mut CodeBuf, mask: Option<u32>, s: u32, ret: Option<i64>) {
    c.local_get(0);
    match mask {
        Some(m) => c.local_get(m),
        None => c.i32_const(M_CHILD),
    }
    c.i64_const(0);
    c.call_internal(KC_LOOKUP);
    c.local_set(s);
    c.local_get(s);
    c.op(0x45);
    c.if_void();
    if let Some(r) = ret {
        c.i64_const(r);
    }
    c.ret();
    c.end();
}

/// `if (tag of slot local s == t) { return family(h) [drop] }`.
fn dispatch_tag(c: &mut CodeBuf, s: u32, t: i32, family: &'static str, keep: bool) {
    c.local_get(s);
    c.load_val(I32, slot::TAG);
    c.i32_const(t);
    c.op(0x46);
    c.if_void();
    c.local_get(0);
    c.call_internal(family);
    if !keep {
        c.drop_();
    }
    c.ret();
    c.end();
}

// @sace-calls live_slot_or_ret
// @sace-calls dispatch_tag
/// `ChildClone` (params 0 `h`, 1 `mask`; local 2 `slot`).
fn child_clone_body(c: &mut CodeBuf, _env: &HeapEnv) {
    live_slot_or_ret(c, Some(1), 2, Some(0));
    dispatch_tag(c, 2, tag::LIST, LIST_CLONE, true);
    dispatch_tag(c, 2, tag::QUEUE, "sal_rt_queue_clone", true);
    c.local_get(0);
    c.local_get(1);
    c.call_internal(KC_CLONE);
}

// @sace-calls live_slot_or_ret
// @sace-calls dispatch_tag
/// `ChildDrop` (param 0 `h`; local 1 `slot`).
fn child_drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    live_slot_or_ret(c, None, 1, None);
    dispatch_tag(c, 1, tag::LIST, LIST_DROP, false);
    dispatch_tag(c, 1, tag::QUEUE, "sal_rt_queue_drop", false);
    c.local_get(0);
    c.i32_const(M_KC_ALL);
    c.i64_const(0);
    c.call_internal(KC_DROP);
    c.drop_();
}

/// Pushes `vw * 8 + align8(vw)`: one slot's value words plus its padded kind bytes.
pub(crate) fn push_slot_bytes(c: &mut CodeBuf, vw: u32) {
    c.local_get(vw);
    c.i32_const(3);
    c.op(0x74);
    c.local_get(vw);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(-8);
    c.op(0x71);
    c.op(0x6A);
}

/// Pushes `local p + vw * 8` (the kind bytes of the slot at `p`).
pub(crate) fn push_kinds_addr(c: &mut CodeBuf, p: u32, vw: u32) {
    c.local_get(p);
    c.local_get(vw);
    c.i32_const(3);
    c.op(0x74);
    c.op(0x6A);
}

// @sace-calls push_kinds_addr
/// Writes one slot at `p`: the `vw` words at `src`, then its kind bytes (copied from `kinds`,
/// or zero when `kinds` is null) and zero padding.
pub(crate) fn write_slot(c: &mut CodeBuf, p: u32, src: u32, kinds: u32, vw: u32) {
    c.local_get(p);
    c.local_get(src);
    c.local_get(vw);
    c.i32_const(3);
    c.op(0x74);
    c.call_internal(HEAP_MEMCOPY);
    push_kinds_addr(c, p, vw);
    c.local_get(vw);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(-8);
    c.op(0x71);
    c.call_internal(HEAP_ZERO);
    c.local_get(kinds);
    c.if_void();
    push_kinds_addr(c, p, vw);
    c.local_get(kinds);
    c.local_get(vw);
    c.call_internal(HEAP_MEMCOPY);
    c.end();
}

/// One pushed argument of a forwarded call.
#[derive(Clone, Copy)]
enum Arg {
    /// The entrypoint's parameter `n`.
    P(u32),
    /// An `i32` constant (tag mask, `which`).
    C32(i32),
    /// An `i64` constant (index, sticky code).
    C64(i64),
}

use Arg::{C32, C64, P};

const W1: &[ValType] = &[I64];
const W2: &[ValType] = &[I64, I64];
const HP: &[ValType] = &[I64, I32];
const HPP: &[ValType] = &[I64, I32, I32];
const HPPP: &[ValType] = &[I64, I32, I32, I32];
const HWP: &[ValType] = &[I64, I64, I32];
const HWPP: &[ValType] = &[I64, I64, I32, I32];

/// `(lowered symbol, params, sticky-ABI helper, pushed arguments)`.
type Row = (&'static str, &'static [ValType], &'static str, &'static [Arg]);

const ROWS: [Row; 20] = [
    ("sal_rt_map_new_words", W2, RT_MAP_NEW_WORDS, &[P(0), P(1)]),
    ("sal_rt_map_set_words", HPPP, KC_SET, &[P(0), C32(M_WMAP), P(1), P(2), P(3)]),
    ("sal_rt_map_get_words", HPP, KC_GET, &[P(0), C32(M_WMAP), P(1), P(2)]),
    ("sal_rt_map_has_words", HP, KC_HAS, &[P(0), C32(M_WMAP), P(1)]),
    ("sal_rt_map_remove_words", HP, KC_REMOVE, &[P(0), C32(M_WMAP), P(1)]),
    ("sal_rt_map_key_at_words", HWP, KC_AT, &[P(0), C32(M_WMAP), P(1), P(2), C32(0), C64(BOUNDS)]),
    ("sal_rt_map_val_at_words", HWP, KC_AT, &[P(0), C32(M_WMAP), P(1), P(2), C32(1), C64(BOUNDS)]),
    ("sal_rt_set_new_words", W1, RT_SET_NEW_WORDS, &[P(0)]),
    ("sal_rt_set_insert_words", HP, KC_INSERT, &[P(0), C32(M_WSET), P(1)]),
    ("sal_rt_set_contains_words", HP, KC_HAS, &[P(0), C32(M_WSET), P(1)]),
    ("sal_rt_set_remove_words", HP, KC_REMOVE, &[P(0), C32(M_WSET), P(1)]),
    ("sal_rt_set_get_at_words", HWP, KC_AT, &[P(0), C32(M_WSET), P(1), P(2), C32(0), C64(BOUNDS)]),
    ("sal_rt_list_new_words", W1, SEQ_LIST_NEW, &[P(0)]),
    ("sal_rt_list_push_words", HPP, SEQ_PUSH, &[P(0), C32(M_WLIST), P(1), P(2)]),
    ("sal_rt_list_get_words", HWP, KC_AT, &[P(0), C32(M_WLIST), P(1), P(2), C32(1), C64(BOUNDS)]),
    ("sal_rt_list_set_words", HWPP, SEQ_SET, &[P(0), C32(M_WLIST), P(1), P(2), P(3)]),
    ("sal_rt_queue_new_words", W1, SEQ_QUEUE_NEW, &[P(0)]),
    ("sal_rt_queue_push_words", HPP, SEQ_PUSH, &[P(0), C32(M_WQUEUE), P(1), P(2)]),
    ("sal_rt_queue_pop_words", HP, SEQ_POP, &[P(0), C32(M_WQUEUE), P(1)]),
    ("sal_rt_queue_peek_words", HP, KC_AT, &[P(0), C32(M_WQUEUE), C64(0), P(1), C32(1), C64(OVERFLOW)]),
];

/// One spec per [`ROWS`] entry (local `n` after the params holds the result).
macro_rules! words_specs {
    ($($i:literal),*) => {
        [$(HeapHelperSpec { name: ROWS[$i].0, params: ROWS[$i].1, results: &[I64], locals: &[(1, I64)], build: forward_body::<$i> }),*]
    };
}

// @sace-calls forward_body
/// The lowering-facing multi-word `Map` / `Set` / `List` / `Queue` entrypoints.
pub(crate) const WORDS_RT_HELPERS: &[HeapHelperSpec] = &words_specs!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19);

// @sace-calls trap_on_sticky
/// Row `ROW` of [`ROWS`]: push its arguments, call the engine helper, trap on a sticky error.
fn forward_body<const ROW: usize>(c: &mut CodeBuf, env: &HeapEnv) {
    let (_, params, target, args) = ROWS[ROW];
    for arg in args {
        match *arg {
            P(n) => c.local_get(n),
            C32(v) => c.i32_const(v),
            C64(v) => c.i64_const(v),
        }
    }
    c.call_internal(target);
    let r = u32::try_from(params.len()).unwrap_or(u32::MAX);
    c.local_set(r);
    trap_on_sticky(c, env);
    c.local_get(r);
}

#[cfg(test)]
mod tests {
    use super::ROWS;

    /// Every forwarded row names a real `RT_MANIFEST` symbol of matching arity.
    #[test]
    fn rows_match_the_manifest() {
        for (sym, params, _, _) in ROWS {
            let spec = sal_mir::rt_manifest::rt_symbol(sym);
            assert_eq!(spec.map(|s| s.params.len()), Some(params.len()), "{sym}");
        }
    }
}

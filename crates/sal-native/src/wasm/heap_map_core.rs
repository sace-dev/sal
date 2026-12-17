//! Shared engine of the keyed heap families (`Map` / `Set` and the `SAL-7` `*_words` keyed
//! containers): handle lookup, buffer lifecycle, linear key search, copy-on-write isolation and
//! growth. The per-family entrypoints (`heap_map.rs`, `heap_words_keyed.rs`) and
//! the generic ops (`heap_map_ops.rs`) are thin wrappers over these helpers.
//!
//! Layout (insertion order, exactly the native `Ordered` table of `runtime/ordered.rs` seen
//! through `mapKeyAt` / `mapValAt` / `setGetAt`): a handle slot's `ptr` owns a shared buffer
//! block `[rc, len, cap, kw, vw, esz]` (little-endian `u32`s, [`hdr`]) followed by `cap` dense
//! entries of `esz` bytes each: `kw` key words, `vw` value words, then `vw` child-kind bytes
//! padded to 8 (sets have `vw = 0`). Lookups scan keys linearly (`memeq`); removal shifts the
//! later entries down, so positions stay dense and insertion-ordered.
//!
//! Aliasing matches `runtime::cow`: a clone is a fresh handle on the same buffer (`rc += 1`), a
//! write through a shared handle first copies the buffer (`rc > 1`) and retains every child of
//! the copy (R7), and `$live_allocs` counts buffers, not handles (a clone does not count, a
//! copy-on-write split does). Stale or foreign non-null handles record the sticky `Overflow`
//! trap and return `0`; the null handle is a silent no-op, as in `runtime::ordered`.

use super::heap_alloc::{HEAP_ALLOC, HEAP_CHECK, HEAP_REALLOC};
use super::heap_handles::{HANDLE_NEW, RT_SET_TRAP, add_global, slot_addr};
use super::heap_map_child::KC_RETAIN_ALL;
use super::heap_mem::{HEAP_MEMCOPY, HEAP_MEMEQ};
use super::heap_release::HANDLE_LIVE;
use super::{HeapEnv, HeapHelperSpec, LIVE_ALLOCS, MAX_ALLOC, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, SP_GLOBAL_IDX, ValType};

/// `(h: i64, mask: i32, code: i64) -> i32`: slot address of live handle `h` whose tag is in
/// `mask` (bit `1 << tag`), else `0`; a non-null miss records sticky `code` (unless `0`).
pub(crate) const KC_LOOKUP: &str = "__sal_kc_lookup";

/// `(tag, kw, vw: i32) -> i64`: a fresh handle on an empty buffer.
pub(crate) const KC_NEW: &str = "__sal_kc_new";

/// `(buf, key: i32) -> i32`: position of the `kw`-word key at `key`, or `-1`.
pub(crate) const KC_FIND: &str = "__sal_kc_find";

/// `(h: i64) -> i32`: the buffer of live `h`, copied first (with its children retained) when
/// shared.
pub(crate) const KC_ISOLATE: &str = "__sal_kc_isolate";

/// `(h: i64) -> i32`: the (unshared) buffer of `h` with room for one more entry.
pub(crate) const KC_RESERVE: &str = "__sal_kc_reserve";

/// Shared buffer header (byte offsets of `u32` fields) and its size.
pub(crate) mod hdr {
    pub(crate) const RC: u32 = 0;
    pub(crate) const LEN: u32 = 4;
    pub(crate) const CAP: u32 = 8;
    pub(crate) const KW: u32 = 12;
    pub(crate) const VW: u32 = 16;
    pub(crate) const ESZ: u32 = 20;
    pub(crate) const BYTES: i32 = 24;
}

/// Entries a fresh buffer reserves.
const INITIAL_CAP: i32 = 4;

/// Tag masks of the keyed families.
pub(crate) const M_MAP: i32 = 1 << tag::MAP;

pub(crate) const M_SET: i32 = 1 << tag::SET;
pub(crate) const M_WMAP: i32 = 1 << tag::WORDS_MAP;
pub(crate) const M_WSET: i32 = 1 << tag::WORDS_SET;
pub(crate) const M_KEYED: i32 = M_MAP | M_SET | M_WMAP | M_WSET;

/// Sticky trap codes (`sal_mir::trap::TrapCode`).
pub(crate) const OVERFLOW: i64 = 1;

pub(crate) const BOUNDS: i64 = 5;
pub(crate) const I32: ValType = ValType::I32;
pub(crate) const I64: ValType = ValType::I64;

// @sace-calls lookup_body
// @sace-calls new_body
// @sace-calls find_body
// @sace-calls isolate_body
// @sace-calls reserve_body
/// The keyed-container engine family.
pub(crate) const KEYED_CORE_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: KC_LOOKUP, params: &[I64, I32, I64], results: &[I32], locals: &[(1, I32)], build: lookup_body },
    HeapHelperSpec { name: KC_NEW, params: &[I32; 3], results: &[I64], locals: &[(2, I32)], build: new_body },
    HeapHelperSpec { name: KC_FIND, params: &[I32, I32], results: &[I32], locals: &[(5, I32)], build: find_body },
    HeapHelperSpec { name: KC_ISOLATE, params: &[I64], results: &[I32], locals: &[(4, I32)], build: isolate_body },
    HeapHelperSpec { name: KC_RESERVE, params: &[I64], results: &[I32], locals: &[(3, I32), (1, I64)], build: reserve_body },
];

/// Records sticky trap `code` (first one wins).
pub(crate) fn sticky(c: &mut CodeBuf, code: i64) {
    c.i64_const(code);
    c.call_internal(RT_SET_TRAP);
    c.drop_();
}

/// `if (i32 local l == 0) return (i64) 0`.
pub(crate) fn ret0_if_zero(c: &mut CodeBuf, l: u32) {
    c.local_get(l);
    c.op(0x45);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
}

/// Adds `delta` to header field `off` of the buffer in local `buf`.
pub(crate) fn bump(c: &mut CodeBuf, buf: u32, off: u32, delta: i32) {
    c.local_get(buf);
    c.local_get(buf);
    c.load_val(I32, off);
    c.i32_const(delta);
    c.op(0x6A);
    c.store_val(I32, off);
}

/// Pushes `buf + hdr::BYTES + idx * esz` (entry address) for `i32` locals `buf` / `idx`.
pub(crate) fn entry_addr(c: &mut CodeBuf, buf: u32, idx: u32) {
    c.local_get(buf);
    c.i32_const(hdr::BYTES);
    c.op(0x6A);
    c.local_get(idx);
    c.local_get(buf);
    c.load_val(I32, hdr::ESZ);
    c.op(0x6C);
    c.op(0x6A);
}

/// Pushes `kw * 8` (key bytes) of the buffer in local `buf`.
pub(crate) fn key_bytes(c: &mut CodeBuf, buf: u32) {
    c.local_get(buf);
    c.load_val(I32, hdr::KW);
    c.i32_const(3);
    c.op(0x74);
}

// @sace-calls trap_if_top
// @sace-calls exit
/// Reserves `bytes` (a multiple of 16) of shadow-stack scratch, leaving its address in `at`;
/// traps when the shadow stack is exhausted.
pub(crate) fn scratch_push(c: &mut CodeBuf, env: &HeapEnv, bytes: i32, at: u32) {
    c.global_get(SP_GLOBAL_IDX);
    c.i32_const(bytes);
    c.op(0x49);
    trap_if_top(c, env.exit());
    c.global_get(SP_GLOBAL_IDX);
    c.i32_const(bytes);
    c.op(0x6B);
    c.local_set(at);
    c.local_get(at);
    c.global_set(SP_GLOBAL_IDX);
}

/// Releases the scratch [`scratch_push`] reserved at `at`.
pub(crate) fn scratch_pop(c: &mut CodeBuf, bytes: i32, at: u32) {
    c.local_get(at);
    c.i32_const(bytes);
    c.op(0x6A);
    c.global_set(SP_GLOBAL_IDX);
}

/// `KcLookup` (params 0 `h`, 1 `mask`, 2 `code`; local 3 `slot`): `HandleLive(h, mask)`, else
/// records `code` (unless `0`) for a non-null handle.
fn lookup_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.op(0x50);
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    c.local_get(0);
    c.local_get(1);
    c.call_internal(HANDLE_LIVE);
    c.local_set(3);
    c.local_get(3);
    c.if_void();
    c.local_get(3);
    c.ret();
    c.end();
    c.local_get(2);
    c.op(0x50);
    c.op(0x45);
    c.if_void();
    c.local_get(2);
    c.call_internal(RT_SET_TRAP);
    c.drop_();
    c.end();
    c.i32_const(0);
}

/// `KcNew` (params 0 `tag`, 1 `kw`, 2 `vw`; locals 3 `esz`, 4 `buf`).
fn new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(1);
    c.local_get(2);
    c.op(0x6A);
    c.i32_const(3);
    c.op(0x74);
    c.local_get(2);
    c.i32_const(7);
    c.op(0x6A);
    c.i32_const(-8);
    c.op(0x71);
    c.op(0x6A);
    c.local_set(3);
    c.local_get(3);
    c.i32_const(INITIAL_CAP);
    c.op(0x6C);
    c.i32_const(hdr::BYTES);
    c.op(0x6A);
    c.call_internal(HEAP_ALLOC);
    c.local_set(4);
    for (off, val) in [(hdr::RC, None), (hdr::CAP, Some(None)), (hdr::KW, Some(Some(1))), (hdr::VW, Some(Some(2))), (hdr::ESZ, Some(Some(3)))] {
        c.local_get(4);
        match val {
            None => c.i32_const(1),
            Some(None) => c.i32_const(INITIAL_CAP),
            Some(Some(l)) => c.local_get(l),
        }
        c.store_val(I32, off);
    }
    c.local_get(0);
    c.local_get(4);
    c.i32_const(0);
    c.i32_const(0);
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
}

// @sace-calls entry_addr
// @sace-calls key_bytes
/// `KcFind` (params 0 `buf`, 1 `key`; locals 2 `i`, 3 `n`, 4 `p`, 5 `esz`, 6 `kb`).
fn find_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.load_val(I32, hdr::LEN);
    c.local_set(3);
    c.local_get(0);
    c.load_val(I32, hdr::ESZ);
    c.local_set(5);
    key_bytes(c, 0);
    c.local_set(6);
    c.local_get(0);
    c.i32_const(hdr::BYTES);
    c.op(0x6A);
    c.local_set(4);
    c.block_void();
    c.loop_void();
    c.local_get(2);
    c.local_get(3);
    c.op(0x4E);
    c.br_if(1);
    c.local_get(4);
    c.local_get(1);
    c.local_get(6);
    c.call_internal(HEAP_MEMEQ);
    c.if_void();
    c.local_get(2);
    c.ret();
    c.end();
    c.local_get(4);
    c.local_get(5);
    c.op(0x6A);
    c.local_set(4);
    c.local_get(2);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(2);
    c.br(0);
    c.end();
    c.end();
    c.i32_const(-1);
}

// @sace-calls bump
// @sace-calls slot_addr
// @sace-calls add_global
/// `KcIsolate` (param 0 `h`; locals 1 `slot`, 2 `buf`, 3 `new`, 4 `size`).
fn isolate_body(c: &mut CodeBuf, _env: &HeapEnv) {
    slot_addr(c, 0);
    c.local_set(1);
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, hdr::RC);
    c.i32_const(1);
    c.op(0x4D);
    c.if_void();
    c.local_get(2);
    c.ret();
    c.end();
    c.local_get(2);
    c.call_internal(HEAP_CHECK);
    c.local_set(4);
    c.local_get(4);
    c.call_internal(HEAP_ALLOC);
    c.local_set(3);
    c.local_get(3);
    c.local_get(2);
    c.local_get(4);
    c.call_internal(HEAP_MEMCOPY);
    bump(c, 2, hdr::RC, -1);
    c.local_get(3);
    c.i32_const(1);
    c.store_val(I32, hdr::RC);
    c.local_get(1);
    c.local_get(3);
    c.store_val(I32, slot::PTR);
    add_global(c, LIVE_ALLOCS, 1);
    c.local_get(3);
    c.call_internal(KC_RETAIN_ALL);
    c.local_get(3);
}

// @sace-calls slot_addr
/// `KcReserve` (param 0 `h`; locals 1 `slot`, 2 `buf`, 3 `cap`, 4 `size: i64`).
fn reserve_body(c: &mut CodeBuf, _env: &HeapEnv) {
    slot_addr(c, 0);
    c.local_set(1);
    c.local_get(1);
    c.load_val(I32, slot::PTR);
    c.local_set(2);
    c.local_get(2);
    c.load_val(I32, hdr::LEN);
    c.local_get(2);
    c.load_val(I32, hdr::CAP);
    c.op(0x49);
    c.if_void();
    c.local_get(2);
    c.ret();
    c.end();
    c.local_get(2);
    c.load_val(I32, hdr::CAP);
    c.i32_const(1);
    c.op(0x74);
    c.local_set(3);
    c.local_get(3);
    c.op(0xAD);
    c.local_get(2);
    c.load_val(I32, hdr::ESZ);
    c.op(0xAD);
    c.op(0x7E);
    c.i64_const(i64::from(hdr::BYTES));
    c.op(0x7C);
    c.local_set(4);
    c.local_get(2);
    // An oversized request becomes `-1`, which `HeapAlloc` rejects (trap) instead of wrapping.
    c.i32_const(-1);
    c.local_get(4);
    c.op(0xA7);
    c.local_get(4);
    c.i64_const(i64::from(MAX_ALLOC));
    c.op(0x56);
    c.op(0x1B);
    c.call_internal(HEAP_REALLOC);
    c.local_set(2);
    c.local_get(2);
    c.local_get(3);
    c.store_val(I32, hdr::CAP);
    c.local_get(1);
    c.local_get(2);
    c.store_val(I32, slot::PTR);
    c.local_get(2);
}

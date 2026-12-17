//! `Bytes` heap container: every `sal_rt_bytes_*` builtin of `RT_MANIFEST` (plus
//! `sal_rt_secret_scrub_bytes`) as an in-module helper named after its runtime symbol (so
//! [`super::rt_heap_helper`] routes it), and the `__sal_js_bytes_*` exports the ES2022 loader
//! marshals `Uint8Array`s through.
//!
//! A `Bytes` handle owns slot `[tag::BYTES, rc, ptr, len, cap, aux]`: `ptr` is `0` (empty, `cap
//! = 0`) or a heap block of at least `cap` bytes holding `len` bytes, and `aux` bit
//! [`SECRET_AUX`] marks a `Secret<Bytes>` buffer that `HandleFreeSlot` zero-scrubs on free.
//! Results match `runtime/bytes.rs` bit for bit: a stale or foreign handle reads as length `0`,
//! `bytesPush` / `bytesAppend` return `-1` and `bytesSet` / `bytesDrop` return `0` (nothing
//! changes), and the trapping builtins (`bytesGet` / `bytesSlice` out of bounds, `bytesToString`
//! on invalid UTF-8) trap through `$trap_wipe` where the native runtime raises its sticky flag.
//! Native `Bytes` handles are never shared (no `clone` / `rc` entry point), so every mutation
//! is in place, like `Vec<u8>`.

use super::heap_alloc::{HEAP_ALLOC, HEAP_REALLOC};
use super::heap_handles::{HANDLE_FREE_SLOT, HANDLE_NEW};
use super::heap_mem::HEAP_MEMCOPY;
use super::heap_release::HANDLE_LIVE;
use super::{HeapEnv, HeapHelperSpec, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};
use sal_mir::mir::{MirFunction, MirLinkage, MirModule, MirType};

/// `aux` bit of a `Secret<Bytes>` buffer (set by `sal_rt_secret_scrub_bytes`).
pub(crate) const SECRET_AUX: i32 = 1;

/// `(h: i64, tag: i32) -> i32`: slot address of live handle `h` with `tag`, `0` otherwise.
pub(crate) const BYTES_SLOT: &str = "__sal_bytes_slot";

/// `(tag: i32, src: i32, len: i32) -> i64`: a fresh `tag` handle holding a copy of `src[..len]`.
pub(crate) const BYTES_COPY_NEW: &str = "__sal_bytes_copy_new";

/// `(slot: i32, need: i32)`: grows the slot's block to hold `need` bytes (doubling, min 8).
const BYTES_RESERVE: &str = "__sal_bytes_reserve";

/// `(ptr: i32, len: i32) -> i32`: `1` when `ptr[..len]` is valid UTF-8 (`std::str::from_utf8`).
pub(crate) const UTF8_OK: &str = "__sal_utf8_ok";

const NEW: &str = "sal_rt_bytes_new";
const DROP: &str = "sal_rt_bytes_drop";
const LEN: &str = "sal_rt_bytes_len";
const PUSH: &str = "sal_rt_bytes_push";
const GET: &str = "sal_rt_bytes_get";
const SET: &str = "sal_rt_bytes_set";
const FROM_STR: &str = "sal_rt_bytes_from_str";
const TO_STR: &str = "sal_rt_bytes_to_str";
const SLICE: &str = "sal_rt_bytes_slice";
const APPEND: &str = "sal_rt_bytes_append";
const SCRUB: &str = "sal_rt_secret_scrub_bytes";
const JS_NEW: &str = "__sal_js_bytes_new";
const JS_PTR: &str = "__sal_js_bytes_ptr";
const JS_LEN: &str = "__sal_js_bytes_len";
const JS_DROP: &str = "__sal_js_bytes_drop";

/// Loader exports `JS_HEAP_BYTES` calls, emitted only when an export exchanges plain `Bytes`.
const JS_EXPORTS: &[&str] = &[JS_NEW, JS_PTR, JS_LEN, JS_DROP];

/// `true` if a function of `mir` calls a `Bytes` builtin, read off the `Debug` image of its body
/// (its `sal_rt_live_allocations` result then adds the linear-memory heap's live buffers).
pub(crate) fn module_uses_bytes(mir: &MirModule) -> bool {
    mir.functions.iter().any(|f| format!("{:?}", f.body).contains("\"sal_rt_bytes_"))
}

/// [`JS_EXPORTS`] when an exported function takes or returns a plain `Bytes` (an export that
/// exchanges any secret value is withheld from JS and needs no marshaling), else none.
pub(crate) fn js_exports(mir: &MirModule, ordered: &[&MirFunction]) -> &'static [&'static str] {
    let plain = |f: &MirFunction| {
        let secret = f.params.iter().any(|p| mir.scrubs.place_qual(&f.name, &p.name, &[]).has_secret()) || mir.scrubs.ret_qual(&f.name).has_secret();
        !secret && (f.ret == MirType::Bytes || f.params.iter().any(|p| p.ty == MirType::Bytes))
    };
    if ordered.iter().any(|f| f.linkage == MirLinkage::Export && plain(f)) { JS_EXPORTS } else { &[] }
}

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls slot_body
// @sace-calls copy_new_body
// @sace-calls reserve_body
// @sace-calls utf8_body
// @sace-calls new_body
// @sace-calls drop_body
// @sace-calls len_body
// @sace-calls push_body
// @sace-calls get_body
// @sace-calls set_body
// @sace-calls from_str_body
// @sace-calls to_str_body
// @sace-calls slice_body
// @sace-calls append_body
// @sace-calls scrub_body
// @sace-calls js_new_body
// @sace-calls js_ptr_body
// @sace-calls js_len_body
// @sace-calls js_drop_body
/// The `Bytes` family.
pub(crate) const BYTES_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: BYTES_SLOT, params: &[I64, I32], results: &[I32], locals: &[], build: slot_body },
    HeapHelperSpec { name: BYTES_COPY_NEW, params: &[I32; 3], results: &[I64], locals: &[(1, I32)], build: copy_new_body },
    HeapHelperSpec { name: BYTES_RESERVE, params: &[I32, I32], results: &[], locals: &[(1, I32)], build: reserve_body },
    HeapHelperSpec { name: UTF8_OK, params: &[I32, I32], results: &[I32], locals: &[(6, I32)], build: utf8_body },
    HeapHelperSpec { name: NEW, params: &[], results: &[I64], locals: &[], build: new_body },
    HeapHelperSpec { name: DROP, params: &[I64], results: &[I64], locals: &[], build: drop_body },
    HeapHelperSpec { name: LEN, params: &[I64], results: &[I64], locals: &[(1, I32)], build: len_body },
    HeapHelperSpec { name: PUSH, params: &[I64, I64], results: &[I64], locals: &[(2, I32)], build: push_body },
    HeapHelperSpec { name: GET, params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: get_body },
    HeapHelperSpec { name: SET, params: &[I64; 3], results: &[I64], locals: &[(1, I32)], build: set_body },
    HeapHelperSpec { name: FROM_STR, params: &[I64], results: &[I64], locals: &[(1, I32)], build: from_str_body },
    HeapHelperSpec { name: TO_STR, params: &[I64], results: &[I64], locals: &[(1, I32)], build: to_str_body },
    HeapHelperSpec { name: SLICE, params: &[I64; 3], results: &[I64], locals: &[(1, I32)], build: slice_body },
    HeapHelperSpec { name: APPEND, params: &[I64, I64], results: &[I64], locals: &[(4, I32)], build: append_body },
    HeapHelperSpec { name: SCRUB, params: &[I64], results: &[I64], locals: &[(1, I32)], build: scrub_body },
    HeapHelperSpec { name: JS_NEW, params: &[I32], results: &[I64], locals: &[(1, I32)], build: js_new_body },
    HeapHelperSpec { name: JS_PTR, params: &[I64], results: &[I32], locals: &[], build: js_ptr_body },
    HeapHelperSpec { name: JS_LEN, params: &[I64], results: &[I32], locals: &[], build: js_len_body },
    HeapHelperSpec { name: JS_DROP, params: &[I64], results: &[], locals: &[], build: js_drop_body },
];

/// `local[dst] = BytesSlot(local[h], tag::BYTES)`.
fn bytes_slot(c: &mut CodeBuf, h: u32, dst: u32) {
    c.local_get(h);
    c.i32_const(tag::BYTES);
    c.call_internal(BYTES_SLOT);
    c.local_set(dst);
}

/// Pushes the `i32` slot field `field` of the slot address in local `s`.
fn field(c: &mut CodeBuf, s: u32, field: u32) {
    c.local_get(s);
    c.load_val(I32, field);
}

/// Returns `val` (an `i64`) from the helper when the `i32` on top of the stack is non-zero.
fn ret_if(c: &mut CodeBuf, val: i64) {
    c.if_void();
    c.i64_const(val);
    c.ret();
    c.end();
}

/// Pushes `local[i64_idx] >=u len(slot)` (an index past the end, negative ones included).
fn index_oob(c: &mut CodeBuf, idx: u32, s: u32) {
    c.local_get(idx);
    field(c, s, slot::LEN);
    c.op(0xAD); // i64.extend_i32_u
    c.op(0x5A); // i64.ge_u
}

/// Pushes `local[i64_idx] >u 255` (not a byte).
fn not_byte(c: &mut CodeBuf, b: u32) {
    c.local_get(b);
    c.i64_const(255);
    c.op(0x56); // i64.gt_u
}

/// Pushes the byte address `ptr(slot) + wrap(local[i64_idx])`.
fn byte_addr(c: &mut CodeBuf, s: u32, idx: u32) {
    field(c, s, slot::PTR);
    c.local_get(idx);
    c.op(0xA7);
    c.op(0x6A);
}

/// `BytesSlot` (params 0 `h`, 1 `tag`): `HandleLive` for exactly `tag`; never traps.
fn slot_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(1);
    c.local_get(1);
    c.op(0x74); // i32.shl
    c.call_internal(HANDLE_LIVE);
}

/// `BytesCopyNew` (params 0 `tag`, 1 `src`, 2 `len`; local 3 `dst`).
fn copy_new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(2);
    c.if_void();
    c.local_get(2);
    c.call_internal(HEAP_ALLOC);
    c.local_set(3);
    c.local_get(3);
    c.local_get(1);
    c.local_get(2);
    c.call_internal(HEAP_MEMCOPY);
    c.end();
    for l in [0, 3, 2, 2] {
        c.local_get(l);
    }
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
}

/// `BytesReserve` (params 0 `slot`, 1 `need`; local 2 `cap`): `cap = max(2 * cap, 8, need)`,
/// or `need` past `MAX_ALLOC` (where `HeapRealloc` traps on an impossible `need`).
fn reserve_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(1);
    field(c, 0, slot::CAP);
    c.op(0x4D); // i32.le_u
    c.if_void();
    c.ret();
    c.end();
    field(c, 0, slot::CAP);
    c.i32_const(1);
    c.op(0x74);
    c.local_set(2);
    for (floor, bound) in [(None, 8), (Some(1), 0)] {
        c.local_get(2);
        match floor {
            Some(l) => c.local_get(l),
            None => c.i32_const(bound),
        }
        c.op(0x49); // i32.lt_u
        c.if_void();
        match floor {
            Some(l) => c.local_get(l),
            None => c.i32_const(bound),
        }
        c.local_set(2);
        c.end();
    }
    c.local_get(2);
    c.i32_const(super::MAX_ALLOC);
    c.op(0x4B); // i32.gt_u
    c.if_void();
    c.local_get(1);
    c.local_set(2);
    c.end();
    c.local_get(0);
    field(c, 0, slot::PTR);
    c.local_get(2);
    c.call_internal(HEAP_REALLOC);
    c.store_val(I32, slot::PTR);
    c.local_get(0);
    c.local_get(2);
    c.store_val(I32, slot::CAP);
}

/// `sal_rt_bytes_new`.
fn new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.i32_const(tag::BYTES);
    for _ in 0..4 {
        c.i32_const(0);
    }
    c.call_internal(HANDLE_NEW);
}

/// `sal_rt_bytes_drop` (param 0 `h`): `1` when it freed a live buffer, else `0`.
fn drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::BYTES);
    c.call_internal(BYTES_SLOT);
    c.op(0x45);
    ret_if(c, 0);
    c.local_get(0);
    c.call_internal(HANDLE_FREE_SLOT);
    c.i64_const(1);
}

/// `sal_rt_bytes_len` (param 0 `h`; local 1 `slot`).
fn len_body(c: &mut CodeBuf, _env: &HeapEnv) {
    bytes_slot(c, 0, 1);
    c.local_get(1);
    c.op(0x45);
    ret_if(c, 0);
    field(c, 1, slot::LEN);
    c.op(0xAD);
}

/// `sal_rt_bytes_push` (params 0 `h`, 1 `byte`; locals 2 `slot`, 3 `len`).
fn push_body(c: &mut CodeBuf, _env: &HeapEnv) {
    not_byte(c, 1);
    ret_if(c, -1);
    bytes_slot(c, 0, 2);
    c.local_get(2);
    c.op(0x45);
    ret_if(c, -1);
    field(c, 2, slot::LEN);
    c.local_set(3);
    c.local_get(2);
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.call_internal(BYTES_RESERVE);
    field(c, 2, slot::PTR);
    c.local_get(3);
    c.op(0x6A);
    c.local_get(1);
    c.op(0xA7);
    c.wasm_store_mem(I32, 1, 0);
    c.local_get(2);
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.store_val(I32, slot::LEN);
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.op(0xAD);
}

// @sace-calls exit
/// `sal_rt_bytes_get` (params 0 `h`, 1 `idx`; local 2 `slot`): traps on a dead handle or an
/// index outside `0..len`.
fn get_body(c: &mut CodeBuf, env: &HeapEnv) {
    bytes_slot(c, 0, 2);
    c.local_get(2);
    c.op(0x45);
    index_oob(c, 1, 2);
    c.op(0x72);
    trap_if_top(c, env.exit());
    byte_addr(c, 2, 1);
    c.wasm_load_mem(I32, 1, 0);
    c.op(0xAD);
}

/// `sal_rt_bytes_set` (params 0 `h`, 1 `idx`, 2 `byte`; local 3 `slot`): `1` if written.
fn set_body(c: &mut CodeBuf, _env: &HeapEnv) {
    bytes_slot(c, 0, 3);
    not_byte(c, 2);
    c.local_get(3);
    c.op(0x45);
    c.op(0x72);
    index_oob(c, 1, 3);
    c.op(0x72);
    ret_if(c, 0);
    byte_addr(c, 3, 1);
    c.local_get(2);
    c.op(0xA7);
    c.wasm_store_mem(I32, 1, 0);
    c.i64_const(1);
}

#[path = "heap_utf8.rs"]
mod heap_utf8;

use heap_utf8::utf8_body;

#[path = "heap_bytes_ops.rs"]
mod ops;

use ops::{append_body, from_str_body, js_drop_body, js_len_body, js_new_body, js_ptr_body, scrub_body, slice_body, to_str_body};

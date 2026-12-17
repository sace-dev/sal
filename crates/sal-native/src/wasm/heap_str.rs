//! UTF-8 `String` heap family: `sal_rt_str_*` runtime helpers over [`super::tag::STR`] handles
//! (`[tag = STR, rc, ptr, len, cap, aux]`, `ptr` an owned block of `cap >= len` bytes), interned
//! `rodata` literals, `StrSlice` equality, and the `__sal_js_str_*` exports of the ES2022 loader.
//!
//! Semantics follow `runtime.rs` bit-for-bit on valid handles; where the native runtime returns
//! `0` for a stale or foreign handle, these helpers trap (fail closed). Every `String` value is
//! well-formed UTF-8 (literals, UTF-8-checked JS input, and slices on char boundaries), so the
//! char-boundary check of `stringSlice` only has to reject continuation bytes (`0b10xx_xxxx`).
//!
//! A literal is interned like `sal_rt_str_from_utf8`: its handle is cached in an 8-byte word in
//! front of its `rodata` bytes and pinned at [`IMMORTAL_RC`], so a scope-exit release never frees
//! it and evaluating it in a loop allocates once (it stays counted in `$live_strings`).

#[path = "heap_str_view.rs"]
mod view;

use super::heap_alloc::HEAP_ALLOC;
use super::heap_handles::{HANDLE_NEW, HANDLE_RELEASE, HANDLE_SLOT, RT_LIVE_STRINGS};
use super::heap_release::{HANDLE_LIVE, HEAP_SCRUB_SECRETS};
use super::heap_mem::{HEAP_MEMCOPY, HEAP_MEMEQ};
use super::{HeapEnv, HeapHelperSpec, HeapRegistry, MAX_ALLOC, slot, tag};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};
use sal_mir::mir::{MirFunction, MirLinkage, MirModule, MirType};
use std::collections::BTreeSet;

/// `(len: i32) -> i64`: a fresh zeroed `len`-byte `String` handle (traps on a negative length).
pub(crate) const STR_ALLOC: &str = "__sal_str_alloc";

/// `(h: i64) -> i32`: linear-memory address of the bytes of `String` `h`.
pub(crate) const STR_PTR: &str = "__sal_str_ptr";

/// `(h: i64) -> i32`: byte length of `String` `h`.
pub(crate) const STR_LEN32: &str = "__sal_str_len32";

/// `(cache: i32, ptr: i32, len: i32) -> i64`: the interned handle of the literal at `ptr`.
pub(crate) const STR_LIT: &str = "__sal_str_lit";

/// `(ha, sa, la, hb, sb, lb: i64) -> i64`: `strSliceEquals` over two `StrSlice` views.
pub(crate) const STR_VIEW_EQ: &str = "__sal_str_view_eq";

/// `sal_rt_*` builtins, named after their symbol ([`super::rt_heap_helper`]) with the
/// `RT_MANIFEST` signatures (pointers are `i32`).
pub(crate) const RT_STR_FROM_UTF8: &str = "sal_rt_str_from_utf8";

pub(crate) const RT_STR_LEN: &str = "sal_rt_str_len";
pub(crate) const RT_STR_BYTE_AT: &str = "sal_rt_str_byte_at";
pub(crate) const RT_STR_SLICE: &str = "sal_rt_str_slice";
pub(crate) const RT_STR_CONCAT: &str = "sal_rt_str_concat";
pub(crate) const RT_STR_EQ: &str = "sal_rt_str_eq";

/// `(h: i64, keep: i64) -> i64`: the native scope-exit release (`own_pass::release`) of a handle
/// of any family, dispatched on its tag (`heap_release.rs`).
pub(crate) const RT_RELEASE: &str = "sal_rt_handle_release";

/// ES2022 loader contract (`es_bridge/marshal.rs`).
pub(crate) const JS_STR_NEW: &str = "__sal_js_str_new";

pub(crate) const JS_STR_PTR: &str = "__sal_js_str_ptr";
pub(crate) const JS_STR_LEN: &str = "__sal_js_str_len";
pub(crate) const JS_STR_DROP: &str = "__sal_js_str_drop";

/// Reference count an interned literal is re-pinned at on every evaluation.
pub(crate) const IMMORTAL_RC: i32 = 0x4000_0000;

const I32: ValType = ValType::I32;
const I64: ValType = ValType::I64;

// @sace-calls alloc_body
// @sace-calls ptr_body
// @sace-calls len32_body
// @sace-calls lit_body
// @sace-calls view::view_eq_body
// @sace-calls from_utf8_body
// @sace-calls len_body
// @sace-calls byte_at_body
// @sace-calls slice_body
// @sace-calls concat_body
// @sace-calls eq_body
// @sace-calls js_new_body
// @sace-calls js_drop_body
/// The `String` family.
pub(crate) const STR_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: STR_ALLOC, params: &[I32], results: &[I64], locals: &[(1, I32)], build: alloc_body },
    HeapHelperSpec { name: STR_PTR, params: &[I64], results: &[I32], locals: &[], build: ptr_body },
    HeapHelperSpec { name: STR_LEN32, params: &[I64], results: &[I32], locals: &[], build: len32_body },
    HeapHelperSpec { name: STR_LIT, params: &[I32; 3], results: &[I64], locals: &[(1, I64)], build: lit_body },
    HeapHelperSpec { name: STR_VIEW_EQ, params: &[I64; 6], results: &[I64], locals: &[(2, I32)], build: view::view_eq_body },
    HeapHelperSpec { name: RT_STR_FROM_UTF8, params: &[I32, I64], results: &[I64], locals: &[(1, I64)], build: from_utf8_body },
    HeapHelperSpec { name: RT_STR_LEN, params: &[I64], results: &[I64], locals: &[], build: len_body },
    HeapHelperSpec { name: RT_STR_BYTE_AT, params: &[I64, I64], results: &[I64], locals: &[(1, I32)], build: byte_at_body },
    HeapHelperSpec { name: RT_STR_SLICE, params: &[I64; 3], results: &[I64], locals: &[(2, I32)], build: slice_body },
    HeapHelperSpec { name: RT_STR_CONCAT, params: &[I64, I64], results: &[I64], locals: &[(5, I32), (1, I64)], build: concat_body },
    HeapHelperSpec { name: RT_STR_EQ, params: &[I64, I64], results: &[I64], locals: &[(2, I32)], build: eq_body },
    HeapHelperSpec { name: JS_STR_NEW, params: &[I32], results: &[I64], locals: &[], build: js_new_body },
    HeapHelperSpec { name: JS_STR_PTR, params: &[I64], results: &[I32], locals: &[], build: ptr_body },
    HeapHelperSpec { name: JS_STR_LEN, params: &[I64], results: &[I32], locals: &[], build: len32_body },
    HeapHelperSpec { name: JS_STR_DROP, params: &[I64], results: &[], locals: &[], build: js_drop_body },
];

/// `true` for a plain (non-secret) `String` parameter or result of exported `f`.
fn plain_str(mir: &MirModule, f: &MirFunction) -> bool {
    let secret = f.params.iter().any(|p| mir.scrubs.place_qual(&f.name, &p.name, &[]).has_secret()) || mir.scrubs.ret_qual(&f.name).has_secret();
    !secret && (f.ret == MirType::String || f.params.iter().any(|p| p.ty == MirType::String))
}

/// Helpers to export under their own names: the `__sal_js_str_*` loader contract when an export
/// exchanges a plain `String`, and `__sal_rt_live_strings` whenever the `String` family is used.
pub(crate) fn str_exports(mir: &MirModule, ordered: &[&MirFunction], used: &BTreeSet<&'static str>) -> Vec<&'static str> {
    let js = ordered.iter().any(|f| f.linkage == MirLinkage::Export && plain_str(mir, f));
    let mut out = Vec::new();
    if js {
        out.extend([JS_STR_NEW, JS_STR_PTR, JS_STR_LEN, JS_STR_DROP]);
    }
    if js || used.iter().any(|n| *n != RT_RELEASE && STR_HELPERS.iter().any(|s| s.name == *n)) {
        out.push(RT_LIVE_STRINGS);
    }
    out
}

// @sace-calls str_exports
// @sace-calls js_exports
// @sace-calls resolve
/// Resolves the heap helpers the lowered bodies call (`used`) plus the [`str_exports`] and the
/// `Bytes` loader exports, which it adds to `used` and returns for Section 7, plus the trap-time
/// [`HEAP_SCRUB_SECRETS`] walk when a heap module holds a `Secret`. Heap-free modules resolve
/// nothing (zero-alloc).
pub(crate) fn resolve_heap(mir: &MirModule, ordered: &[&MirFunction], used: &mut BTreeSet<&'static str>, env: HeapEnv) -> (HeapRegistry, Vec<&'static str>) {
    let mut exports = str_exports(mir, ordered, used);
    exports.extend_from_slice(super::heap_bytes::js_exports(mir, ordered));
    used.extend(exports.iter().copied());
    let reg = HeapRegistry::resolve(used, env);
    if !reg.is_used() || (mir.scrubs.fns.is_empty() && mir.scrubs.fields.is_empty()) {
        return (reg, exports);
    }
    used.insert(HEAP_SCRUB_SECRETS);
    (HeapRegistry::resolve(used, env), exports)
}

/// Pushes the slot address of the `String` handle in local `h` (traps unless it is one).
pub(super) fn str_slot(c: &mut CodeBuf, h: u32) {
    c.local_get(h);
    c.i32_const(tag::STR);
    c.call_internal(HANDLE_SLOT);
}

/// Traps through `env` when the `i32` on top of the stack is non-zero.
pub(super) fn trap(c: &mut CodeBuf, env: &HeapEnv) {
    trap_if_top(c, env.exit());
}

/// `StrAlloc` (param 0 `len`; local 1 `p`).
fn alloc_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(HEAP_ALLOC);
    c.local_set(1);
    c.i32_const(tag::STR);
    c.local_get(1);
    c.local_get(0);
    c.local_get(0);
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
}

fn ptr_body(c: &mut CodeBuf, _env: &HeapEnv) {
    str_slot(c, 0);
    c.load_val(I32, slot::PTR);
}

fn len32_body(c: &mut CodeBuf, _env: &HeapEnv) {
    str_slot(c, 0);
    c.load_val(I32, slot::LEN);
}

fn len_body(c: &mut CodeBuf, _env: &HeapEnv) {
    str_slot(c, 0);
    c.load_val(I32, slot::LEN);
    c.op(0xAD); // i64.extend_i32_u
}

/// `__sal_js_str_new(len)`: an owned buffer the loader fills with UTF-8.
fn js_new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.call_internal(STR_ALLOC);
}

/// `__sal_js_str_drop(h)`: the lenient compiler release (an interned literal stays); anything
/// but a live `String` handle (an `Own` / `List` / `Bytes` one, say) is left alone.
fn js_drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(1 << tag::STR);
    c.call_internal(HANDLE_LIVE);
    c.op(0x45);
    c.if_void();
    c.ret();
    c.end();
    c.local_get(0);
    c.i64_const(0);
    c.call_internal(HANDLE_RELEASE);
    c.drop_();
}

/// `StrLit` (params 0 `cache`, 1 `ptr`, 2 `len`; local 3 `h`).
fn lit_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.load_val(I64, 0);
    c.local_set(3);
    c.local_get(3);
    c.op(0x50); // i64.eqz
    c.if_void();
    c.local_get(1);
    c.local_get(2);
    c.op(0xAD);
    c.call_internal(RT_STR_FROM_UTF8);
    c.local_set(3);
    c.local_get(0);
    c.local_get(3);
    c.store_val(I64, 0);
    c.end();
    str_slot(c, 3);
    c.i32_const(IMMORTAL_RC);
    c.store_val(I32, slot::RC);
    c.local_get(3);
}

/// `sal_rt_str_from_utf8` (params 0 `ptr`, 1 `len`; local 2 `h`): copies `len` bytes.
fn from_utf8_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(1);
    c.i64_const(i64::from(MAX_ALLOC));
    c.op(0x56); // i64.gt_u (a negative length is huge)
    trap(c, env);
    c.local_get(1);
    c.op(0xA7);
    c.call_internal(STR_ALLOC);
    c.local_set(2);
    c.local_get(2);
    c.call_internal(STR_PTR);
    c.local_get(0);
    c.local_get(1);
    c.op(0xA7);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(2);
}

// @sace-calls str_slot
// @sace-calls trap
/// `sal_rt_str_byte_at` (params 0 `h`, 1 `idx`; local 2 `slot`): traps unless `0 <= idx < len`.
fn byte_at_body(c: &mut CodeBuf, env: &HeapEnv) {
    str_slot(c, 0);
    c.local_set(2);
    c.local_get(1);
    c.local_get(2);
    c.load_val(I32, slot::LEN);
    c.op(0xAD);
    c.op(0x5A); // i64.ge_u (a negative index is huge)
    trap(c, env);
    c.local_get(2);
    c.load_val(I32, slot::PTR);
    c.local_get(1);
    c.op(0xA7);
    c.op(0x6A);
    c.wasm_load_mem(I32, 1, 0);
    c.op(0xAD);
}

/// Traps when the `i64` offset in local `at` is below the `i32` length in local `len` and the
/// byte at `ptr + at` is a UTF-8 continuation byte (`at` is not a char boundary).
fn check_boundary(c: &mut CodeBuf, env: &HeapEnv, ptr: u32, len: u32, at: u32) {
    c.local_get(at);
    c.local_get(len);
    c.op(0xAD);
    c.op(0x53); // i64.lt_s
    c.if_void();
    c.local_get(ptr);
    c.local_get(at);
    c.op(0xA7);
    c.op(0x6A);
    c.wasm_load_mem(I32, 1, 0);
    c.i32_const(0xC0);
    c.op(0x71);
    c.i32_const(0x80);
    c.op(0x46);
    trap(c, env);
    c.end();
}

// @sace-calls str_slot
// @sace-calls trap
// @sace-calls check_boundary
/// `sal_rt_str_slice` (params 0 `h`, 1 `start`, 2 `end`; locals 3 `ptr`, 4 `len`): traps
/// unless `0 <= start <= end <= len` with both ends on char boundaries.
fn slice_body(c: &mut CodeBuf, env: &HeapEnv) {
    str_slot(c, 0);
    c.load_val(I32, slot::PTR);
    c.local_set(3);
    str_slot(c, 0);
    c.load_val(I32, slot::LEN);
    c.local_set(4);
    c.local_get(1);
    c.i64_const(0);
    c.op(0x53);
    c.local_get(2);
    c.local_get(1);
    c.op(0x53);
    c.op(0x72);
    c.local_get(2);
    c.local_get(4);
    c.op(0xAD);
    c.op(0x55); // i64.gt_s
    c.op(0x72);
    trap(c, env);
    check_boundary(c, env, 3, 4, 1);
    check_boundary(c, env, 3, 4, 2);
    // The source block never moves, so `ptr` stays valid across the allocation.
    c.local_get(2);
    c.local_get(1);
    c.op(0x7D);
    c.op(0xA7);
    c.local_set(4);
    c.local_get(4);
    c.call_internal(STR_ALLOC);
    c.local_set(0);
    c.local_get(0);
    c.call_internal(STR_PTR);
    c.local_get(3);
    c.local_get(1);
    c.op(0xA7);
    c.op(0x6A);
    c.local_get(4);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(0);
}

/// Loads `[ptr, len]` of the `String` handle in local `h` into `i32` locals `ptr` / `len`.
fn load_parts(c: &mut CodeBuf, h: u32, ptr: u32, len: u32) {
    for (local, field) in [(ptr, slot::PTR), (len, slot::LEN)] {
        str_slot(c, h);
        c.load_val(I32, field);
        c.local_set(local);
    }
}

/// `memcopy(dst + at, src, len)` over `i32` locals (`at = None` copies to `dst`).
fn copy_into(c: &mut CodeBuf, dst: u32, at: Option<u32>, src: u32, len: u32) {
    c.local_get(dst);
    if let Some(at) = at {
        c.local_get(at);
        c.op(0x6A);
    }
    c.local_get(src);
    c.local_get(len);
    c.call_internal(HEAP_MEMCOPY);
}

// @sace-calls load_parts
// @sace-calls copy_into
// @sace-calls trap
/// `sal_rt_str_concat` (params 0 `a`, 1 `b`; locals 2 `pa`, 3 `la`, 4 `pb`, 5 `lb`, 6 `dst`,
/// 7 `h`): traps when `la + lb` exceeds the largest allocation.
fn concat_body(c: &mut CodeBuf, env: &HeapEnv) {
    load_parts(c, 0, 2, 3);
    load_parts(c, 1, 4, 5);
    c.local_get(3);
    c.op(0xAD);
    c.local_get(5);
    c.op(0xAD);
    c.op(0x7C);
    c.i64_const(i64::from(MAX_ALLOC));
    c.op(0x56);
    trap(c, env);
    c.local_get(3);
    c.local_get(5);
    c.op(0x6A);
    c.call_internal(STR_ALLOC);
    c.local_set(7);
    c.local_get(7);
    c.call_internal(STR_PTR);
    c.local_set(6);
    copy_into(c, 6, None, 2, 3);
    copy_into(c, 6, Some(3), 4, 5);
    c.local_get(7);
}

// @sace-calls load_parts
/// `sal_rt_str_eq` (params 0 `a`, 1 `b`; locals 2 `pa`, 3 `la`): byte equality.
fn eq_body(c: &mut CodeBuf, _env: &HeapEnv) {
    load_parts(c, 0, 2, 3);
    str_slot(c, 1);
    c.load_val(I32, slot::LEN);
    c.local_get(3);
    c.op(0x47);
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(2);
    c.local_get(1);
    c.call_internal(STR_PTR);
    c.local_get(3);
    c.call_internal(HEAP_MEMEQ);
    c.op(0xAD);
}

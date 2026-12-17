//! `Bytes` builtins that mint or splice buffers (`bytesFromString`, `bytesToString`,
//! `bytesSlice`, `bytesAppend`), the `Secret<Bytes>` scrub mark, and the `__sal_js_bytes_*`
//! loader exports.

use super::{BYTES_COPY_NEW, BYTES_RESERVE, BYTES_SLOT, SECRET_AUX, UTF8_OK, byte_addr, bytes_slot, field, ret_if};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};
use crate::wasm::heap::heap_alloc::HEAP_ALLOC;
use crate::wasm::heap::heap_handles::{HANDLE_NEW, HANDLE_RELEASE, HANDLE_SLOT};
use crate::wasm::heap::heap_release::HANDLE_LIVE;
use crate::wasm::heap::heap_mem::HEAP_MEMCOPY;
use crate::wasm::heap::{HeapEnv, slot, tag};

const I32: ValType = ValType::I32;

/// `sal_rt_bytes_from_str` (param 0 `text`; local 1 `slot`): `0` for a dead `String` handle.
pub(super) fn from_str_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(tag::STR);
    c.call_internal(BYTES_SLOT);
    c.local_set(1);
    c.local_get(1);
    c.op(0x45);
    ret_if(c, 0);
    c.i32_const(tag::BYTES);
    field(c, 1, slot::PTR);
    field(c, 1, slot::LEN);
    c.call_internal(BYTES_COPY_NEW);
}

// @sace-calls exit
/// `sal_rt_bytes_to_str` (param 0 `data`; local 1 `slot`): a fresh `String`; traps on a dead
/// handle or invalid UTF-8.
pub(super) fn to_str_body(c: &mut CodeBuf, env: &HeapEnv) {
    bytes_slot(c, 0, 1);
    c.local_get(1);
    c.op(0x45);
    trap_if_top(c, env.exit());
    field(c, 1, slot::PTR);
    field(c, 1, slot::LEN);
    c.call_internal(UTF8_OK);
    c.op(0x45);
    trap_if_top(c, env.exit());
    c.i32_const(tag::STR);
    field(c, 1, slot::PTR);
    field(c, 1, slot::LEN);
    c.call_internal(BYTES_COPY_NEW);
}

// @sace-calls exit
/// `sal_rt_bytes_slice` (params 0 `data`, 1 `start`, 2 `end`; local 3 `slot`): traps unless
/// `0 <= start <= end <= len`.
pub(super) fn slice_body(c: &mut CodeBuf, env: &HeapEnv) {
    bytes_slot(c, 0, 3);
    c.local_get(3);
    c.op(0x45);
    c.local_get(1);
    c.i64_const(0);
    c.op(0x53);
    c.op(0x72);
    c.local_get(2);
    c.local_get(1);
    c.op(0x53);
    c.op(0x72);
    c.local_get(2);
    field(c, 3, slot::LEN);
    c.op(0xAD);
    c.op(0x55);
    c.op(0x72);
    trap_if_top(c, env.exit());
    c.i32_const(tag::BYTES);
    byte_addr(c, 3, 1);
    c.local_get(2);
    c.local_get(1);
    c.op(0x7D); // i64.sub
    c.op(0xA7);
    c.call_internal(BYTES_COPY_NEW);
}

/// `sal_rt_bytes_append` (params 0 `dst`, 1 `src`; locals 2 `dslot`, 3 `sslot`, 4 `dlen`, 5
/// `slen`): `src`'s length is read before `dst` grows, so `dst == src` doubles the buffer.
pub(super) fn append_body(c: &mut CodeBuf, _env: &HeapEnv) {
    bytes_slot(c, 0, 2);
    bytes_slot(c, 1, 3);
    c.local_get(2);
    c.op(0x45);
    c.local_get(3);
    c.op(0x45);
    c.op(0x72);
    ret_if(c, -1);
    field(c, 2, slot::LEN);
    c.local_set(4);
    field(c, 3, slot::LEN);
    c.local_set(5);
    c.local_get(2);
    c.local_get(4);
    c.local_get(5);
    c.op(0x6A);
    c.call_internal(BYTES_RESERVE);
    field(c, 2, slot::PTR);
    c.local_get(4);
    c.op(0x6A);
    field(c, 3, slot::PTR);
    c.local_get(5);
    c.call_internal(HEAP_MEMCOPY);
    c.local_get(2);
    c.local_get(4);
    c.local_get(5);
    c.op(0x6A);
    c.store_val(I32, slot::LEN);
    c.local_get(4);
    c.local_get(5);
    c.op(0x6A);
    c.op(0xAD);
}

/// `sal_rt_secret_scrub_bytes` (param 0 `h`; local 1 `slot`): marks a live buffer secret
/// (`void` natively; returns `0` so call sites drop one word).
pub(super) fn scrub_body(c: &mut CodeBuf, _env: &HeapEnv) {
    bytes_slot(c, 0, 1);
    c.local_get(1);
    c.if_void();
    c.local_get(1);
    field(c, 1, slot::AUX);
    c.i32_const(SECRET_AUX);
    c.op(0x72);
    c.store_val(I32, slot::AUX);
    c.end();
    c.i64_const(0);
}

/// `__sal_js_bytes_new(len)` (local 1 `ptr`): an owned, zeroed `len`-byte buffer.
pub(super) fn js_new_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.if_void();
    c.local_get(0);
    c.call_internal(HEAP_ALLOC);
    c.local_set(1);
    c.end();
    c.i32_const(tag::BYTES);
    for l in [1, 0, 0] {
        c.local_get(l);
    }
    c.i32_const(0);
    c.call_internal(HANDLE_NEW);
}

/// `__sal_js_bytes_{ptr,len}(h)`: one slot word of a live `Bytes` handle (traps otherwise).
fn js_word(c: &mut CodeBuf, word: u32) {
    c.local_get(0);
    c.i32_const(tag::BYTES);
    c.call_internal(HANDLE_SLOT);
    c.load_val(I32, word);
}

// @sace-calls js_word
pub(super) fn js_ptr_body(c: &mut CodeBuf, _env: &HeapEnv) {
    js_word(c, slot::PTR);
}

// @sace-calls js_word
pub(super) fn js_len_body(c: &mut CodeBuf, _env: &HeapEnv) {
    js_word(c, slot::LEN);
}

/// `__sal_js_bytes_drop(h)`: the loader's release of a `Bytes` handle it owns; any other handle
/// (a `String` / `Own` / `List` one, say) is left alone.
pub(super) fn js_drop_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.i32_const(1 << tag::BYTES);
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

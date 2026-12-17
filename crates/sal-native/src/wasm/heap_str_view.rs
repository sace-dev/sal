//! `String` family helpers over raw slot words: `strSliceEquals` over two `StrSlice` views.

use super::super::heap_mem::HEAP_MEMEQ;
use super::super::{HeapEnv, slot};
use super::{STR_PTR, str_slot, trap};
use crate::wasm::encode::{CodeBuf, ValType};

const I32: ValType = ValType::I32;

/// Pushes the byte length of the `String` in `i64` local `h`, zero-extended to `i64`.
fn str_len64(c: &mut CodeBuf, h: u32) {
    str_slot(c, h);
    c.load_val(I32, slot::LEN);
    c.op(0xAD); // i64.extend_i32_u
}

// @sace-calls str_len64
/// Traps unless `0 <= len <= len(h)` and `0 <= start <= len(h) - len` for the view
/// `(h, start, len)` in `i64` locals (no `start + len` sum, so no overflow), then stores
/// `ptr(h) + start` into `i32` local `out`.
fn view_ptr(c: &mut CodeBuf, env: &HeapEnv, (h, start, len): (u32, u32, u32), out: u32) {
    for l in [len, start] {
        c.local_get(l);
        c.i64_const(0);
        c.op(0x53); // i64.lt_s
    }
    c.op(0x72);
    c.local_get(len);
    str_len64(c, h);
    c.op(0x55); // i64.gt_s
    c.op(0x72);
    c.local_get(start);
    str_len64(c, h);
    c.local_get(len);
    c.op(0x7D); // i64.sub: exact whenever `0 <= len <= len(h)` (else already trapping)
    c.op(0x55);
    c.op(0x72);
    trap(c, env);
    c.local_get(h);
    c.call_internal(STR_PTR);
    c.local_get(start);
    c.op(0xA7);
    c.op(0x6A);
    c.local_set(out);
}

// @sace-calls view_ptr
/// `strSliceEquals` (params 0..=2 view `a`, 3..=5 view `b`; locals 6 `pa`, 7 `pb`): unequal
/// lengths compare unequal without touching either string, like the JIT byte loop.
pub(super) fn view_eq_body(c: &mut CodeBuf, env: &HeapEnv) {
    c.local_get(2);
    c.local_get(5);
    c.op(0x52); // i64.ne
    c.if_void();
    c.i64_const(0);
    c.ret();
    c.end();
    c.local_get(2);
    c.op(0x50);
    c.if_void();
    c.i64_const(1);
    c.ret();
    c.end();
    view_ptr(c, env, (0, 1, 2), 6);
    view_ptr(c, env, (3, 4, 5), 7);
    c.local_get(6);
    c.local_get(7);
    c.local_get(2);
    c.op(0xA7);
    c.call_internal(HEAP_MEMEQ);
    c.op(0xAD);
}

//! Strict UTF-8 validation over linear memory (the `std::str::from_utf8` rules: no overlong
//! forms, no surrogates `U+D800..=U+DFFF`, nothing above `U+10FFFF`), for `bytesToString`.

use crate::wasm::heap::HeapEnv;
use crate::wasm::encode::{CodeBuf, ValType};

/// Locals of [`utf8_body`] after the params `0` `ptr` and `1` `len`.
const I: u32 = 2;

const B0: u32 = 3;
const N: u32 = 4;
const LO: u32 = 5;
const HI: u32 = 6;
const K: u32 = 7;

/// Pushes the byte at `ptr + local[i] + local[k]` (`k = None`: `+ off`).
fn byte_at(c: &mut CodeBuf, k: Option<u32>, off: u32) {
    c.local_get(0);
    c.local_get(I);
    c.op(0x6A);
    if let Some(k) = k {
        c.local_get(k);
        c.op(0x6A);
    }
    c.wasm_load_mem(ValType::I32, 1, off);
}

/// Returns `0` from the helper when the `i32` on top of the stack is non-zero.
fn fail_if(c: &mut CodeBuf) {
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
}

/// `local[dst] = if b0 == lead1 { v1 } else if b0 == lead2 { v2 } else { other }`.
fn pick(c: &mut CodeBuf, dst: u32, (lead1, v1): (i32, i32), (lead2, v2): (i32, i32), other: i32) {
    c.i32_const(v1);
    c.i32_const(v2);
    c.i32_const(other);
    c.local_get(B0);
    c.i32_const(lead2);
    c.op(0x46);
    c.op(0x1B); // select
    c.local_get(B0);
    c.i32_const(lead1);
    c.op(0x46);
    c.op(0x1B);
    c.local_set(dst);
}

// @sace-calls byte_at
// @sace-calls fail_if
// @sace-calls pick
/// `Utf8Ok` (params 0 `ptr`, 1 `len`): `1` when `ptr[..len]` is valid UTF-8, else `0`.
pub(super) fn utf8_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.block_void();
    c.loop_void();
    c.local_get(I);
    c.local_get(1);
    c.op(0x4F); // i32.ge_u
    c.br_if(1);
    byte_at(c, None, 0);
    c.local_set(B0);
    c.local_get(B0);
    c.i32_const(0x80);
    c.op(0x49); // i32.lt_u
    c.if_void();
    c.local_get(I);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(I);
    c.br(1);
    c.end();
    c.local_get(B0);
    c.i32_const(0xC2);
    c.op(0x49);
    c.local_get(B0);
    c.i32_const(0xF4);
    c.op(0x4B); // i32.gt_u
    c.op(0x72);
    fail_if(c);
    // `n` continuation bytes: 1 + (b0 >= 0xE0) + (b0 >= 0xF0).
    c.i32_const(1);
    for lead in [0xE0, 0xF0] {
        c.local_get(B0);
        c.i32_const(lead);
        c.op(0x4F);
        c.op(0x6A);
    }
    c.local_set(N);
    pick(c, LO, (0xE0, 0xA0), (0xF0, 0x90), 0x80);
    pick(c, HI, (0xED, 0x9F), (0xF4, 0x8F), 0xBF);
    c.local_get(I);
    c.local_get(N);
    c.op(0x6A);
    c.local_get(1);
    c.op(0x4F);
    fail_if(c);
    byte_at(c, None, 1);
    c.local_set(K);
    c.local_get(K);
    c.local_get(LO);
    c.op(0x49);
    c.local_get(K);
    c.local_get(HI);
    c.op(0x4B);
    c.op(0x72);
    fail_if(c);
    c.i32_const(2);
    c.local_set(K);
    c.block_void();
    c.loop_void();
    c.local_get(K);
    c.local_get(N);
    c.op(0x4B);
    c.br_if(1);
    byte_at(c, Some(K), 0);
    c.i32_const(0xC0);
    c.op(0x71); // i32.and
    c.i32_const(0x80);
    c.op(0x47);
    fail_if(c);
    c.local_get(K);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(K);
    c.br(0);
    c.end();
    c.end();
    c.local_get(I);
    c.local_get(N);
    c.op(0x6A);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(I);
    c.br(0);
    c.end();
    c.end();
    c.i32_const(1);
}

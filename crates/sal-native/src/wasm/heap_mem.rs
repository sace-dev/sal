//! Byte-level zero / copy / compare loops over linear memory (WebAssembly 1.0 MVP opcodes only,
//! no bulk-memory proposal), shared by the allocator and every container family.

use super::{HeapEnv, HeapHelperSpec};
use crate::wasm::encode::{CodeBuf, ValType};

/// `(ptr: i32, len: i32)`: zero `len` bytes.
pub(crate) const HEAP_ZERO: &str = "__sal_heap_zero";

/// `(dst: i32, src: i32, len: i32)`: overlap-safe byte copy (`memmove`).
pub(crate) const HEAP_MEMCOPY: &str = "__sal_heap_memcopy";

/// `(a: i32, b: i32, len: i32) -> i32`: `1` when the byte ranges are equal, else `0`.
pub(crate) const HEAP_MEMEQ: &str = "__sal_heap_memeq";

const I32: ValType = ValType::I32;

// @sace-calls zero_body
// @sace-calls memcopy_body
// @sace-calls memeq_body
/// The byte-loop family.
pub(crate) const MEM_HELPERS: &[HeapHelperSpec] = &[
    HeapHelperSpec { name: HEAP_ZERO, params: &[I32, I32], results: &[], locals: &[(1, I32)], build: zero_body },
    HeapHelperSpec { name: HEAP_MEMCOPY, params: &[I32, I32, I32], results: &[], locals: &[(1, I32)], build: memcopy_body },
    HeapHelperSpec { name: HEAP_MEMEQ, params: &[I32, I32, I32], results: &[I32], locals: &[(1, I32)], build: memeq_body },
];

/// `HeapZero` (params 0 `ptr`, 1 `len`; local 2 `end`).
fn zero_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.op(0x6A);
    c.local_set(2);
    c.block_void();
    c.loop_void();
    c.local_get(0);
    c.local_get(2);
    c.op(0x4F);
    c.br_if(1);
    c.local_get(0);
    c.i32_const(0);
    c.wasm_store_mem(I32, 1, 0);
    c.local_get(0);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(0);
    c.br(0);
    c.end();
    c.end();
}

/// Copies byte `[src + i]` to `[dst + i]` for the `i32` index in local `i`.
fn copy_byte(c: &mut CodeBuf, i: u32) {
    c.local_get(0);
    c.local_get(i);
    c.op(0x6A);
    c.local_get(1);
    c.local_get(i);
    c.op(0x6A);
    c.wasm_load_mem(I32, 1, 0);
    c.wasm_store_mem(I32, 1, 0);
}

// @sace-calls copy_byte
/// `HeapMemCopy` (params 0 `dst`, 1 `src`, 2 `len`; local 3 `i`): copies backwards when `dst`
/// lands inside `(src, src + len)`, forwards otherwise.
fn memcopy_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.local_get(0);
    c.local_get(1);
    c.op(0x4B); // i32.gt_u
    c.local_get(0);
    c.local_get(1);
    c.local_get(2);
    c.op(0x6A);
    c.op(0x49);
    c.op(0x71);
    c.if_void();
    c.block_void();
    c.loop_void();
    c.local_get(2);
    c.op(0x45);
    c.br_if(1);
    c.local_get(2);
    c.i32_const(1);
    c.op(0x6B);
    c.local_set(2);
    copy_byte(c, 2);
    c.br(0);
    c.end();
    c.end();
    c.else_();
    c.block_void();
    c.loop_void();
    c.local_get(3);
    c.local_get(2);
    c.op(0x4F);
    c.br_if(1);
    copy_byte(c, 3);
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(3);
    c.br(0);
    c.end();
    c.end();
    c.end();
}

/// `HeapMemEq` (params 0 `a`, 1 `b`, 2 `len`; local 3 `i`).
fn memeq_body(c: &mut CodeBuf, _env: &HeapEnv) {
    c.block_void();
    c.loop_void();
    c.local_get(3);
    c.local_get(2);
    c.op(0x4F);
    c.br_if(1);
    for base in [0, 1] {
        c.local_get(base);
        c.local_get(3);
        c.op(0x6A);
        c.wasm_load_mem(I32, 1, 0);
    }
    c.op(0x47);
    c.if_void();
    c.i32_const(0);
    c.ret();
    c.end();
    c.local_get(3);
    c.i32_const(1);
    c.op(0x6A);
    c.local_set(3);
    c.br(0);
    c.end();
    c.end();
    c.i32_const(1);
}

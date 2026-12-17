//! `String` and `StrSlice` lowering for WebAssembly 1.0 over the linear-memory heap
//! (`heap/heap_str.rs`): a `String` is an `i64` handle, a literal is interned from `rodata`
//! (or, in a module without `rodata`, built inline), `sal_rt_str_*` builtins reach their heap
//! helpers through `heap::rt_heap_helper`, and a `StrSlice` is the `SAL-MIR` view `{ handle, start, len }`
//! laid out exactly like the Cranelift JIT (no allocation, every bound checked).

use super::checked::trap_if_top;
use super::encode::ValType;
use super::heap::heap_str::{RT_STR_BYTE_AT, RT_STR_LEN, STR_ALLOC, STR_LIT, STR_PTR, STR_VIEW_EQ};
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::WasmScalar;
use super::WasmError;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, ViewOp};

/// Byte offsets of the `StrSlice` view words.
const HANDLE: u32 = 0;

const START: u32 = 8;
const LEN: u32 = 16;
const WORD: WasmScalar = WasmScalar::Int(IntWidth::Int64);

impl WasmEmitter<'_> {
    // @sace-calls str_lit
    /// Pushes the handle of string literal `text`: interned through its `rodata` cache word, or
    /// (with no `rodata`, e.g. in a `Secret` module) a fresh copy stored word by word.
    pub fn emit_str_lit(&mut self, text: &str) -> Result<WasmScalar, WasmError> {
        let bytes = text.as_bytes();
        let Ok(len) = i32::try_from(bytes.len()) else {
            return self.fail("string literal exceeds the WebAssembly address space");
        };
        if let Some(cache) = self.ctx.rodata.str_lit(bytes) {
            for v in [cache, cache.saturating_add(8)] {
                self.code.i32_const(v.cast_signed());
            }
            self.code.i32_const(len);
            self.code.call_internal(STR_LIT);
            return Ok(WORD);
        }
        let (h, ptr) = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I32));
        self.code.i32_const(len);
        self.code.call_internal(STR_ALLOC);
        self.code.local_set(h);
        self.code.local_get(h);
        self.code.call_internal(STR_PTR);
        self.code.local_set(ptr);
        let mut off = 0u32;
        for chunk in bytes.chunks(8) {
            if let Ok(word) = <[u8; 8]>::try_from(chunk) {
                self.code.local_get(ptr);
                self.code.i64_const(i64::from_le_bytes(word));
                self.code.store_val(ValType::I64, off);
            } else {
                for (k, b) in (off..).zip(chunk) {
                    self.code.local_get(ptr);
                    self.code.i32_const(i32::from(*b));
                    self.code.wasm_store_mem(ValType::I32, 1, k);
                }
            }
            off = off.saturating_add(8);
        }
        self.code.local_get(h);
        Ok(WORD)
    }

    /// Loads the three `StrSlice` words at `loc` into fresh `i64` locals.
    fn view_words(&mut self, loc: &MemLoc) -> [u32; 3] {
        [HANDLE, START, LEN].map(|word| {
            let local = self.fresh_local(ValType::I64);
            self.slice_word(loc, word);
            self.code.local_set(local);
            local
        })
    }

    /// Traps unless `0 <= lo`, `lo < hi` (`strict`) or `lo <= hi`, for `i64` locals.
    fn check_lt(&mut self, lo: u32, hi: u32, strict: bool) {
        self.code.local_get(lo);
        self.code.i64_const(0);
        self.code.op(0x53);
        self.code.local_get(lo);
        self.code.local_get(hi);
        self.code.op(if strict { 0x59 } else { 0x55 }); // i64.ge_s / i64.gt_s
        self.code.op(0x72);
        let exit = self.trap_exit();
        trap_if_top(&mut self.code, exit);
    }

    // @sace-calls view_words
    // @sace-calls check_lt
    /// `strSliceLength` / `strSliceByteAt` / `strSliceEquals`.
    pub fn emit_str_view_scalar(&mut self, op: ViewOp, args: &[MirExpr]) -> Result<WasmScalar, WasmError> {
        match (op, args) {
            (ViewOp::StrLength, [v]) => {
                let loc = self.agg_loc(v)?;
                let [_, _, len] = self.view_words(&loc);
                self.code.local_get(len);
                self.code.i64_const(0);
                self.code.op(0x53);
                let exit = self.trap_exit();
                trap_if_top(&mut self.code, exit);
                self.code.local_get(len);
                Ok(WORD)
            }
            (ViewOp::StrByteAt, [v, i]) => {
                let loc = self.agg_loc(v)?;
                let [h, start, len] = self.view_words(&loc);
                let idx = self.emit_index(i)?;
                self.check_lt(idx, len, true);
                self.code.local_get(h);
                self.code.local_get(start);
                self.code.local_get(idx);
                self.code.op(0x7C);
                self.code.call_internal(RT_STR_BYTE_AT);
                Ok(WORD)
            }
            (ViewOp::StrEquals, [a, b]) => {
                let (la, lb) = (self.agg_loc(a)?, self.agg_loc(b)?);
                let words: Vec<u32> = self.view_words(&la).into_iter().chain(self.view_words(&lb)).collect();
                for w in words {
                    self.code.local_get(w);
                }
                self.code.call_internal(STR_VIEW_EQ);
                Ok(WasmScalar::Bool)
            }
            _ => self.fail(format!("`StrSlice` operation `{op:?}` used as a scalar in WebAssembly 1.0")),
        }
    }

    // @sace-calls view_words
    // @sace-calls check_lt
    /// Writes `asStrSlice(text)` / `strSubSlice(view, lo, hi)` into `dst` (every word is read
    /// first, so `dst` may alias the source view).
    pub fn emit_str_view_into(&mut self, op: ViewOp, args: &[MirExpr], dst: &MemLoc) -> Result<(), WasmError> {
        let words = match (op, args) {
            (ViewOp::AsStrSlice, [text]) => {
                let (h, len) = (self.fresh_local(ValType::I64), self.fresh_local(ValType::I64));
                self.emit_scalar(text)?;
                self.code.local_set(h);
                self.code.local_get(h);
                self.code.call_internal(RT_STR_LEN);
                self.code.local_set(len);
                [Some(h), None, Some(len)]
            }
            (ViewOp::StrSubSlice, [v, lo, hi]) => {
                let loc = self.agg_loc(v)?;
                let [h, start, len] = self.view_words(&loc);
                let (lo, hi) = (self.emit_index(lo)?, self.emit_index(hi)?);
                self.check_lt(lo, hi, false);
                self.check_lt(hi, len, false);
                self.code.local_get(start);
                self.code.local_get(lo);
                self.code.op(0x7C);
                self.code.local_set(start);
                self.code.local_get(hi);
                self.code.local_get(lo);
                self.code.op(0x7D);
                self.code.local_set(len);
                [Some(h), Some(start), Some(len)]
            }
            _ => return self.fail(format!("`{op:?}` does not produce a `StrSlice` view")),
        };
        for (word, local) in [HANDLE, START, LEN].into_iter().zip(words) {
            let off = self.push_loc_base(dst, word);
            match local {
                Some(l) => self.code.local_get(l),
                None => self.code.i64_const(0),
            }
            self.code.store_val(ValType::I64, off);
        }
        Ok(())
    }
}

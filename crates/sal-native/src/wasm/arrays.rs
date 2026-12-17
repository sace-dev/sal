//! Fixed-size `Array<T, N>` in WebAssembly 1.0 linear memory: `N` contiguous element slots
//! (8 bytes per scalar, the `SAL-MIR` aggregate size otherwise) in the stack frame or behind
//! `edit` / record pointers, array literals, and bounds-checked `ArrayGet` / `ArraySet` (one
//! unsigned compare traps negative and too-large indices of type `Int`, `Int32` or `UInt32`).

use sal_mir::mir::{MirExpr, MirPlace, MirType};
use super::checked::trap_if_top;
use super::encode::ValType;
use super::layout::{is_mem, type_name};
use super::lower::{MemLoc, WasmEmitter};
use super::lower_ctrl::PlaceRef;
use super::numeric::{WasmScalar, wasm_val_type};
use super::WasmError;

/// Array literals with more identical literal / local slots than this (`[v; N]` lowers to one)
/// fill through one loop instead of `N` inline stores (`[0; 8000]` stays a few dozen bytes).
const WASM_UNROLL_MAX: usize = 8;

// @sace-calls uniform_fill_slot
/// The one literal or local every slot of `elems` repeats, if the literal is long enough to loop.
pub(super) fn wasm_uniform_slot(elems: &[MirExpr]) -> Option<&MirExpr> {
    crate::plan::uniform_fill_slot(elems, WASM_UNROLL_MAX + 1)
}

impl WasmEmitter<'_> {
    // @sace-calls store_value
    // @sace-calls wasm_uniform_slot
    // @sace-calls emit_array_fill
        // @sace-calls store_value
    // @sace-calls wasm_uniform_slot
    // @sace-calls emit_array_fill
    // @sace-calls copy_bytes
    /// Writes array literal `elems` (of array type `ty`) into `dst`.
    pub fn emit_array_lit(&mut self, elems: &[MirExpr], ty: &MirType, dst: &MemLoc) -> Result<(), WasmError> {
        let MirType::Array(elem, len) = ty else {
            return self.fail(format!("array literal typed `{}`", type_name(ty)));
        };
        if elems.len() != *len {
            return self.fail(format!("array literal has {} element(s), expected {len}", elems.len()));
        }
        let stride = self.mir.size_of(elem);
        if let Some(addr) = self.ctx.rodata.lookup(elems, ty) {
            let bytes = stride * u32::try_from(*len).unwrap_or(u32::MAX);
            self.copy_bytes(&MemLoc::Static(addr), dst, bytes);
            return Ok(());
        }
        if let Some(value) = wasm_uniform_slot(elems) {
            return self.emit_array_fill(elem, value, stride * u32::try_from(*len).unwrap_or(u32::MAX), dst);
        }
        for (idx, value) in (0u32..).zip(elems) {
            self.store_value(elem, value, &dst.add_offset(idx * stride))?;
        }
        Ok(())
    }

    // @sace-calls agg_loc
    // @sace-calls copy_bytes
    // @sace-calls wasm_store_scalar
    /// `[value; N]`: evaluates `value` once, then stores it into every `elem`-sized slot of the
    /// `bytes`-long array at `dst` with one counted loop.
    fn emit_array_fill(&mut self, elem: &MirType, value: &MirExpr, bytes: u32, dst: &MemLoc) -> Result<(), WasmError> {
        let stride = self.mir.size_of(elem);
        let (src, scalar) = if is_mem(elem) {
            (Some(self.agg_loc(value)?), None)
        } else {
            let scalar = self.emit_scalar(value)?;
            let tmp = self.fresh_local(wasm_val_type(scalar));
            self.code.local_set(tmp);
            (None, Some((scalar, tmp)))
        };
        let (at, end) = (self.fresh_local(ValType::I32), self.fresh_local(ValType::I32));
        self.push_mem_addr(dst);
        self.code.local_set(at);
        self.code.local_get(at);
        self.code.i32_const(bytes.cast_signed());
        self.code.op(0x6A);
        self.code.local_set(end);
        self.code.block_void();
        self.code.loop_void();
        self.code.local_get(at);
        self.code.local_get(end);
        self.code.op(0x4F); // i32.ge_u
        self.code.br_if(1);
        let slot = MemLoc::PtrLocal { idx: at, offset: 0 };
        match (&src, scalar) {
            (Some(src), _) => self.copy_bytes(src, &slot, stride),
            (None, Some((scalar, tmp))) => {
                self.code.local_get(at);
                self.code.local_get(tmp);
                self.wasm_store_scalar(scalar, 0);
            }
            (None, None) => {}
        }
        self.code.local_get(at);
        self.code.i32_const(stride.cast_signed());
        self.code.op(0x6A);
        self.code.local_set(at);
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    /// Evaluates an array / slice index into a fresh `i64` local (sign- or zero-extending
    /// 32-bit ones).
    pub(super) fn emit_index(&mut self, index: &MirExpr) -> Result<u32, WasmError> {
        let scalar = self.emit_scalar(index)?;
        match scalar {
            WasmScalar::Int(w) if wasm_val_type(scalar) == ValType::I32 => self.code.op(if w.is_signed() { 0xAC } else { 0xAD }),
            WasmScalar::Int(_) => {}
            _ => return self.fail(format!("array index must be an integer, got {scalar:?}")),
        }
        let idx = self.fresh_local(ValType::I64);
        self.code.local_set(idx);
        Ok(idx)
    }

    // @sace-calls trap_exit
    /// Traps unless `0 <= idx < len` (unsigned compare), then returns the element place.
    pub(super) fn checked_elem_loc(&mut self, base: &MemLoc, elem: &MirType, len: Option<usize>, idx: u32, proved: bool) -> MemLoc {
        let stride = self.mir.size_of(elem).cast_signed();
        if !proved {
            let exit = self.trap_exit();
            if let Some(len) = len {
                self.code.local_get(idx);
                self.code.i64_const(i64::try_from(len).unwrap_or(i64::MAX));
            } else {
                self.slice_word(base, 16);
                self.code.op(0x50); // i64.eqz
                self.code.op(0x45); // i32.eqz
                trap_if_top(&mut self.code, exit);
                self.slice_word(base, 8);
                self.code.i64_const(0);
                self.code.op(0x53); // i64.lt_s
                trap_if_top(&mut self.code, exit);
                self.code.local_get(idx);
                self.slice_word(base, 8);
            }
            self.code.op(0x5A);
            trap_if_top(&mut self.code, exit);
        }
        if len.is_some() {
            self.push_mem_addr(base);
        } else {
            self.slice_word(base, 0);
            self.code.op(0xA7);
        }
        self.code.local_get(idx);
        self.code.op(0xA7);
        self.code.i32_const(stride);
        self.code.op(0x6C);
        self.code.op(0x6A);
        let addr = self.fresh_local(ValType::I32);
        self.code.local_set(addr);
        MemLoc::PtrLocal { idx: addr, offset: 0 }
    }

    // @sace-calls agg_loc
    // @sace-calls emit_index
    // @sace-calls checked_elem_loc
    /// Bounds-checked location of `array[index]` (the array is read first, then the index).
    pub fn emit_array_get(&mut self, array: &MirExpr, index: &MirExpr, proved: bool) -> Result<MemLoc, WasmError> {
        let MirType::Array(elem, len) = &array.ty else {
            return self.fail(format!("`arrayGet` expects an Array, got `{}`", type_name(&array.ty)));
        };
        let base = self.agg_loc(array)?;
        let idx = self.emit_index(index)?;
        Ok(self.checked_elem_loc(&base, elem, Some(*len), idx, proved))
    }

    // @sace-calls place_ref
    // @sace-calls emit_index
    // @sace-calls checked_elem_loc
    // @sace-calls agg_into
    // @sace-calls wasm_store_scalar
    // @sace-calls elem_scrub
    // @sace-calls zero_bytes
    /// `arraySet(edit place, index, value)`: evaluates the index and value left to right, then
    /// bounds-checks and stores in place (through `edit` pointers and record fields too). A
    /// secret element (V2 App 3 B2) is staged in a pre-zeroed slot (`Slot::Revoked` never
    /// carries stale key bytes), the old slot is zeroed before the store, and the staged copy
    /// is zeroed after it.
    pub fn emit_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, proved: bool) -> Result<(), WasmError> {
        let (elem, len, base) = match self.place_ref(place)? {
            PlaceRef::Mem { ty: MirType::Array(elem, len), loc } => (elem, Some(len), loc),
            PlaceRef::Mem { ty: MirType::Slice(elem), loc } => (elem, None, loc),
            _ => return self.fail("expected an array or slice place"),
        };
        let idx = self.emit_index(index)?;
        if is_mem(&elem) {
            let secret = sal_mir::mir::secret_scrub::elem_scrub(self.mir, self.f, place).is_some();
            let (tmp, size) = (self.temp_slot(&elem)?, self.mir.size_of(&elem));
            if secret {
                self.zero_bytes(&tmp, size);
            }
            self.agg_into(value, &tmp)?;
            let loc = self.checked_elem_loc(&base, &elem, len, idx, proved);
            if secret {
                self.zero_bytes(&loc, size);
            }
            self.copy_bytes(&tmp, &loc, size);
            if secret {
                self.zero_bytes(&tmp, size);
            }
            return Ok(());
        }
        let scalar = self.emit_scalar(value)?;
        let tmp = self.fresh_local(wasm_val_type(scalar));
        self.code.local_set(tmp);
        let loc = self.checked_elem_loc(&base, &elem, len, idx, proved);
        let off = self.push_loc_base(&loc, 0);
        self.code.local_get(tmp);
        self.wasm_store_scalar(scalar, off);
        Ok(())
    }
}

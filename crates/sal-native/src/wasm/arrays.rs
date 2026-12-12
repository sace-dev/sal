//! Fixed-size `Array<T, N>` in WebAssembly 1.0 linear memory: `N` contiguous element slots
//! (8 bytes per scalar, the `SAL-MIR` aggregate size otherwise) in the stack frame or behind
//! `edit` / record pointers, array literals, and bounds-checked `ArrayGet` / `ArraySet` (one
//! unsigned compare traps negative and too-large indices of type `Int`, `Int32` or `UInt32`).

use super::checked::trap_if_top;
use super::encode::ValType;
use super::layout::{is_mem, type_name};
use super::lower::{MemLoc, WasmEmitter};
use super::lower_ctrl::PlaceRef;
use super::numeric::{WasmScalar, wasm_val_type};
use super::WasmError;
use sal_mir::mir::{MirExpr, MirPlace, MirType};

impl WasmEmitter<'_> {
    // @sace-calls store_value
    /// Writes array literal `elems` (of array type `ty`) into `dst`.
    pub fn emit_array_lit(&mut self, elems: &[MirExpr], ty: &MirType, dst: &MemLoc) -> Result<(), WasmError> {
        let MirType::Array(elem, len) = ty else {
            return self.fail(format!("array literal typed `{}`", type_name(ty)));
        };
        if elems.len() != *len {
            return self.fail(format!("array literal has {} element(s), expected {len}", elems.len()));
        }
        let stride = self.mir.size_of(elem);
        for (idx, value) in (0u32..).zip(elems) {
            self.store_value(elem, value, &dst.add_offset(idx * stride))?;
        }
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
    pub(super) fn checked_elem_loc(&mut self, base: &MemLoc, elem: &MirType, len: Option<usize>, idx: u32) -> MemLoc {
        let stride = self.mir.size_of(elem).cast_signed();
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
    pub fn emit_array_get(&mut self, array: &MirExpr, index: &MirExpr) -> Result<MemLoc, WasmError> {
        let MirType::Array(elem, len) = &array.ty else {
            return self.fail(format!("`arrayGet` expects an Array, got `{}`", type_name(&array.ty)));
        };
        let base = self.agg_loc(array)?;
        let idx = self.emit_index(index)?;
        Ok(self.checked_elem_loc(&base, elem, Some(*len), idx))
    }

    // @sace-calls place_ref
    // @sace-calls emit_index
    // @sace-calls checked_elem_loc
    // @sace-calls agg_into
    // @sace-calls wasm_store_scalar
    /// `arraySet(edit place, index, value)`: evaluates the index and value left to right, then
    /// bounds-checks and stores in place (through `edit` pointers and record fields too).
    pub fn emit_array_set(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr) -> Result<(), WasmError> {
        let (elem, len, base) = match self.place_ref(place)? {
            PlaceRef::Mem { ty: MirType::Array(elem, len), loc } => (elem, Some(len), loc),
            PlaceRef::Mem { ty: MirType::Slice(elem), loc } => (elem, None, loc),
            _ => return self.fail("expected an array or slice place"),
        };
        let idx = self.emit_index(index)?;
        if is_mem(&elem) {
            let tmp = self.temp_slot(&elem)?;
            self.agg_into(value, &tmp)?;
            let loc = self.checked_elem_loc(&base, &elem, len, idx);
            self.copy_bytes(&tmp, &loc, self.mir.size_of(&elem));
            return Ok(());
        }
        let scalar = self.emit_scalar(value)?;
        let tmp = self.fresh_local(wasm_val_type(scalar));
        self.code.local_set(tmp);
        let loc = self.checked_elem_loc(&base, &elem, len, idx);
        let off = self.push_loc_base(&loc, 0);
        self.code.local_get(tmp);
        self.wasm_store_scalar(scalar, off);
        Ok(())
    }
}

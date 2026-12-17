//! Value-semantic `SAL-MIR` aggregates in WebAssembly 1.0 linear memory (records, choices,
//! `Array<T, N>` and scalar `Slice<T>` views, laid out by `SAL-MIR` at natural scalar widths), and user /
//! extern calls: aggregates and `edit` places pass by `i32` address, aggregate results come back
//! through a caller-provided `sret` slot, extern `Bool`s use the `i32` C ABI, and `edit` scalar
//! locals round-trip through a frame slot.

use super::decimal::emit_check_arith_error;
use super::encode::ValType;
use super::layout::{RetShape, is_mem, type_name};
use super::lower::{MemLoc, WasmEmitter};
use super::lower_ctrl::PlaceRef;
use super::numeric::{WasmScalar, emit_narrow_mask, wasm_mem_bytes, wasm_val_type};
use super::WasmError;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirParam, MirType, ViewOp};
use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;

/// A scalar local passed as an `edit` argument through a frame slot: `(local, slot, scalar)`.
type Writeback = (u32, u32, WasmScalar);

impl WasmEmitter<'_> {
    // @sace-calls wasm_load_mem
    // @sace-calls wasm_load_sext
    // @sace-calls wasm_mem_bytes
    /// Loads a `scalar` from `base + off` in its in-memory width: `Int8` / `Int16` sign-extend
    /// (`i32.load8_s` / `i32.load16_s`), unsigned narrow integers zero-extend, and a `Bool`
    /// byte is canonicalized (`i64.ne 0`, `i64.extend_i32_u`): the host may store any byte for
    /// `true`.
    pub fn wasm_load_scalar(&mut self, scalar: WasmScalar, off: u32) {
        let bytes = wasm_mem_bytes(scalar);
        match scalar {
            WasmScalar::Int(IntWidth::Int8 | IntWidth::Int16) => self.code.wasm_load_sext(bytes, off),
            WasmScalar::Bool => {
                self.code.wasm_load_mem(wasm_val_type(scalar), bytes, off);
                self.code.i64_const(0);
                self.code.op(0x52);
                self.code.op(0xAD);
            }
            _ => self.code.wasm_load_mem(wasm_val_type(scalar), bytes, off),
        }
    }

    // @sace-calls wasm_store_mem
    // @sace-calls wasm_mem_bytes
    /// Stores a `scalar` to `base + off` in its in-memory width (a `Bool` is one byte).
    pub fn wasm_store_scalar(&mut self, scalar: WasmScalar, off: u32) {
        self.code.wasm_store_mem(wasm_val_type(scalar), wasm_mem_bytes(scalar), off);
    }

    /// Tag width in bytes of the choice type `ty` (8 for anything else).
    pub fn wasm_tag_bytes(&self, ty: &MirType) -> u32 {
        match ty {
            MirType::Choice(n) => self.mir.choices.get(n).map_or(8, |c| c.tag_repr().bytes()),
            _ => 8,
        }
    }

    // @sace-calls agg_into
    // @sace-calls wasm_store_scalar
    /// Stores `value` (of type `ty`) into the slot at `loc`.
    pub fn store_value(&mut self, ty: &MirType, value: &MirExpr, loc: &MemLoc) -> Result<(), WasmError> {
        if is_mem(ty) {
            return self.agg_into(value, loc);
        }
        let off = self.push_loc_base(loc, 0);
        let scalar = self.emit_scalar(value)?;
        self.wasm_store_scalar(scalar, off);
        Ok(())
    }

    // @sace-calls emit_array_get
        // @sace-calls emit_array_get
    /// Location of an aggregate value: its existing place (or static `rodata`) when it is one,
    /// else a fresh temporary.
    pub fn agg_loc(&mut self, e: &MirExpr) -> Result<MemLoc, WasmError> {
        match &e.kind {
            MirExprKind::Local(name) => match self.locals.get(name) {
                Some(super::lower::Binding::Mem { loc, .. }) => Ok(loc.clone()),
                _ => self.fail(format!("`{name}` is not an aggregate local")),
            },
            MirExprKind::Field { base, field } => {
                let loc = self.agg_loc(base)?;
                match self.mir.record_field(&base.ty, field) {
                    Some(f) => Ok(loc.add_offset(f.offset)),
                    None => self.fail(format!("record `{}` has no field `{field}`", type_name(&base.ty))),
                }
            }
            MirExprKind::ArrayGet { array, index } => self.emit_array_get(array, index, self.wasm_proved(e, sal_mir::fir::SiteKind::ArrayBounds)),
            MirExprKind::ArrayLit(elems) => {
                if let Some(addr) = self.ctx.rodata.lookup(elems, &e.ty) {
                    return Ok(MemLoc::Static(addr));
                }
                let tmp = self.temp_slot(&e.ty)?;
                self.agg_into(e, &tmp)?;
                Ok(tmp)
            }
            _ => {
                let tmp = self.temp_slot(&e.ty)?;
                self.agg_into(e, &tmp)?;
                Ok(tmp)
            }
        }
    }

    // @sace-calls store_value
    // @sace-calls emit_array_lit
    // @sace-calls emit_view_into
    // @sace-calls emit_str_view_into
    // @sace-calls reject_heap_value
    // @sace-calls zero_bytes
    // @sace-calls wasm_tag_bytes
    // @sace-calls wasm_store_mem
    /// Materializes aggregate expression `e` into the memory at `dst`.
    // @sace-calls wasm_wide_into
    // @sace-calls own_agg_into
    // @sace-calls words_plan
    // @sace-calls emit_words_into
    pub fn agg_into(&mut self, e: &MirExpr, dst: &MemLoc) -> Result<(), WasmError> {
        let mir = self.mir;
        match &e.kind {
            MirExprKind::Record { name, fields } => {
                for (fname, value) in fields {
                    let Some(f) = mir.records.get(name).and_then(|r| r.fields.iter().find(|f| f.name == *fname)) else {
                        return self.fail(format!("record `{name}` has no field `{fname}`"));
                    };
                    self.store_value(&f.ty, value, &dst.add_offset(f.offset))?;
                }
                Ok(())
            }
            MirExprKind::Variant { choice, tag, fields } => {
                let off = self.push_loc_base(dst, 0);
                self.code.i64_const(*tag);
                let tag_bytes = self.wasm_tag_bytes(&e.ty);
                self.code.wasm_store_mem(ValType::I64, tag_bytes, off);
                let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                for (fname, value) in fields {
                    let Some(f) = variant.and_then(|v| v.fields.iter().find(|f| f.name == *fname)) else {
                        return self.fail(format!("variant of `{choice}` has no field `{fname}`"));
                    };
                    self.store_value(&f.ty, value, &dst.add_offset(f.offset))?;
                }
                Ok(())
            }
            MirExprKind::ArrayLit(elems) => self.emit_array_lit(elems, &e.ty, dst),
            MirExprKind::Zero => {
                self.zero_bytes(dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Call { callee, args } => self.emit_call(callee, args, Some(dst)).map(drop),
            MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => {
                let src = self.agg_loc(e)?;
                self.copy_bytes(&src, dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Runtime { symbol, args, .. } if self.words_plan(symbol, args, &e.ty).is_some() => self.emit_words_into(symbol, args, &e.ty, dst),
            MirExprKind::Runtime { symbol, args, .. } if symbol.starts_with("sal_rt_list_") => self.emit_list_get_into(symbol, args, &e.ty, dst),
            MirExprKind::View { op: ViewOp::SliceGet, args } => {
                let [s, i] = args.as_slice() else { return self.fail("sliceGet expects two arguments") };
                if self.slice_get_may_be_list(&e.ty) {
                    return self.emit_list_view_get(s, i, &e.ty, Some(dst)).map(drop);
                }
                let base = self.agg_loc(s)?;
                let idx = self.emit_index(i)?;
                let src = self.checked_elem_loc(&base, &e.ty, None, idx, self.wasm_proved(e, sal_mir::fir::SiteKind::SliceBounds));
                self.copy_bytes(&src, dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::View { op: op @ (ViewOp::AsSlice | ViewOp::SubSlice), args } => self.emit_view_into(*op, args, dst, self.wasm_proved(e, sal_mir::fir::SiteKind::SliceBounds)),
            MirExprKind::View { op: op @ (ViewOp::AsStrSlice | ViewOp::StrSubSlice), args } => self.emit_str_view_into(*op, args, dst),
            MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_agg_into(e, dst),
            _ if matches!(e.ty, MirType::Int(IntWidth::Int128 | IntWidth::UInt128)) => super::wide::wasm_wide_into(self, e, dst),
            _ => {
                self.reject_heap_value(e)?;
                self.fail(format!("expression does not produce a WASM aggregate `{}`", type_name(&e.ty)))
            }
        }
    }

    // @sace-calls emit_hash_builtin
    // @sace-calls push_args
    // @sace-calls apply_writebacks
    // @sace-calls temp_slot
    // @sace-calls callee_ret
    // @sace-calls emit_narrow_mask
    // @sace-calls emit_check_arith_error
    /// Calls a SAL function or extern (`sret` receives an aggregate result, else a temporary);
    /// returns the scalar result, or `None` for `Unit` / aggregate results.
    pub fn emit_call(&mut self, callee: &str, args: &[MirArg], sret: Option<&MemLoc>) -> Result<Option<WasmScalar>, WasmError> {
        if let Some(scalar) = self.emit_hash_builtin(callee, args)? {
            return Ok(Some(scalar));
        }
        let ctx = self.ctx;
        let (params, ret, target) = if let Some(desc) = ctx.fns.get(callee) {
            (desc.params, &desc.ret, None)
        } else if let Some(desc) = ctx.externs.get(callee) {
            (desc.params, &desc.ret, Some(callee))
        } else {
            return self.fail(format!("unknown call target `{callee}`"));
        };
        if params.len() != args.len() {
            return self.fail(format!("arity mismatch calling `{callee}`"));
        }
        let writebacks = self.push_args(params, args, target.is_some())?;
        if *ret == RetShape::Sret {
            let dst = match sret {
                Some(dst) => dst.clone(),
                None => self.temp_slot(&self.callee_ret(callee))?,
            };
            self.push_mem_addr(&dst);
        }
        match (target, ctx.fns.get(callee)) {
            (None, Some(desc)) => self.code.call_defined(desc.idx),
            _ => self.call_rt(callee),
        }
        self.add_heap_live_allocations(callee);
        if target.is_some() && *ret == RetShape::Scalar(WasmScalar::Bool) {
            self.code.i32_const(0);
            self.code.op(0x47);
            self.code.op(0xAD);
        }
        // A host may return any bits: re-canonicalize narrow integers like every other producer.
        if let (Some(_), RetShape::Scalar(WasmScalar::Int(w))) = (target, ret)
            && w.bit_width() < 32
        {
            emit_narrow_mask(&mut self.code, *w);
        }
        // Runtime decimal externs report failures through the sticky arithmetic-error flag.
        if target.is_some_and(|s| s.starts_with("sal_rt_dec_")) {
            emit_check_arith_error(self);
        }
        self.apply_writebacks(&writebacks);
        Ok(match ret {
            RetShape::Scalar(scalar) => Some(*scalar),
            RetShape::Void | RetShape::Sret => None,
        })
    }

        fn callee_ret(&self, callee: &str) -> MirType {
        self.ctx
            .fns
            .get(callee)
            .map(|d| d.ret_ty.clone())
            .or_else(|| self.ctx.externs.get(callee).map(|d| d.ret_ty.clone()))
            .unwrap_or(MirType::Unit)
    }

    // @sace-calls place_ref
    // @sace-calls agg_loc
    // @sace-calls wasm_store_scalar
    /// Pushes every argument left to right; returns the scalar `edit` locals to write back.
    fn push_args(&mut self, params: &[MirParam], args: &[MirArg], extern_abi: bool) -> Result<Vec<Writeback>, WasmError> {
        let mut writebacks = Vec::new();
        for (arg, p) in args.iter().zip(params) {
            match arg {
                MirArg::Place(place) => match self.place_ref(place)? {
                    PlaceRef::Local { idx, scalar } => {
                        let slot = self.reserve_frame(8)?;
                        let off = self.push_loc_base(&MemLoc::Frame(slot), 0);
                        self.code.local_get(idx);
                        self.wasm_store_scalar(scalar, off);
                        self.push_mem_addr(&MemLoc::Frame(slot));
                        writebacks.push((idx, slot, scalar));
                    }
                    PlaceRef::Mem { loc, .. } => self.push_mem_addr(&loc),
                },
                MirArg::Value(e) if is_mem(&p.ty) => {
                    let loc = self.agg_loc(e)?;
                    self.push_mem_addr(&loc);
                }
                MirArg::Value(e) => {
                    let scalar = self.emit_scalar(e)?;
                    if extern_abi && scalar == WasmScalar::Bool && p.mode != ParamMode::Edit {
                        self.code.i64_const(0);
                        self.code.op(0x52);
                    }
                }
            }
        }
        Ok(writebacks)
    }

    // @sace-calls wasm_load_scalar
    /// Reloads scalar `edit` locals from the frame slots the callee wrote.
    fn apply_writebacks(&mut self, writebacks: &[Writeback]) {
        for &(local_idx, frame_off, scalar) in writebacks {
            let off = self.push_loc_base(&MemLoc::Frame(frame_off), 0);
            self.wasm_load_scalar(scalar, off);
            if let WasmScalar::Int(w) = scalar {
                emit_narrow_mask(&mut self.code, w);
            }
            self.code.local_set(local_idx);
        }
    }
}

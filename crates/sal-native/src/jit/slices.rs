//! Zero-allocation `Slice<T>` / `StrSlice` views in Cranelift IR (the `SAL-MIR` layout).
//!
//! A slice is three words `{base, len, list}`: over an inline array `list == 0` and `base` is
//! the address of element 0; over a `List` handle `base` is the first list index. A string
//! view is `{string handle, start, len}`. `subSlice` / `strSubSlice` trap unless
//! `0 <= start <= stop <= len`; element reads trap unless `0 <= i < len` (one unsigned compare
//! of the widened index), all with `TRAP_BOUNDS` like array bounds. A list-backed view of a
//! multi-word (`SAL-7` `InlineWords`) element uses the list's `*_words` length and reader.
//! A `SliceBounds` site certified by `--proofs` skips its index / range compare (never the
//! negative-length or list-backing guards of a possibly foreign view).

use super::JitError;
use super::lower::FnLowerer;
use sal_core::numeric::IntWidth;
use sal_mir::fir::SiteKind;
use sal_mir::lower_abi::words_op_plan;
use sal_mir::mir::{MirExpr, MirExprKind, MirType, TRAP_BOUNDS, ViewOp, module_slices_lists};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module as ClifModule;

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// The three words of the view at `addr`.
    fn view_words(&mut self, addr: Value) -> [Value; 3] {
        [self.load_word(addr, 0), self.load_word(addr, 8), self.load_word(addr, 16)]
    }

    fn store_view(&mut self, dst: Value, words: [Value; 3]) {
        for (off, w) in [0, 8, 16].into_iter().zip(words) {
            self.store(w, dst, off);
        }
    }

    /// Trap unless `0 <= start <= stop <= len` (when `proved`, keeps the `len < 0` foreign-view guard).
    fn check_range(&mut self, start: Value, stop: Value, len: Value, proved: bool) {
        if proved {
            let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, len, 0);
            self.trap_if(neg, TRAP_BOUNDS);
            return;
        }
        let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, start, 0);
        let rev = self.b.ins().icmp(IntCC::SignedGreaterThan, start, stop);
        let past = self.b.ins().icmp(IntCC::SignedGreaterThan, stop, len);
        let bad = self.b.ins().bor(neg, rev);
        let bad = self.b.ins().bor(bad, past);
        self.trap_if(bad, TRAP_BOUNDS);
    }

    /// View operand `s` (its address) and the widened index `i`, trapping unless `i` is below
    /// the view's length word `len_word`, or that word is negative (a malformed foreign view
    /// whose `len = -1` would pass every unsigned index compare).
    fn view_index(&mut self, s: &MirExpr, i: &MirExpr, len_word: i32, proved: bool) -> Result<(Value, Value), JitError> {
        let addr = self.agg_ptr(s)?;
        let raw = self.scalar(i)?;
        let idx = self.widen_i64(raw, &i.ty);
        let len = self.load_word(addr, len_word * 8);
        let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, len, 0);
        let oob = if proved {
            neg
        } else {
            let oob = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, idx, len);
            self.b.ins().bor(oob, neg)
        };
        self.trap_if(oob, TRAP_BOUNDS);
        Ok((addr, idx))
    }

    /// The pointer base word of an array-backed view.
    pub(super) fn view_base(&mut self, addr: Value) -> Value {
        let list = self.load_word(addr, 16);
        let bad = self.b.ins().icmp_imm_s(IntCC::NotEqual, list, 0);
        self.trap_if(bad, TRAP_BOUNDS);
        let w = self.load_word(addr, 0);
        if self.env.ptr_ty == types::I64 { w } else { self.b.ins().ireduce(self.env.ptr_ty, w) }
    }

    /// A pointer as one 64-bit view word.
    fn ptr_word(&mut self, p: Value) -> Value {
        if self.env.ptr_ty == types::I64 { p } else { self.b.ins().uextend(types::I64, p) }
    }

    // @sace-calls view_index
    // @sace-calls view_base
    // @sace-calls index_addr
    // @sace-calls module_slices_lists
    // @sace-calls clif_list_elem_slot
    // @sace-calls clif_proved
    /// Address of the checked `sliceGet` element: the array element itself, or a slot holding the
    /// list read of a list-backed view (through the `*_words` reader for a multi-word element).
    pub fn slice_elem_ptr(&mut self, e: &MirExpr) -> Result<Value, JitError> {
        let MirExprKind::View { op: ViewOp::SliceGet, args } = &e.kind else {
            return self.err("expected `sliceGet`");
        };
        let [s, i] = args.as_slice() else { return self.err("`sliceGet` expects 2 operands") };
        let (addr, idx) = self.view_index(s, i, 1, self.clif_proved(e, SiteKind::SliceBounds))?;
        let stride = self.mir().size_of(&e.ty);
        // Like LLVM, a module that never slices a `List` reads multi-word elements in place (a
        // foreign list-backed view traps), so its object needs no runtime list reader.
        let words = e.ty.is_aggregate() || e.ty.int_width().is_some_and(|w| w.bit_width() == 128);
        if words && !module_slices_lists(self.mir()) {
            let base = self.view_base(addr);
            return Ok(self.index_addr(base, idx, stride));
        }
        let list = self.load_word(addr, 16);
        let (arr_b, list_b, done) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        let out = self.b.append_block_param(done, self.env.ptr_ty);
        self.b.ins().brif(list, list_b, &[], arr_b, &[]);
        self.b.switch_to_block(arr_b);
        let base = self.view_base(addr);
        let elem = self.index_addr(base, idx, stride);
        self.b.ins().jump(done, &[elem.into()]);
        self.b.switch_to_block(list_b);
        let first = self.load_word(addr, 0);
        let at = self.b.ins().iadd(first, idx);
        let slot = self.clif_list_elem_slot(e, list, at)?;
        self.b.ins().jump(done, &[slot.into()]);
        self.b.switch_to_block(done);
        Ok(out)
    }

    // @sace-calls check_range
    // @sace-calls view_base
    // @sace-calls ptr_word
    /// `subSlice` of the view at `addr` into `dst`: range check, then the shifted base (bytes
    /// over an array, list indices over a list) with `len = stop - start` and the same list.
    fn sub_slice_into(&mut self, elem: &MirType, addr: Value, (start, stop): (Value, Value), dst: Value, proved: bool) {
        let (count, list) = (self.load_word(addr, 8), self.load_word(addr, 16));
        self.check_range(start, stop, count, proved);
        let len = self.b.ins().isub(stop, start);
        let first = self.load_word(addr, 0);
        let stride = i64::from(self.mir().size_of(elem));
        let bytes = self.b.ins().imul_imm_s(start, stride);
        let is_array = self.b.ins().icmp_imm_s(IntCC::Equal, list, 0);
        let step = self.b.ins().select(is_array, bytes, start);
        let from = self.b.ins().iadd(first, step);
        self.store_view(dst, [from, len, list]);
    }

    // @sace-calls view_words
    // @sace-calls store_view
    // @sace-calls check_range
    // @sace-calls sub_slice_into
    // @sace-calls slice_elem_ptr
    // @sace-calls words_op_plan
    // @sace-calls clif_proved
    /// Materialize a view-valued operation (or an aggregate slice element) into `dst`.
    pub fn view_agg_into(&mut self, e: &MirExpr, dst: Value) -> Result<(), JitError> {
        let MirExprKind::View { op, args } = &e.kind else { return self.err("expected a view operation") };
        let proved = self.clif_proved(e, SiteKind::SliceBounds);
        match (op, args.as_slice()) {
            (ViewOp::AsSlice, [src]) => {
                if let MirType::Array(_, len) = &src.ty {
                    let ptr = self.agg_ptr(src)?;
                    let base = self.ptr_word(ptr);
                    let count = self.b.ins().iconst(types::I64, i64::try_from(*len).unwrap_or(i64::MAX));
                    let zero = self.b.ins().iconst(types::I64, 0);
                    self.store_view(dst, [base, count, zero]);
                } else {
                    let list = self.scalar(src)?;
                    let len = words_op_plan(self.mir(), "sal_rt_list_len", &[&src.ty], &MirType::Int(IntWidth::Int64));
                    let count = self.rt(len.as_ref().map_or("sal_rt_list_len", |p| p.target.as_str()), &[list])?;
                    self.check_rt_error()?;
                    let zero = self.b.ins().iconst(types::I64, 0);
                    self.store_view(dst, [zero, count, list]);
                }
            }
            (ViewOp::StrSubSlice, [view, lo, hi]) => {
                let addr = self.agg_ptr(view)?;
                let (start, stop) = (self.scalar(lo)?, self.scalar(hi)?);
                let [w0, w1, w2] = self.view_words(addr);
                self.check_range(start, stop, w2, proved);
                let len = self.b.ins().isub(stop, start);
                let from = self.b.ins().iadd(w1, start);
                self.store_view(dst, [w0, from, len]);
            }
            (ViewOp::SubSlice, [view, lo, hi]) => {
                let MirType::Slice(elem) = &view.ty else { return self.err("`subSlice` of a non-slice") };
                let addr = self.agg_ptr(view)?;
                let (start, stop) = (self.scalar(lo)?, self.scalar(hi)?);
                self.sub_slice_into(elem, addr, (start, stop), dst, proved);
            }
            (ViewOp::AsStrSlice, [text]) => {
                let text = self.scalar(text)?;
                let count = self.rt("sal_rt_str_len", &[text])?;
                let zero = self.b.ins().iconst(types::I64, 0);
                self.store_view(dst, [text, zero, count]);
            }
            (ViewOp::SliceGet, _) => {
                let src = self.slice_elem_ptr(e)?;
                self.copy_bytes(src, dst, self.mir().size_of(&e.ty));
            }
            _ => return self.err(format!("view `{op:?}` does not produce {:?}", e.ty)),
        }
        Ok(())
    }

    // @sace-calls view_index
    // @sace-calls view_words
    // @sace-calls slice_elem_ptr
    // @sace-calls str_view_equals
    // @sace-calls clif_proved
    /// A scalar view operation: lengths, element / byte reads, and `strSliceEquals`.
    pub fn view_scalar(&mut self, e: &MirExpr) -> Result<Value, JitError> {
        let MirExprKind::View { op, args } = &e.kind else { return self.err("expected a view operation") };
        match (op, args.as_slice()) {
            (ViewOp::SliceLength | ViewOp::StrLength, [view]) => {
                let addr = self.agg_ptr(view)?;
                let len = self.load_word(addr, if *op == ViewOp::SliceLength { 8 } else { 16 });
                let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, len, 0);
                self.trap_if(neg, TRAP_BOUNDS);
                Ok(len)
            }
            (ViewOp::StrByteAt, [view, index]) => {
                let (addr, idx) = self.view_index(view, index, 2, self.clif_proved(e, SiteKind::SliceBounds))?;
                let [text, start, _] = self.view_words(addr);
                let at = self.b.ins().iadd(start, idx);
                let byte = self.rt("sal_rt_str_byte_at", &[text, at])?;
                self.check_rt_error()?;
                Ok(byte)
            }
            (ViewOp::SliceGet, _) => {
                let ptr = self.slice_elem_ptr(e)?;
                Ok(self.load(&e.ty, ptr))
            }
            (ViewOp::StrEquals, [lhs, rhs]) => self.str_view_equals(lhs, rhs),
            _ => self.err(format!("view `{op:?}` is not a scalar {:?}", e.ty)),
        }
    }

    // @sace-calls view_words
    /// `strSliceEquals(a, b)`: equal lengths, then a byte loop that stops at the first mismatch.
    fn str_view_equals(&mut self, lhs: &MirExpr, rhs: &MirExpr) -> Result<Value, JitError> {
        let (pa, pb) = (self.agg_ptr(lhs)?, self.agg_ptr(rhs)?);
        let [ha, sa, la] = self.view_words(pa);
        let [hb, sb, lb] = self.view_words(pb);
        let index = self.b.declare_var(types::I64);
        let zero = self.b.ins().iconst(types::I64, 0);
        self.b.def_var(index, zero);
        let (head, body, done) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        let result = self.b.append_block_param(done, types::I64);
        let (yes, no) = (self.b.ins().iconst(types::I64, 1), self.b.ins().iconst(types::I64, 0));
        let same = self.b.ins().icmp(IntCC::Equal, la, lb);
        self.b.ins().brif(same, head, &[], done, &[no.into()]);
        self.b.switch_to_block(head);
        let cur = self.b.use_var(index);
        let more = self.b.ins().icmp(IntCC::SignedLessThan, cur, la);
        self.b.ins().brif(more, body, &[], done, &[yes.into()]);
        self.b.switch_to_block(body);
        let (ka, kb) = (self.b.ins().iadd(sa, cur), self.b.ins().iadd(sb, cur));
        let byte_a = self.rt("sal_rt_str_byte_at", &[ha, ka])?;
        let byte_b = self.rt("sal_rt_str_byte_at", &[hb, kb])?;
        let next = self.b.ins().iadd_imm_s(cur, 1);
        self.b.def_var(index, next);
        let ne = self.b.ins().icmp(IntCC::NotEqual, byte_a, byte_b);
        self.b.ins().brif(ne, done, &[no.into()], head, &[]);
        self.b.switch_to_block(done);
        self.check_rt_error()?;
        Ok(result)
    }
}

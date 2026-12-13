//! Zero-allocation `Slice<T>` / `StrSlice` views in LLVM IR.
//!
//! A slice is three words `{base, len, list}`: over an inline array `list == 0` and `base` is
//! the address of element 0, stored and reloaded as a real `ptr` (elements are reached with
//! `getelementptr`, never an integer round-trip, so LLVM keeps the array's provenance through
//! `-O3` alias analysis); over a `List` handle `base` is the first list index. A string view is
//! `{string handle, start, len}`. `subSlice` / `strSubSlice` trap unless
//! `0 <= start <= stop <= len` (checked before the new length is computed); element reads trap
//! unless `0 <= i < len` (one unsigned compare of the widened index), all with `TRAP_OVERFLOW`
//! like array bounds.
//!
//! When no function of the module slices a `List` (`ModState::list_slices` is false), every
//! view the module builds is array-backed: `sliceGet` reads the element directly and a foreign
//! list-backed view (a C caller's `list != 0`) traps in place, so the object references neither
//! `sal_rt_list_get` nor `sal_rt_take_arith_error` and links without `libsal_rt.a`.

use super::LlvmError;
use super::func::FnEmitter;
use sal_mir::mir::{MirExpr, MirExprKind, MirType, SiteKind, TRAP_OVERFLOW, ViewOp};
use sal_core::numeric::IntWidth;

const I64: MirType = MirType::Int(IntWidth::Int64);

impl FnEmitter<'_> {
    /// The three words of the view at `addr`.
    pub(super) fn view_words(&mut self, addr: &str) -> [String; 3] {
        let second = self.gep(addr, 8);
        let third = self.gep(addr, 16);
        [self.load(&I64, addr), self.load(&I64, &second), self.load(&I64, &third)]
    }

    fn store_view(&mut self, dst: &str, words: [&str; 3]) {
        for (k, w) in (0u32..).zip(words) {
            let at = self.gep(dst, k * 8);
            self.store(&I64, w, &at);
        }
    }

    /// Trap unless `0 <= start <= stop <= len`.
    fn check_range(&mut self, addr: &str, start: &str, stop: &str, len: &str, proved: bool) {
        if proved {
            if !self.slices.get(addr).is_some_and(|s| s.validated) {
                let neg = self.assign(&format!("icmp slt i64 {len}, 0"));
                self.trap_if(&neg, TRAP_OVERFLOW);
            }
            return;
        }
        let neg = self.assign(&format!("icmp slt i64 {start}, 0"));
        let rev = self.assign(&format!("icmp sgt i64 {start}, {stop}"));
        let past = self.assign(&format!("icmp sgt i64 {stop}, {len}"));
        let bad = self.assign(&format!("or i1 {neg}, {rev}"));
        let bad = self.assign(&format!("or i1 {bad}, {past}"));
        self.trap_if(&bad, TRAP_OVERFLOW);
    }

    /// `true` when an enclosing `for i in 0..len(s)` proves `0 <= i < len(s)` for `sliceGet(s, i)`.
    fn view_index_proved(&self, s: &MirExpr, i: &MirExpr, len_word: u32) -> bool {
        let (MirExprKind::Local(view), MirExprKind::Local(index)) = (&s.kind, &i.kind) else { return false };
        self.view_bounds.iter().any(|(k, v, w)| k == index && v == view && *w == len_word)
    }

    /// Proofs concern the index, not the validity of a foreign view. Keep the
    /// signed length guard even when a certificate or enclosing loop proves the index.
    pub(super) fn check_view_index(&mut self, addr: &str, idx: &str, len_word: u32, proved: bool) {
        let len = self.slice_word(addr, len_word);
        if self.slices.get(addr).is_some_and(|s| s.validated) {
            if !proved {
                let oob = self.assign(&format!("icmp uge i64 {idx}, {len}"));
                self.trap_if(&oob, TRAP_OVERFLOW);
            }
            return;
        }
        let neg = self.assign(&format!("icmp slt i64 {len}, 0"));
        let bad = if proved {
            neg
        } else {
            let oob = self.assign(&format!("icmp uge i64 {idx}, {len}"));
            self.assign(&format!("or i1 {oob}, {neg}"))
        };
        self.trap_if(&bad, TRAP_OVERFLOW);
    }

    // @sace-calls check_view_index
    // @sace-calls view_index_proved
    fn view_index(&mut self, s: &MirExpr, i: &MirExpr, len_word: u32, proved: bool) -> Result<(String, String), LlvmError> {
        let addr = self.agg_ptr(s)?;
        let raw = self.scalar(i)?;
        let idx = self.widen_i64(&raw, &i.ty);
        self.check_view_index(&addr, &idx, len_word, proved || self.view_index_proved(s, i, len_word));
        Ok((addr, idx))
    }

    /// The `ptr` base word of the array-backed view at `addr`.
    pub(super) fn view_base_ptr(&mut self, addr: &str) -> String {
        if let Some(s) = self.slices.get(addr).filter(|s| s.validated) {
            return s.base.clone();
        }
        let list = self.slice_word(addr, 2);
        let listed = self.assign(&format!("icmp ne i64 {list}, 0"));
        self.trap_if(&listed, TRAP_OVERFLOW);
        if let Some(s) = self.slices.get(addr) { return s.base.clone(); }
        self.assign(&format!("load ptr, ptr {addr}, align 8"))
    }

    /// Address of array-backed slice element `idx` (`gep base, idx * stride`).
    pub(super) fn slice_elem_ptr(&mut self, addr: &str, idx: &str, elem: &MirType) -> String {
        let base = self.view_base_ptr(addr);
        if !self.slices.get(addr).is_some_and(|s| s.validated) {
            let null = self.assign(&format!("icmp eq ptr {base}, null"));
            self.trap_if(&null, TRAP_OVERFLOW);
        }
        let stride = self.mir.size_of(elem);
        if stride > 1 && !self.slices.get(addr).is_some_and(|s| s.validated) {
            let limit = i64::MAX.unsigned_abs() / u64::from(stride);
            let overflow = self.assign(&format!("icmp ugt i64 {idx}, {limit}"));
            self.trap_if(&overflow, TRAP_OVERFLOW);
        }
        let off = self.assign(&format!("mul nsw i64 {idx}, {stride}"));
        self.assign(&format!("getelementptr inbounds i8, ptr {base}, i64 {off}"))
    }

    // @sace-calls view_index
    // @sace-calls view_base_ptr
    // @sace-calls slice_elem_ptr
    /// Address of an aggregate `sliceGet` element (only array-backed slices hold aggregates).
    pub(super) fn slice_get_addr(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        let MirExprKind::View { op: ViewOp::SliceGet, args } = &e.kind else {
            return self.err("expected `sliceGet`");
        };
        let [s, i] = args.as_slice() else { return self.err("`sliceGet` expects 2 operands") };
        let (addr, idx) = self.view_index(s, i, 1, self.ll_proved(e, SiteKind::SliceBounds))?;
        Ok(self.slice_elem_ptr(&addr, &idx, &e.ty))
    }

    // @sace-calls gep
    // @sace-calls check_range
    // @sace-calls view_base_ptr
    /// `subSlice` of the view at `addr` into `dst`: range check, then the shifted base (`gep` over an
    /// array, index `add` over a list) with `len = stop - start` and the same list word.
    fn sub_slice_into(&mut self, elem: &MirType, addr: &str, (start, stop): (&str, &str), dst: &str, proved: bool) {
        let (n, list) = (self.slice_word(addr, 1), self.slice_word(addr, 2));
        self.check_range(addr, start, stop, &n, proved);
        let len = self.assign(&format!("sub nsw i64 {stop}, {start}"));
        let list_path = if self.st.list_slices {
            let array = self.assign(&format!("icmp eq i64 {list}, 0"));
            let (arr, other) = (self.label("sub_arr"), self.label("sub_list"));
            self.emit(&format!("br i1 {array}, label %{arr}, label %{other}"));
            self.start_block(&arr);
            Some(other)
        } else {
            let invalid = self.assign(&format!("icmp ne i64 {list}, 0"));
            self.trap_if(&invalid, TRAP_OVERFLOW);
            None
        };
        let base = self.view_base_ptr(addr);
        if !self.slices.get(addr).is_some_and(|s| s.validated) {
            let stride = self.mir.size_of(elem);
            if stride > 1 {
                let limit = i64::MAX.unsigned_abs() / u64::from(stride);
                let overflow = self.assign(&format!("icmp ugt i64 {start}, {limit}"));
                self.trap_if(&overflow, TRAP_OVERFLOW);
            }
            // Check the original descriptor before an offset can hide a null base.
            let nonempty = self.assign(&format!("icmp sgt i64 {n}, 0"));
            let null = self.assign(&format!("icmp eq ptr {base}, null"));
            let invalid = self.assign(&format!("and i1 {nonempty}, {null}"));
            self.trap_if(&invalid, TRAP_OVERFLOW);
        }
        let bytes = self.assign(&format!("mul nsw i64 {start}, {}", self.mir.size_of(elem)));
        let shifted = self.assign(&format!("getelementptr inbounds i8, ptr {base}, i64 {bytes}"));
        self.emit(&format!("store ptr {shifted}, ptr {dst}, align 8"));
        if let Some(list_l) = list_path {
            let done = self.label("sub_done");
            self.emit(&format!("br label %{done}"));
            self.start_block(&list_l);
            let first = self.slice_word(addr, 0);
            let from = self.assign(&format!("add i64 {first}, {start}"));
            self.store(&I64, &from, dst);
            self.emit(&format!("br label %{done}"));
            self.start_block(&done);
        }
        let (dst_len, dst_list) = (self.gep(dst, 8), self.gep(dst, 16));
        self.store(&I64, &len, &dst_len);
        self.store(&I64, &list, &dst_list);
    }

    // @sace-calls view_words
    // @sace-calls store_view
    // @sace-calls check_range
    // @sace-calls sub_slice_into
    // @sace-calls slice_get_addr
    /// Materialize a view-valued operation (or an aggregate slice element) into `dst`.
    pub(super) fn view_agg_into(&mut self, e: &MirExpr, dst: &str) -> Result<(), LlvmError> {
        let MirExprKind::View { op, args } = &e.kind else { return self.err("expected a view operation") };
        let proved = self.ll_proved(e, SiteKind::SliceBounds);
        match (op, args.as_slice()) {
            (ViewOp::AsSlice, [src]) => {
                if let MirType::Array(_, len) = &src.ty {
                    let p = self.agg_ptr(src)?;
                    self.emit(&format!("store ptr {p}, ptr {dst}, align 8"));
                    let (len_at, list_at) = (self.gep(dst, 8), self.gep(dst, 16));
                    self.store(&I64, &len.to_string(), &len_at);
                    self.store(&I64, "0", &list_at);
                } else {
                    let h = self.scalar(src)?;
                    let n = self.rt_call("i64", "sal_rt_list_len", &[("i64", h.clone())]);
                    self.store_view(dst, ["0", &n, &h]);
                }
            }
            (ViewOp::StrSubSlice, [s, a, b]) => {
                let addr = self.agg_ptr(s)?;
                let (start, stop) = (self.scalar(a)?, self.scalar(b)?);
                let [w0, w1, w2] = self.view_words(&addr);
                self.check_range(&addr, &start, &stop, &w2, proved);
                let len = self.assign(&format!("sub nsw i64 {stop}, {start}"));
                let from = if self.slices.get(&addr).is_some_and(|s| s.validated) {
                    self.assign(&format!("add nsw i64 {w1}, {start}"))
                } else {
                    super::checked::checked_integer_op(self, "llvm.sadd.with.overflow.i64", "i64", &w1, &start)
                };
                self.store_view(dst, [&w0, &from, &len]);
            }
            (ViewOp::SubSlice, [s, a, b]) => {
                let MirType::Slice(elem) = &s.ty else { return self.err("`subSlice` of a non-slice") };
                let addr = self.agg_ptr(s)?;
                let (start, stop) = (self.scalar(a)?, self.scalar(b)?);
                self.sub_slice_into(elem, &addr, (&start, &stop), dst, proved);
            }
            (ViewOp::AsStrSlice, [text]) => {
                let h = self.scalar(text)?;
                let n = self.rt_call("i64", "sal_rt_str_len", &[("i64", h.clone())]);
                self.store_view(dst, [&h, "0", &n]);
            }
            (ViewOp::SliceGet, _) => {
                let src = self.slice_get_addr(e)?;
                self.memcpy(dst, &src, &e.ty);
            }
            _ => return self.err(format!("view `{op:?}` does not produce {:?}", e.ty)),
        }
        Ok(())
    }

    // @sace-calls view_index
    // @sace-calls view_words
    // @sace-calls view_base_ptr
    // @sace-calls slice_elem_ptr
    // @sace-calls str_view_equals
    /// A scalar view operation: lengths, element / byte reads, and `strSliceEquals`.
    pub(super) fn view_scalar(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        let MirExprKind::View { op, args } = &e.kind else { return self.err("expected a view operation") };
        let proved = self.ll_proved(e, SiteKind::SliceBounds);
        match (op, args.as_slice()) {
            (ViewOp::SliceLength | ViewOp::StrLength, [s]) => {
                let addr = self.agg_ptr(s)?;
                let len = self.slice_word(&addr, if *op == ViewOp::SliceLength { 1 } else { 2 });
                if self.slices.get(&addr).is_some_and(|s| s.validated) { return Ok(len); }
                let neg = self.assign(&format!("icmp slt i64 {len}, 0"));
                self.trap_if(&neg, TRAP_OVERFLOW);
                Ok(len)
            }
            (ViewOp::StrByteAt, [v, i]) => {
                let (addr, idx) = self.view_index(v, i, 2, proved)?;
                let [h, start, _] = self.view_words(&addr);
                let k = if self.slices.get(&addr).is_some_and(|s| s.validated) {
                    self.assign(&format!("add nsw i64 {start}, {idx}"))
                } else {
                    super::checked::checked_integer_op(self, "llvm.sadd.with.overflow.i64", "i64", &start, &idx)
                };
                let byte = self.rt_call("i64", "sal_rt_str_byte_at", &[("i64", h), ("i64", k)]);
                self.check_rt_error();
                Ok(byte)
            }
            (ViewOp::SliceGet, [s, i]) if !self.st.list_slices || e.ty.int_width().is_some_and(|w| w.bit_width() == 128) => {
                let (addr, idx) = self.view_index(s, i, 1, proved)?;
                let p = self.slice_elem_ptr(&addr, &idx, &e.ty);
                Ok(self.load(&e.ty, &p))
            }
            (ViewOp::SliceGet, [s, i]) => {
                let (addr, idx) = self.view_index(s, i, 1, proved)?;
                let list = self.slice_word(&addr, 2);
                let slot = self.alloca(&e.ty);
                let array = self.assign(&format!("icmp eq i64 {list}, 0"));
                let (arr_l, list_l, done) = (self.label("slice_arr"), self.label("slice_list"), self.label("slice_done"));
                self.emit(&format!("br i1 {array}, label %{arr_l}, label %{list_l}"));
                self.start_block(&arr_l);
                let p = self.slice_elem_ptr(&addr, &idx, &e.ty);
                let v = self.load(&e.ty, &p);
                self.store(&e.ty, &v, &slot);
                self.emit(&format!("br label %{done}"));
                self.start_block(&list_l);
                let first = self.slice_word(&addr, 0);
                let k = self.assign(&format!("add nsw i64 {first}, {idx}"));
                let w = self.rt_call("i64", "sal_rt_list_get", &[("i64", list), ("i64", k)]);
                self.check_rt_error();
                let v = self.narrow_i64(&w, &e.ty);
                self.store(&e.ty, &v, &slot);
                self.emit(&format!("br label %{done}"));
                self.start_block(&done);
                Ok(self.load(&e.ty, &slot))
            }
            (ViewOp::StrEquals, [a, b]) => self.str_view_equals(a, b),
            _ => self.err(format!("view `{op:?}` is not a scalar {:?}", e.ty)),
        }
    }

    // @sace-calls view_words
    /// `strSliceEquals(a, b)`: equal lengths, then a byte loop that stops at the first mismatch.
    fn str_view_equals(&mut self, a: &MirExpr, b: &MirExpr) -> Result<String, LlvmError> {
        let (pa, pb) = (self.agg_ptr(a)?, self.agg_ptr(b)?);
        let [ha, sa, la] = self.view_words(&pa);
        let [hb, sb, lb] = self.view_words(&pb);
        let (result, index) = (self.alloca(&MirType::Bool), self.alloca(&I64));
        let same = self.assign(&format!("icmp eq i64 {la}, {lb}"));
        let flag = self.assign(&format!("zext i1 {same} to i64"));
        self.store(&MirType::Bool, &flag, &result);
        self.store(&I64, "0", &index);
        let (head, body, differ, done) = (self.label("streq_head"), self.label("streq_body"), self.label("streq_differ"), self.label("streq_done"));
        self.emit(&format!("br i1 {same}, label %{head}, label %{done}"));
        self.start_block(&head);
        let i = self.load(&I64, &index);
        let more = self.assign(&format!("icmp slt i64 {i}, {la}"));
        self.emit(&format!("br i1 {more}, label %{body}, label %{done}"));
        self.start_block(&body);
        let (ka, kb) = (self.assign(&format!("add nsw i64 {sa}, {i}")), self.assign(&format!("add nsw i64 {sb}, {i}")));
        let x = self.rt_call("i64", "sal_rt_str_byte_at", &[("i64", ha), ("i64", ka)]);
        let y = self.rt_call("i64", "sal_rt_str_byte_at", &[("i64", hb), ("i64", kb)]);
        let next = self.assign(&format!("add nsw i64 {i}, 1"));
        self.store(&I64, &next, &index);
        let ne = self.assign(&format!("icmp ne i64 {x}, {y}"));
        self.emit(&format!("br i1 {ne}, label %{differ}, label %{head}"));
        self.start_block(&differ);
        self.store(&MirType::Bool, "0", &result);
        self.emit(&format!("br label %{done}"));
        self.start_block(&done);
        self.check_rt_error();
        Ok(self.load(&MirType::Bool, &result))
    }
    /// SAL calls bypass the C guard; only wrapper-exclusive bodies inherit validation.
    /// Snapshot words without introducing a trap on paths that never access the slice.
    pub(super) fn cache_slice_params(&mut self, f: &sal_mir::mir::MirFunction, validated: bool) {
        use sal_mir::mir::MirStmt;
        use super::range::{Touch, range_visit_expr, range_visit_stmts};
        use std::collections::BTreeMap;

        // A loop access alone warrants a snapshot. Count descriptor operations, not
        // forwarding the parameter by address to another SAL function.
        fn count<'m>(body: &'m [MirStmt], weight: usize, uses: &mut BTreeMap<&'m str, usize>) {
            for stmt in body {
                let reads = if matches!(stmt, MirStmt::While { .. }) { 2 } else { weight };
                let mut read = |touch: Touch<'m>| {
                    if let Touch::Read(MirExpr { kind: MirExprKind::View { args, .. }, .. }) = touch
                        && let Some(MirExpr { kind: MirExprKind::Local(name), .. }) = args.first()
                    {
                        *uses.entry(name).or_default() += reads;
                    }
                };
                match stmt {
                    MirStmt::If { cond, then_body, else_body } => {
                        range_visit_expr(cond, &mut read);
                        count(then_body, weight, uses);
                        count(else_body, weight, uses);
                    }
                    MirStmt::Match { scrutinee, arms } => {
                        range_visit_expr(scrutinee, &mut read);
                        for arm in arms { count(&arm.body, weight, uses); }
                    }
                    MirStmt::While { cond, body } => {
                        range_visit_expr(cond, &mut read);
                        count(body, 2, uses);
                    }
                    MirStmt::ForRange { start, end, body, .. } => {
                        range_visit_expr(start, &mut read);
                        range_visit_expr(end, &mut read);
                        count(body, 2, uses);
                    }
                    _ => {
                        range_visit_stmts(std::slice::from_ref(stmt), &mut read);
                        if let MirStmt::ArraySet { place, .. } = stmt {
                            *uses.entry(&place.local).or_default() += weight;
                        }
                    }
                }
            }
        }

        let mut slices = f.params.iter().filter(|p| matches!(p.ty, MirType::Slice(_))).peekable();
        if slices.peek().is_none() { return; }
        let mut uses = BTreeMap::new();
        if !validated { count(&f.body, 1, &mut uses); }
        let written = super::range::assigned_locals(&f.body);
        for p in slices {
            if !validated && uses.get(p.name.as_str()).copied().unwrap_or_default() < 2 { continue; }
            if written.contains(&p.name) || self.rcx.is_escaped(&p.name) { continue; }
            let Some((addr, _)) = self.locals.get(&p.name).cloned() else { continue };
            let base = self.assign(&format!("load ptr, ptr {addr}, align 8"));
            let at = self.gep(&addr, 8);
            let len = if validated {
                self.assign(&format!("load i64, ptr {at}, align 8, !range !{{i64 0, i64 -9223372036854775808}}"))
            } else {
                self.load(&I64, &at)
            };
            let list = if validated {
                "0".to_owned()
            } else {
                let at = self.gep(&addr, 16);
                self.load(&I64, &at)
            };
            self.slices.insert(addr, SliceWords { base, len, list, validated });
        }
    }
    fn slice_word(&mut self, addr: &str, word: u32) -> String {
        if let Some(s) = self.slices.get(addr) {
            return match word {
                0 => self.assign(&format!("ptrtoint ptr {} to i64", s.base)),
                1 => s.len.clone(),
                _ => s.list.clone(),
            };
        }
        let at = self.gep(addr, word * 8);
        self.load(&I64, &at)
    }
}

pub(super) struct SliceWords {
    base: String,
    len: String,
    list: String,
    validated: bool,
}

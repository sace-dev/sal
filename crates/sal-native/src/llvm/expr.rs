//! LLVM IR expression emission: constants, loads, places, aggregates (by address),
//! user / extern calls (with `sret`), and `sal_rt_*` runtime builtins.

use super::func::FnEmitter;
use super::{LlvmError, by_pointer, callable_symbol, global, llvm_ty, ret_llvm, ret_sig_llvm, scalar_llvm, scalar_param_llvm};
use sal_mir::mir::{MirArg, MirChoice, MirExpr, MirExprKind, MirPlace, MirType, ScalarRepr, SiteKind, ViewOp};
use sal_mir::trap::TrapCode;

/// Integer constant text for `n` in the storage width of `ty` (two's-complement wrapped).
#[allow(clippy::cast_possible_truncation)]
pub(super) fn int_const(n: i128, ty: &MirType) -> String {
    match ty.scalar_repr() {
        Some(ScalarRepr::I8) => (n as i8).to_string(),
        Some(ScalarRepr::I16) => (n as i16).to_string(),
        Some(ScalarRepr::I32) => (n as i32).to_string(),
        Some(ScalarRepr::I128) => n.to_string(),
        _ => (n as i64).to_string(),
    }
}

/// Exact hexadecimal LLVM float constant (valid for `float` when `f` is an exact `f32`).
pub(super) fn float_const(f: f64) -> String {
    format!("0x{:016X}", f.to_bits())
}

pub(super) fn zero_const(ty: &MirType) -> &'static str {
    match ty.scalar_repr() {
        Some(ScalarRepr::F32 | ScalarRepr::F64) => "0.0",
        _ => "0",
    }
}

impl FnEmitter<'_> {
    // @sace-calls expr_range
    // @sace-calls fits
    // @sace-calls rotate
    // @sace-calls ll_pop_count
    // @sace-calls ll_float_math
    // @sace-calls array_get_addr
    // @sace-calls bytes_literal
    // @sace-calls own_scalar
    // @sace-calls view_scalar
    // @sace-calls ll_certified
    // @sace-calls words_runtime
    /// Emit a scalar expression and return its SSA operand (without the checks the proofs
    /// certify for this node, see [`super::proof_seam`]).
    pub // @sace-calls ll_wrapping
    fn scalar(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::Int(n) => Ok(int_const(*n, &e.ty)),
            MirExprKind::Float(f) => Ok(float_const(*f)),
            MirExprKind::Bool(b) => Ok(if *b { "1" } else { "0" }.to_string()),
            MirExprKind::Zero => Ok(zero_const(&e.ty).to_string()),
            MirExprKind::Str(s) => Ok(self.bytes_literal("sal_rt_str_from_utf8", s.as_bytes())),
            MirExprKind::DecLit(raw) => {
                let handle = match raw.parse::<i64>() {
                    Ok(v) => self.rt("sal_rt_dec_from_int", &[v.to_string()]),
                    Err(_) => self.bytes_literal("sal_rt_dec_from_str", raw.as_bytes()),
                };
                self.check_rt_error();
                Ok(handle)
            }
            MirExprKind::Local(name) => {
                let Some((addr, ty)) = self.locals.get(name).cloned() else {
                    return self.err(format!("unknown local `{name}`"));
                };
                if ty.is_aggregate() {
                    return self.err(format!("aggregate local `{name}` used as a scalar"));
                }
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Field { base, field } => {
                let addr = self.field_addr(base, field)?;
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Unary { op, operand } => self.unary(*op, operand, self.ll_certified(e, SiteKind::NegOverflow)),
            MirExprKind::Rotate { left, value, count } => self.rotate(*left, value, count, self.ll_certified(e, SiteKind::RotateCount)),
            MirExprKind::BitCount(kind, value) => self.ll_pop_count(*kind, value),
            MirExprKind::Wrapping { op, lhs, rhs } => super::bitwise::ll_wrapping(self, *op, lhs, rhs),
            MirExprKind::ArrayGet { array, index } => {
                let addr = self.array_get_addr(array, index, self.ll_certified(e, SiteKind::ArrayBounds))?;
                Ok(self.load(&e.ty, &addr))
            }
            MirExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, e),
            MirExprKind::Cast(inner) => {
                let fits = e.ty.int_width().zip(self.expr_range(inner)).is_some_and(|(dw, r)| r.fits(dw));
                let in_range = fits || self.ll_certified(e, SiteKind::CastOverflow);
                let v = self.scalar(inner)?;
                self.cast(&v, &inner.ty, &e.ty, in_range)
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, None),
            MirExprKind::Runtime { symbol, args, check_error } => {
                if let Some(v) = self.words_runtime(e, None)? {
                    return Ok(v);
                }
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    let v = self.scalar(a)?;
                    vals.push(self.widen_i64(&v, &a.ty));
                }
                let raw = self.rt(symbol, &vals);
                // A direct-ownership entry point (`*_unique` / `*_drop_direct`) traps on `rc != 1`.
                if *check_error || sal_mir::rt_manifest::rt_symbol(symbol).is_some_and(|s| s.group == sal_mir::rt_manifest::RtGroup::DirectOwn) {
                    self.check_rt_error();
                }
                Ok(self.narrow_i64(&raw, &e.ty))
            }
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_scalar(e),
            MirExprKind::FloatMath { op, args } => self.ll_float_math(*op, args, &e.ty),
            MirExprKind::View { .. } => self.view_scalar(e),
            MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_) => {
                self.err("aggregate constructor used as a scalar")
            }
        }
    }

    /// `i1` truth value of a scalar condition.
    pub fn cond_i1(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        let v = self.scalar(e)?;
        Ok(self.assign(&format!("icmp ne {} {v}, 0", llvm_ty(&e.ty))))
    }

    // @sace-calls rt
    // @sace-calls label
    // @sace-calls start_block
    // @sace-calls code
    /// Trap if the runtime's sticky error flag is set, with the exact [`TrapCode`] it recorded:
    /// one hot `icmp` + branch, then a cold dispatch to the `Bounds` / `Cast` trap (an index or
    /// conversion builtin) or else `Overflow` (arithmetic, stale handle, exhaustion).
    pub fn check_rt_error(&mut self) {
        let flag = self.rt("sal_rt_take_arith_error", &[]);
        let failed = self.assign(&format!("icmp ne i64 {flag}, 0"));
        let (dispatch, ok) = (self.label("rt_err"), self.label("ok"));
        self.emit(&format!("br i1 {failed}, label %{dispatch}, label %{ok}, !prof !0"));
        self.start_block(&dispatch);
        for trap in [TrapCode::Bounds, TrapCode::Cast] {
            let hit = self.assign(&format!("icmp eq i64 {flag}, {}", trap.code()));
            self.trap_if(&hit, trap.code());
        }
        self.trap_if("true", TrapCode::Overflow.code());
        self.emit(&format!("br label %{ok}"));
        self.start_block(&ok);
    }

    /// A scalar of type `ty` as one 64-bit runtime word: integers are sign- / zero-extended,
    /// floats are bit-cast (`Float32` through its zero-extended 32 bits).
    pub fn widen_i64(&mut self, v: &str, ty: &MirType) -> String {
        match ty {
            MirType::Int(w) if w.bit_width() < 64 => {
                let ext = if w.is_signed() { "sext" } else { "zext" };
                self.assign(&format!("{ext} {} {v} to i64", llvm_ty(ty)))
            }
            MirType::Float64 => self.assign(&format!("bitcast double {v} to i64")),
            MirType::Float32 => {
                let bits = self.assign(&format!("bitcast float {v} to i32"));
                self.assign(&format!("zext i32 {bits} to i64"))
            }
            _ => v.to_string(),
        }
    }

    /// A 64-bit runtime word as a scalar of type `ty` (the inverse of [`Self::widen_i64`]).
    pub fn narrow_i64(&mut self, v: &str, ty: &MirType) -> String {
        match ty.scalar_repr() {
            Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32) => {
                self.assign(&format!("trunc i64 {v} to {}", llvm_ty(ty)))
            }
            Some(ScalarRepr::F64) => self.assign(&format!("bitcast i64 {v} to double")),
            Some(ScalarRepr::F32) => {
                let bits = self.assign(&format!("trunc i64 {v} to i32"));
                self.assign(&format!("bitcast i32 {bits} to float"))
            }
            _ => v.to_string(),
        }
    }

    fn bytes_literal(&mut self, symbol: &str, bytes: &[u8]) -> String {
        let ptr = if bytes.is_empty() { "null".to_string() } else { self.st.string_const(bytes) };
        self.rt(symbol, &[ptr, bytes.len().to_string()])
    }

    pub fn gep(&mut self, base: &str, offset: u32) -> String {
        if offset == 0 {
            return base.to_string();
        }
        self.assign(&format!("getelementptr inbounds i8, ptr {base}, i64 {offset}"))
    }

    // @sace-calls ll_memcpy_bytes
    /// Copy one in-memory value of aggregate type `ty` (its exact size and alignment).
    pub fn memcpy(&mut self, dst: &str, src: &str, ty: &MirType) {
        self.copy_aggregate(dst, src, ty, false);
    }

    /// Only normalized locals and fresh temporaries can skip inactive-lane masking.
    // @sace-calls normalize_options
    // @sace-calls copy_register_fields
    pub(super) fn copy_aggregate(&mut self, dst: &str, src: &str, ty: &MirType, normalized: bool) {
        if self.copy_register_fields(dst, src, ty, normalized) {
            return;
        }
        let (size, align) = (self.mir.size_of(ty), self.mir.align_of(ty));
        self.ll_memcpy_bytes(dst, src, size, align);
        if !normalized && matches!(ty, MirType::Record(_)) {
            self.normalize_options(dst, ty);
        }
    }

    /// Copy `size` bytes between two `align`-aligned addresses.
    pub fn ll_memcpy_bytes(&mut self, dst: &str, src: &str, size: u32, align: u32) {
        self.st.declare("llvm.memcpy.p0.p0.i64", "void", "ptr, ptr, i64, i1");
        self.emit(&format!(
            "call void @\"llvm.memcpy.p0.p0.i64\"(ptr align {align} {dst}, ptr align {align} {src}, i64 {size}, i1 false)"
        ));
    }

    // @sace-calls scalar_llvm
    /// Tag storage class of the choice type `ty` (`i64` for anything else).
    fn ll_tag_repr(&self, ty: &MirType) -> ScalarRepr {
        match ty {
            MirType::Choice(n) => self.mir.choices.get(n).map_or(ScalarRepr::I64, MirChoice::tag_repr),
            _ => ScalarRepr::I64,
        }
    }

    // @sace-calls ll_tag_repr
    /// Load the tag of the choice of type `ty` at `addr`, zero-extended to `i64`.
    pub fn ll_load_tag(&mut self, ty: &MirType, addr: &str) -> String {
        let repr = self.ll_tag_repr(ty);
        let t = scalar_llvm(repr);
        let v = self.assign(&format!("load {t}, ptr {addr}, align {}", repr.bytes()));
        if repr == ScalarRepr::I64 { v } else { self.assign(&format!("zext {t} {v} to i64")) }
    }

    // @sace-calls ll_tag_repr
    /// Store variant tag `tag` into the choice of type `ty` at `addr` in its tag width.
    pub fn ll_store_tag(&mut self, ty: &MirType, tag: i64, addr: &str) {
        let repr = self.ll_tag_repr(ty);
        self.emit(&format!("store {} {tag}, ptr {addr}, align {}", scalar_llvm(repr), repr.bytes()));
    }

    /// Address and type of an assignable place.
    pub fn place_addr(&mut self, place: &MirPlace) -> Result<(String, MirType), LlvmError> {
        let Some((mut addr, mut ty)) = self.locals.get(&place.local).cloned() else {
            return self.err(format!("unknown place root `{}`", place.local));
        };
        let mir = self.mir;
        for field in &place.fields {
            let Some(f) = mir.record_field(&ty, field) else {
                return self.err(format!("unknown field `.{field}`"));
            };
            addr = self.gep(&addr, f.offset);
            ty = f.ty.clone();
        }
        Ok((addr, ty))
    }

    fn field_addr(&mut self, base: &MirExpr, field: &str) -> Result<String, LlvmError> {
        let ptr = self.agg_ptr(base)?;
        let Some(f) = self.mir.record_field(&base.ty, field) else {
            return self.err(format!("unknown field `.{field}`"));
        };
        let offset = f.offset;
        Ok(self.gep(&ptr, offset))
    }

    // @sace-calls array_get_addr
    // @sace-calls slice_get_addr
    // @sace-calls ll_certified
    /// Address of an aggregate value (an existing place when possible, else a fresh temporary).
    // @sace-calls cache_constructed
    pub fn agg_ptr(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        match &e.kind {
            MirExprKind::Local(name) => match self.locals.get(name) {
                Some((addr, _)) => Ok(addr.clone()),
                None => self.err(format!("unknown local `{name}`")),
            },
            MirExprKind::Field { base, field } => self.field_addr(base, field),
            MirExprKind::ArrayGet { array, index } => self.array_get_addr(array, index, self.ll_certified(e, SiteKind::ArrayBounds)),
            MirExprKind::View { op: ViewOp::SliceGet, .. } => self.slice_get_addr(e),
            // @sace-calls array_lit_ptr
            MirExprKind::ArrayLit(elems) => self.array_lit_ptr(elems, &e.ty),
            _ => {
                let tmp = self.alloca(&e.ty);
                self.agg_into(e, &tmp)?;
                self.cache_constructed(e, &tmp, None);
                Ok(tmp)
            }
        }
    }

    // @sace-calls array_lit_into
    // @sace-calls zero_into
    // @sace-calls own_agg_into
    // @sace-calls view_agg_into
    // @sace-calls ll_store_tag
    // @sace-calls words_runtime
    // @sace-calls ll_tag_repr
    /// Materialize aggregate expression `e` into the memory at `dst`.
    pub fn agg_into(&mut self, e: &MirExpr, dst: &str) -> Result<(), LlvmError> {
        let mir = self.mir;
        // @sace-calls materialize_option
        if self.materialize_option(e, dst)? { return Ok(()); }
        match &e.kind {
            MirExprKind::Record { name, fields } => {
                for (fname, value) in fields {
                    let Some(f) = mir.records.get(name).and_then(|r| r.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("record `{name}` has no field `{fname}`"));
                    };
                    let at = self.gep(dst, f.offset);
                    self.store_value(&f.ty, value, &at)?;
                }
                Ok(())
            }
            MirExprKind::Variant { choice, tag, fields } => {
                if mir.size_of(&e.ty) > self.ll_tag_repr(&e.ty).bytes() && sal_mir::mir::secret_scrub::type_holds_secret(mir, &e.ty) { self.zero_into(dst, &e.ty); } // short secret variants never copy dead stack (Neon C P1-1)
                self.ll_store_tag(&e.ty, *tag, dst);
                let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                for (fname, value) in fields {
                    let Some(f) = variant.and_then(|v| v.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("variant of `{choice}` has no field `{fname}`"));
                    };
                    let at = self.gep(dst, f.offset);
                    self.store_value(&f.ty, value, &at)?;
                }
                Ok(())
            }
            MirExprKind::Call { callee, args } => {
                self.call(callee, args, Some(dst))?;
                // SAL builds both sret and small SSA results via agg_into or selected
                // lanes. A foreign result, like a foreign parameter, has no invariant.
                if mir.extern_fn(callee).is_some() {
                    self.normalize_options(dst, &e.ty);
                }
                Ok(())
            }
            MirExprKind::ArrayLit(elems) => self.array_lit_into(elems, &e.ty, dst),
            MirExprKind::Zero => {
                self.zero_into(dst, &e.ty);
                Ok(())
            }
            MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => {
                let src = self.agg_ptr(e)?;
                self.copy_aggregate(dst, &src, &e.ty, self.normalized_option_local(e));
                Ok(())
            }
            MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => {
                self.own_agg_into(e, dst)?;
                // Unboxing transfers raw words, potentially from a nested aggregate.
                self.normalize_options(dst, &e.ty);
                Ok(())
            }
            MirExprKind::View { .. } => self.view_agg_into(e, dst),
            // `SAL-7`: an aggregate element / key read from a multi-word container slot.
            MirExprKind::Runtime { .. } if self.words_runtime(e, Some(dst))?.is_some() => Ok(()),
            _ => self.err(format!("expression does not produce aggregate {:?}", e.ty)),
        }
    }

    // @sace-calls callable_symbol
    // @sace-calls ll_store_small
    /// Call a SAL function or extern; aggregate results are written to `sret` (or a temporary),
    /// either by the callee or, for an `internal` small-aggregate helper, by storing each lane
    /// of its SSA result at its offset in the destination (see `small_ret`).
    // @sace-calls check_view_arg
    // @sace-calls ll_ffi_call
    // @sace-calls is_foreign_extern
    pub fn call(&mut self, callee: &str, args: &[MirArg], sret: Option<&str>) -> Result<String, LlvmError> {
        let mir = self.mir;
        let (params, ret, is_extern) = if let Some(f) = mir.function(callee) {
            (&f.params, &f.ret, false)
        } else if let Some(x) = mir.extern_fn(callee) {
            if sal_mir::mir::ffi_abi::is_foreign_extern(callee) {
                return self.ll_ffi_call(x, args, sret);
            }
            (&x.params, &x.ret, true)
        } else {
            return self.err(format!("call to unknown function `{callee}`"));
        };
        let mut vals = Vec::with_capacity(args.len() + 1);
        for (arg, p) in args.iter().zip(params) {
            let v = match arg {
                // Foreign code may mutate slice elements, never rebind SAL's descriptor.
                MirArg::Place(place) if is_extern && matches!(p.ty, MirType::Slice(_) | MirType::StrSlice) => {
                    let src = self.place_addr(place)?.0;
                    let copy = self.alloca(&p.ty);
                    self.memcpy(&copy, &src, &p.ty);
                    copy
                }
                MirArg::Value(e) if is_extern && matches!(p.ty, MirType::Slice(_) | MirType::StrSlice) => {
                    let src = self.agg_ptr(e)?;
                    let copy = self.alloca(&p.ty);
                    self.memcpy(&copy, &src, &p.ty);
                    copy
                }
                MirArg::Place(place) => self.place_addr(place)?.0,
                // @sace-calls internal_choice_arg
                // Every SAL-called export has a private body; only internal callees
                // rely on normalized value arguments. Never redirect an edit place.
                MirArg::Value(e) if matches!(p.ty, MirType::Choice(_) | MirType::Record(_))
                    && !is_extern && !self.st.slice_bodies.contains_key(callee) => self.internal_choice_arg(e)?,
                MirArg::Value(e) if p.ty.is_aggregate() => self.agg_ptr(e)?,
                MirArg::Value(e) => self.scalar(e)?,
            };
            if !is_extern && matches!(p.ty, MirType::Slice(_) | MirType::StrSlice) {
                self.check_view_arg(&v, &p.ty);
            }
            let ty = if by_pointer(p) { "ptr".to_string() } else { scalar_param_llvm(&p.ty) };
            vals.push(format!("{ty} {v}"));
        }
        let small = if is_extern { None } else { self.st.small_ret.get(callee).cloned() };
        let mut ret_dst = None;
        if ret.is_aggregate() {
            let dst = match sret {
                Some(d) => d.to_string(),
                None => self.alloca(ret),
            };
            if small.is_none() {
                vals.push(format!("ptr {dst}"));
            }
            ret_dst = Some(dst);
        }
        if let (Some(shape), Some(dst)) = (small, ret_dst) {
            let v = self.assign(&format!("call {} {}({})", shape.ty, global(&callable_symbol(callee, false)), vals.join(", ")));
            self.ll_store_small(&shape, &v, &dst, mir.size_of(ret), mir.align_of(ret));
            return Ok("0".to_string());
        }
        let rty = ret_llvm(ret, is_extern);
        let rsig = ret_sig_llvm(ret, is_extern);
        let symbol = self.st.slice_bodies.get(callee).cloned().unwrap_or_else(|| callable_symbol(callee, is_extern));
        let call = format!("call {rsig} {}({})", global(&symbol), vals.join(", "));
        let result = if rty == "void" {
            self.emit(&call);
            "0".to_string()
        } else if is_extern && *ret == MirType::Bool {
            // Foreign code may return any non-zero word for `true`: canonicalize to 0 / 1.
            let raw = self.assign(&call);
            let nz = self.assign(&format!("icmp ne i64 {raw}, 0"));
            self.assign(&format!("zext i1 {nz} to i64"))
        } else {
            self.assign(&call)
        };
        // A direct `extern` of a trapping runtime symbol (its `RT_MANIFEST` trap) is checked.
        if is_extern && sal_mir::rt_manifest::rt_symbol(sal_mir::mir::extern_symbol(callee)).is_some_and(|s| s.trap.is_some()) {
            self.check_rt_error();
        }
        Ok(result)
    }
}

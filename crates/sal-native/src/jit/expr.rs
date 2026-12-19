//! `SAL-MIR` expression lowering to Cranelift IR: constants, locals, field / element loads,
//! aggregates materialized by address, user / extern calls (with `sret`, `edit` places and
//! JIT error propagation), and `sal_rt_*` runtime builtins over 64-bit words.

use super::JitError;
use super::driver::{ClifTargetMode, scalar_type};
use super::lower::{Addr, FnLowerer, Local, PlaceRef};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirType, ScalarRepr, ViewOp};
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Type, Value, types};
use cranelift_frontend::Variable;
use cranelift_module::Module as ClifModule;

/// `n` as the masked immediate of an `iconst` of type `ty` (two's-complement wrapped).
#[must_use]
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss, clippy::cast_possible_wrap)]
pub(crate) fn int_imm(n: i128, ty: Type) -> i64 {
    match ty.bits() {
        8 => i64::from(n as u8),
        16 => i64::from(n as u16),
        32 => i64::from(n as u32),
        _ => n as i64,
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls call
    // @sace-calls zero_of
    // @sace-calls int_imm
    // @sace-calls dec_literal
    // @sace-calls bytes_literal
    // @sace-calls unary
    // @sace-calls binary
    // @sace-calls rotate
    // @sace-calls jit_pop_count
    // @sace-calls jit_float_math
    // @sace-calls cast
    // @sace-calls array_elem_ptr
    // @sace-calls own_scalar
    // @sace-calls view_scalar
    // @sace-calls runtime_call
    // @sace-calls wide_const
    // @sace-calls clif_words_runtime
    /// Lower a scalar expression to one SSA value of its exact Cranelift type (a check of `e`
    /// certified by `--proofs` is not emitted, see `super::proofs`).
    // @sace-calls jit_wrapping
    // @sace-calls clif_proved
    // @sace-calls enter_expr
    // @sace-calls leave_expr
    pub fn scalar(&mut self, e: &MirExpr) -> Result<Value, JitError> {
        let ty = scalar_type(&e.ty);
        let site = self.sites.enter_expr(e);
        let v = match &e.kind {
            MirExprKind::Int(n) if ty == types::I128 => Ok(self.wide_const(*n)),
            MirExprKind::Int(n) => Ok(self.b.ins().iconst(ty, int_imm(*n, ty))),
            #[allow(clippy::cast_possible_truncation)]
            MirExprKind::Float(f) if ty == types::F32 => Ok(self.b.ins().f32const(*f as f32)),
            MirExprKind::Float(f) => Ok(self.b.ins().f64const(*f)),
            MirExprKind::Bool(v) => Ok(self.b.ins().iconst(types::I64, i64::from(*v))),
            MirExprKind::Zero => Ok(self.zero_of(ty)),
            MirExprKind::Str(s) => self.bytes_literal("sal_rt_str_from_utf8", s.as_bytes()),
            MirExprKind::DecLit(raw) => self.dec_literal(raw),
            MirExprKind::Local(name) => match self.locals.get(name).cloned() {
                Some((_, lty)) if lty.is_aggregate() => self.err(format!("aggregate local `{name}` used as a scalar")),
                Some((Local::Var(var), _)) => Ok(self.b.use_var(var)),
                Some((Local::Mem(a), _)) => {
                    let addr = self.addr(a);
                    Ok(self.load(&e.ty, addr))
                }
                None => self.err(format!("unknown local `{name}`")),
            },
            MirExprKind::Field { base, field } => {
                let addr = self.field_addr(base, field)?;
                Ok(self.load(&e.ty, addr))
            }
            MirExprKind::Unary { op, operand } => self.unary(*op, operand, self.clif_proved(e, SiteKind::NegOverflow)),
            MirExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, e),
            MirExprKind::Rotate { left, value, count } => self.rotate(*left, value, count, self.clif_proved(e, SiteKind::RotateCount)),
            MirExprKind::BitCount(kind, value) => self.jit_pop_count(*kind, value),
            MirExprKind::Wrapping { op, lhs, rhs } => super::bits::jit_wrapping(self, *op, lhs, rhs),
            MirExprKind::ArrayGet { array, index } => {
                let addr = self.array_elem_ptr(array, index, self.clif_proved(e, SiteKind::ArrayBounds))?;
                Ok(self.load(&e.ty, addr))
            }
            MirExprKind::Cast(inner) => {
                let v = self.scalar(inner)?;
                self.cast(v, &inner.ty, &e.ty, self.clif_proved(e, SiteKind::CastOverflow))
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, None),
            MirExprKind::Runtime { symbol, args, check_error } => match self.clif_words_runtime(e, None)? {
                Some(v) => Ok(v),
                None => self.runtime_call(symbol, args, *check_error, &e.ty),
            },
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_scalar(e),
            MirExprKind::View { .. } => self.view_scalar(e),
            MirExprKind::FloatMath { op, args } => self.jit_float_math(*op, args, &e.ty),
            MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_) => {
                self.err("aggregate constructor used as a scalar")
            }
        };
        self.sites.leave_expr(site);
        v
    }

    // @sace-calls widen_i64
    // @sace-calls narrow_i64
    fn runtime_call(&mut self, symbol: &str, args: &[MirExpr], check_error: bool, ty: &MirType) -> Result<Value, JitError> {
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            let v = self.scalar(a)?;
            vals.push(self.widen_i64(v, &a.ty));
        }
        let raw = self.rt(symbol, &vals)?;
        // A direct-ownership entry point (`*_unique` / `*_drop_direct`) traps on `rc != 1`.
        if check_error || sal_mir::rt_manifest::rt_symbol(symbol).is_some_and(|s| s.group == sal_mir::rt_manifest::RtGroup::DirectOwn) {
            self.check_rt_error()?;
        }
        Ok(self.narrow_i64(raw, ty))
    }

    /// A scalar as one 64-bit runtime word: integers sign- / zero-extended, floats bit-cast
    /// (`Float32` through its zero-extended 32 bits).
    pub fn widen_i64(&mut self, v: Value, ty: &MirType) -> Value {
        match ty {
            MirType::Int(w) if w.bit_width() < 64 && w.is_signed() => self.b.ins().sextend(types::I64, v),
            MirType::Int(w) if w.bit_width() < 64 => self.b.ins().uextend(types::I64, v),
            MirType::Float64 => self.b.ins().bitcast(types::I64, MemFlagsData::new(), v),
            MirType::Float32 => {
                let bits = self.b.ins().bitcast(types::I32, MemFlagsData::new(), v);
                self.b.ins().uextend(types::I64, bits)
            }
            _ => v,
        }
    }

    /// A 64-bit runtime word as a scalar of type `ty` (the inverse of [`Self::widen_i64`]).
    pub fn narrow_i64(&mut self, v: Value, ty: &MirType) -> Value {
        match ty.scalar_repr() {
            Some(ScalarRepr::I8 | ScalarRepr::I16 | ScalarRepr::I32) => self.b.ins().ireduce(scalar_type(ty), v),
            Some(ScalarRepr::F64) => self.b.ins().bitcast(types::F64, MemFlagsData::new(), v),
            Some(ScalarRepr::F32) => {
                let bits = self.b.ins().ireduce(types::I32, v);
                self.b.ins().bitcast(types::F32, MemFlagsData::new(), bits)
            }
            _ => v,
        }
    }

    /// Address of record field `base.field`.
    pub fn field_addr(&mut self, base: &MirExpr, field: &str) -> Result<Value, JitError> {
        let ptr = self.agg_ptr(base)?;
        let Some(offset) = self.mir().record_field(&base.ty, field).map(|f| f.offset) else {
            return self.err(format!("unknown field `.{field}`"));
        };
        Ok(self.at(ptr, offset))
    }

    // @sace-calls field_addr
    // @sace-calls array_elem_ptr
    // @sace-calls slice_elem_ptr
    // @sace-calls clif_proved
    /// Address of an aggregate value (an existing place when possible, else a fresh temporary).
    pub fn agg_ptr(&mut self, e: &MirExpr) -> Result<Value, JitError> {
        match &e.kind {
            MirExprKind::Local(name) => match self.locals.get(name).cloned() {
                Some((Local::Mem(a), _)) => Ok(self.addr(a)),
                Some((Local::Var(_), _)) => self.err(format!("scalar local `{name}` used as an aggregate")),
                None => self.err(format!("unknown local `{name}`")),
            },
            MirExprKind::Field { base, field } => self.field_addr(base, field),
            MirExprKind::ArrayGet { array, index } => self.array_elem_ptr(array, index, self.clif_proved(e, SiteKind::ArrayBounds)),
            MirExprKind::View { op: ViewOp::SliceGet, .. } => self.slice_elem_ptr(e),
            _ => {
                let tmp = self.temp(&e.ty);
                self.write_agg(e, tmp)?;
                Ok(tmp)
            }
        }
    }

    // @sace-calls store_value
    // @sace-calls write_array_lit
    // @sace-calls zero_bytes
    // @sace-calls copy_bytes
    // @sace-calls own_agg_into
    // @sace-calls view_agg_into
    // @sace-calls clif_store_tag
    // @sace-calls clif_words_runtime
    /// Materialize aggregate expression `e` into the memory at `dst`.
    pub fn write_agg(&mut self, e: &MirExpr, dst: Value) -> Result<(), JitError> {
        let mir = self.mir();
        match &e.kind {
            MirExprKind::Record { name, fields } => {
                for (fname, value) in fields {
                    let Some(f) = mir.records.get(name).and_then(|r| r.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("record `{name}` has no field `{fname}`"));
                    };
                    let at = self.at(dst, f.offset);
                    self.store_value(&f.ty, value, at)?;
                }
                Ok(())
            }
            MirExprKind::Variant { choice, tag, fields } => {
                self.clif_store_tag(&e.ty, *tag, dst);
                let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                for (fname, value) in fields {
                    let Some(f) = variant.and_then(|v| v.fields.iter().find(|f| f.name == *fname)) else {
                        return self.err(format!("variant of `{choice}` has no field `{fname}`"));
                    };
                    let at = self.at(dst, f.offset);
                    self.store_value(&f.ty, value, at)?;
                }
                Ok(())
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, Some(dst)).map(drop),
            MirExprKind::ArrayLit(elems) => self.write_array_lit(elems, &e.ty, dst),
            MirExprKind::Zero => {
                self.zero_bytes(dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => {
                let src = self.agg_ptr(e)?;
                self.copy_bytes(src, dst, mir.size_of(&e.ty));
                Ok(())
            }
            MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => self.own_agg_into(e, dst),
            MirExprKind::View { .. } => self.view_agg_into(e, dst),
            // `SAL-7`: an aggregate element / key read from a multi-word container slot.
            MirExprKind::Runtime { .. } if self.clif_words_runtime(e, Some(dst))?.is_some() => Ok(()),
            _ => self.err(format!("expression does not produce aggregate {:?}", e.ty)),
        }
    }

    // @sace-calls place_ref
    // @sace-calls agg_ptr
    // @sace-calls check_rt_error
    // @sace-calls clif_store_scalar
    // @sace-calls clif_ffi_call
    // @sace-calls is_foreign_extern
    /// Call a SAL function or extern; aggregate results are written to `sret` (or a temporary).
    pub fn call(&mut self, callee: &str, args: &[MirArg], sret: Option<Value>) -> Result<Value, JitError> {
        let (params, ret, is_extern) = if let Some(&f) = self.env.callables.fns.get(callee) {
            (&f.params, &f.ret, false)
        } else if let Some(&x) = self.env.callables.externs.get(callee) {
            if sal_mir::mir::ffi_abi::is_foreign_extern(callee) {
                return self.clif_ffi_call(callee, x, args, sret);
            }
            (&x.params, &x.ret, true)
        } else {
            return self.err(format!("call to unknown function `{callee}`"));
        };
        let Some(&id) = self.env.func_ids.get(callee) else {
            return self.err(format!("function `{callee}` was not declared"));
        };
        let mut vals = Vec::with_capacity(args.len() + 1);
        let mut writebacks: Vec<(Variable, Value, MirType)> = Vec::new();
        for (arg, p) in args.iter().zip(params) {
            let v = match arg {
                MirArg::Place(place) => match self.place_ref(place)? {
                    (PlaceRef::Mem(addr), _) => addr,
                    (PlaceRef::Var(var), ty) => {
                        let slot = self.new_slot(&ty);
                        let addr = self.addr(Addr::Slot(slot));
                        let cur = self.b.use_var(var);
                        self.clif_store_scalar(&ty, cur, addr);
                        writebacks.push((var, addr, ty));
                        addr
                    }
                },
                MirArg::Value(e) if p.ty.is_aggregate() => self.agg_ptr(e)?,
                MirArg::Value(e) => self.scalar(e)?,
            };
            vals.push(v);
        }
        if ret.is_aggregate() {
            let dst = match sret {
                Some(d) => d,
                None => self.temp(ret),
            };
            vals.push(dst);
        }
        let fref = self.module.declare_func_in_func(id, self.b.func);
        let call = self.b.ins().call(fref, &vals);
        let result = self.b.inst_results(call).first().copied();
        // A direct `extern` of a trapping runtime symbol (its `RT_MANIFEST` trap) is checked in AOT.
        let trapping = sal_mir::rt_manifest::rt_symbol(sal_mir::mir::extern_symbol(callee)).is_some_and(|s| s.trap.is_some());
        if self.env.mode == ClifTargetMode::Jit || (is_extern && trapping) {
            self.check_rt_error()?;
        }
        // Foreign code may hand back any non-zero word for `true`: canonicalize to 0 / 1 like an
        // exported `Bool` parameter (`load` already canonicalizes an `edit Bool` writeback).
        // @sace-calls jit_canonical_bool
        for (var, addr, ty) in writebacks {
            let v = self.load(&ty, addr);
            self.b.def_var(var, v);
        }
        Ok(match result {
            Some(v) if is_extern && *ret == MirType::Bool => self.jit_canonical_bool(v),
            Some(v) => v,
            None => self.b.ins().iconst(types::I64, 0),
        })
    }
}

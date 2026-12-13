//! Checked `as` conversions in Cranelift IR for the JIT and AOT backends.
//!
//! Widening integer casts sign- / zero-extend; narrowing (and sign-changing) casts go through
//! `i64` and trap (`TRAP_CAST`) when the value is outside the target range. Float-to-integer
//! casts trap on NaN, infinities, and out-of-range values using the exact bounds below (shared
//! with the LLVM backend), then convert with a saturating instruction that can no longer
//! saturate. `Decimal128` conversions call the runtime and check its sticky error flag.

use super::JitError;
use super::driver::scalar_type;
use super::lower::FnLowerer;
use sal_mir::mir::{MirType, TRAP_CAST};
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::numeric::IntWidth;

/// `(lower-bound comparison, exclusive-ish lower bound, exclusive upper bound)` of a checked
/// `Float32` -> `dw` conversion: valid iff `v <cc> lo && v < hi`.
#[must_use]
pub fn float_to_int_bounds_f32(dw: IntWidth) -> (FloatCC, f32, f32) {
    match dw {
        IntWidth::Int8 => (FloatCC::GreaterThan, -129.0, 128.0),
        IntWidth::Int16 => (FloatCC::GreaterThan, -32_769.0, 32_768.0),
        IntWidth::Int32 => (FloatCC::GreaterThanOrEqual, -2_147_483_648.0, 2_147_483_648.0),
        IntWidth::Int64 => (FloatCC::GreaterThanOrEqual, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0),
        IntWidth::UInt8 => (FloatCC::GreaterThan, -1.0, 256.0),
        IntWidth::UInt16 => (FloatCC::GreaterThan, -1.0, 65_536.0),
        IntWidth::UInt32 => (FloatCC::GreaterThan, -1.0, 4_294_967_296.0),
        IntWidth::Int128 => (FloatCC::GreaterThanOrEqual, -2_f32.powi(127), 2_f32.powi(127)),
        IntWidth::UInt128 => (FloatCC::GreaterThan, -1.0, f32::INFINITY),
        IntWidth::UInt64 => (FloatCC::GreaterThan, -1.0, 18_446_744_073_709_551_616.0),
    }
}

/// [`float_to_int_bounds_f32`] for `Float64` sources.
#[must_use]
pub fn float_to_int_bounds_f64(dw: IntWidth) -> (FloatCC, f64, f64) {
    match dw {
        IntWidth::Int8 => (FloatCC::GreaterThan, -129.0, 128.0),
        IntWidth::Int16 => (FloatCC::GreaterThan, -32_769.0, 32_768.0),
        IntWidth::Int32 => (FloatCC::GreaterThan, -2_147_483_649.0, 2_147_483_648.0),
        IntWidth::Int64 => (FloatCC::GreaterThanOrEqual, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0),
        IntWidth::UInt8 => (FloatCC::GreaterThan, -1.0, 256.0),
        IntWidth::UInt16 => (FloatCC::GreaterThan, -1.0, 65_536.0),
        IntWidth::UInt32 => (FloatCC::GreaterThan, -1.0, 4_294_967_296.0),
        IntWidth::Int128 => (FloatCC::GreaterThanOrEqual, -2_f64.powi(127), 2_f64.powi(127)),
        IntWidth::UInt128 => (FloatCC::GreaterThan, -1.0, 2_f64.powi(128)),
        IntWidth::UInt64 => (FloatCC::GreaterThan, -1.0, 18_446_744_073_709_551_616.0),
    }
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls int_cast
    // @sace-calls float_to_int
    // @sace-calls int_to_float
    // @sace-calls dec_from_f64
    // @sace-calls dec_to_f64
    /// Checked conversion of `v` from `src` to `dst`.
    pub fn cast(&mut self, v: Value, src: &MirType, dst: &MirType) -> Result<Value, JitError> {
        Ok(match (src, dst) {
            _ if src == dst => v,
            (MirType::Int(sw), MirType::Int(dw)) => self.int_cast(v, *sw, *dw),
            (MirType::Int(sw), MirType::Float32 | MirType::Float64) => self.int_to_float(v, *sw, dst),
            (MirType::Float32 | MirType::Float64, MirType::Int(dw)) => self.float_to_int(v, src, *dw),
            (MirType::Float32, MirType::Float64) => self.b.ins().fpromote(types::F64, v),
            (MirType::Float64, MirType::Float32) => self.b.ins().fdemote(types::F32, v),
            (MirType::Bool, MirType::Int(_)) => self.narrow_i64(v, dst),
            (MirType::Int(_), MirType::Bool) => {
                let flag = self.is_nonzero(v);
                self.bool_of(flag)
            }
            (MirType::Int(sw), MirType::Decimal) => {
                let wide = self.widen_i64(v, src);
                let sym = if *sw == IntWidth::UInt64 { "sal_rt_dec_from_u64" } else { "sal_rt_dec_from_int" };
                let h = self.rt(sym, &[wide])?;
                self.check_rt_error()?;
                h
            }
            (MirType::Decimal, MirType::Int(dw)) => {
                let (sym, from) =
                    if dw.is_signed() { ("sal_rt_dec_to_int", IntWidth::Int64) } else { ("sal_rt_dec_to_u64", IntWidth::UInt64) };
                let raw = self.rt(sym, &[v])?;
                self.check_rt_error()?;
                self.int_cast(raw, from, *dw)
            }
            (MirType::Float32 | MirType::Float64, MirType::Decimal) => {
                let wide = if *src == MirType::Float32 { self.b.ins().fpromote(types::F64, v) } else { v };
                self.dec_from_f64(wide)?
            }
            (MirType::Decimal, MirType::Float32 | MirType::Float64) => {
                let d = self.dec_to_f64(v)?;
                if *dst == MirType::Float32 { self.b.ins().fdemote(types::F32, d) } else { d }
            }
            _ if src.same_layout(dst) => v,
            _ => return self.err(format!("unsupported cast from {src:?} to {dst:?}")),
        })
    }

    fn int_cast(&mut self, v: Value, sw: IntWidth, dw: IntWidth) -> Value {
        let dt = scalar_type(&MirType::Int(dw));
        if sw == dw || (sw.bit_width() == dw.bit_width() && IntWidth::can_widen(sw, dw)) {
            return v;
        }
        if IntWidth::can_widen(sw, dw) {
            return if sw.is_signed() { self.b.ins().sextend(dt, v) } else { self.b.ins().uextend(dt, v) };
        }
        if sw.bit_width() == 128 || dw.bit_width() == 128 {
            let wide = if sw.bit_width() == 128 { v } else { self.b.ins().sextend(types::I128, v) };
            let max = self.wide_const(dw.max_val());
            if sw.is_signed() {
                let min = self.wide_const(dw.min_val());
                let low = self.b.ins().icmp(IntCC::SignedLessThan, wide, min);
                self.trap_if(low, TRAP_CAST);
            }
            if dw != IntWidth::UInt128 {
                let cc = if sw.is_signed() { IntCC::SignedGreaterThan } else { IntCC::UnsignedGreaterThan };
                let high = self.b.ins().icmp(cc, wide, max);
                self.trap_if(high, TRAP_CAST);
            }
            return if dt == types::I128 { wide } else { self.b.ins().ireduce(dt, wide) };
        }
        let v64 = self.widen_i64(v, &MirType::Int(sw));
        #[allow(clippy::cast_possible_truncation)]
        let max = self.b.ins().iconst(types::I64, dw.max_val() as i64);
        let bad = match (sw.is_signed(), dw.is_signed()) {
            (true, true) => {
                #[allow(clippy::cast_possible_truncation)]
                let min = self.b.ins().iconst(types::I64, dw.min_val() as i64);
                let lo = self.b.ins().icmp(IntCC::SignedLessThan, v64, min);
                let hi = self.b.ins().icmp(IntCC::SignedGreaterThan, v64, max);
                self.b.ins().bor(lo, hi)
            }
            (false, _) => self.b.ins().icmp(IntCC::UnsignedGreaterThan, v64, max),
            (true, false) => {
                let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, v64, 0);
                if dw.max_val() < sw.max_val() {
                    let hi = self.b.ins().icmp(IntCC::SignedGreaterThan, v64, max);
                    self.b.ins().bor(neg, hi)
                } else {
                    neg
                }
            }
        };
        self.trap_if(bad, TRAP_CAST);
        if dw.bit_width() < 64 { self.b.ins().ireduce(dt, v64) } else { v64 }
    }

    fn int_to_float(&mut self, v: Value, sw: IntWidth, dst: &MirType) -> Value {
        let ft = scalar_type(dst);
        let wide = match (sw.bit_width() < 32, sw.is_signed()) {
            (false, _) => v,
            (true, true) => self.b.ins().sextend(types::I32, v),
            (true, false) => self.b.ins().uextend(types::I32, v),
        };
        if sw.is_signed() { self.b.ins().fcvt_from_sint(ft, wide) } else { self.b.ins().fcvt_from_uint(ft, wide) }
    }

    fn float_to_int(&mut self, v: Value, src: &MirType, dw: IntWidth) -> Value {
        let (cc, lo, hi) = if *src == MirType::Float32 {
            let (cc, lo, hi) = float_to_int_bounds_f32(dw);
            (cc, self.b.ins().f32const(lo), self.b.ins().f32const(hi))
        } else {
            let (cc, lo, hi) = float_to_int_bounds_f64(dw);
            (cc, self.b.ins().f64const(lo), self.b.ins().f64const(hi))
        };
        let lo_ok = self.b.ins().fcmp(cc, v, lo);
        let hi_ok = self.b.ins().fcmp(FloatCC::LessThan, v, hi);
        let ok = self.b.ins().band(lo_ok, hi_ok);
        let bad = self.b.ins().icmp_imm_s(IntCC::Equal, ok, 0);
        self.trap_if(bad, TRAP_CAST);
        let dt = scalar_type(&MirType::Int(dw));
        let conv = if dw.bit_width() < 32 { types::I32 } else { dt };
        let iv = if dw.is_signed() { self.b.ins().fcvt_to_sint_sat(conv, v) } else { self.b.ins().fcvt_to_uint_sat(conv, v) };
        if dw.bit_width() < 32 { self.b.ins().ireduce(dt, iv) } else { iv }
    }
}

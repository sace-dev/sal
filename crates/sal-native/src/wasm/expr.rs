//! `SAL-MIR` scalar expressions in WebAssembly 1.0: literals, locals and field loads, checked
//! unary / binary operators (integers, floats, `Decimal128` through host imports), checked
//! casts, short-circuit `and` / `or`, and `sal_rt_*` runtime builtins (the `Decimal128` subset
//! is imported from `"env"`, `String` ones run on the heap, other heap builtins fail closed).

use super::checked::{emit_checked_wasm_int_binop, emit_checked_wasm_int_neg};
use super::decimal::{emit_check_arith_error, emit_dec_binop, emit_dec_lit, emit_dec_neg, is_wasm_dec_symbol};
use super::encode::ValType;
use super::layout::{heap_note, type_name};
use super::lower::{Binding, WasmEmitter};
use super::numeric::{WasmScalar, emit_checked_wasm_cast, emit_float_binop, emit_narrow_mask, emit_zero_val, scalar_of, wasm_val_type};
use super::WasmError;
use sal_mir::mir::{MirExpr, MirExprKind, MirType};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

impl WasmEmitter<'_> {
    /// Maps a `&'static str` helper failure into this function's lowering error.
    pub fn lower_msg<T>(&self, res: Result<T, &'static str>) -> Result<T, WasmError> {
        res.or_else(|m| self.fail(m))
    }

    // @sace-calls emit_unary
    // @sace-calls emit_binary
    // @sace-calls emit_runtime
    // @sace-calls emit_str_lit
    // @sace-calls emit_local
    // @sace-calls emit_array_get
    // @sace-calls emit_rotate
    // @sace-calls emit_pop_count
    // @sace-calls emit_float_math
    // @sace-calls emit_view_scalar
    // @sace-calls emit_call
    // @sace-calls heap_fail
    // @sace-calls lower_msg
    // @sace-calls wasm_load_scalar
    /// Pushes the value of scalar expression `e` and returns its scalar class (literals are
    /// range-checked by `SAL-MIR`, so narrowing them to their storage width is exact).
    #[allow(clippy::cast_possible_truncation)]
    // @sace-calls emit_wrapping
    // @sace-calls wasm_wide_to_narrow
    // @sace-calls wasm_wide_popcount
    // @sace-calls own_scalar
    // @sace-calls wasm_proved
    pub fn emit_scalar(&mut self, e: &MirExpr) -> Result<WasmScalar, WasmError> {
        match &e.kind {
            MirExprKind::Runtime { symbol, args, check_error } => return self.emit_runtime(symbol, args, *check_error, &e.ty),
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => return self.own_scalar(e),
            MirExprKind::View { op, args } => return self.emit_view_scalar(*op, args, &e.ty, self.wasm_proved(e, sal_mir::fir::SiteKind::SliceBounds)),
            MirExprKind::Str(text) => return self.emit_str_lit(text),
            _ => {}
        }
        let Some(scalar) = scalar_of(&e.ty) else {
            return self.fail(format!("unsupported WASM value of type `{}`{}", type_name(&e.ty), heap_note(&e.ty)));
        };
        let vty = wasm_val_type(scalar);
        match &e.kind {
            MirExprKind::Int(n) if vty == ValType::I32 => self.code.i32_const(*n as i32),
            MirExprKind::Int(n) => self.code.i64_const(*n as i64),
            MirExprKind::Float(v) if scalar == WasmScalar::F32 => self.code.f32_const(*v as f32),
            MirExprKind::Float(v) => self.code.f64_const(*v),
            MirExprKind::Bool(b) => self.code.i64_const(i64::from(*b)),
            MirExprKind::Zero => emit_zero_val(&mut self.code, vty),
            MirExprKind::DecLit(raw) => emit_dec_lit(self, raw),
            MirExprKind::Local(name) => self.emit_local(name)?,
            MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => {
                let loc = match &e.kind {
                    MirExprKind::ArrayGet { array, index } => self.emit_array_get(array, index, self.wasm_proved(e, sal_mir::fir::SiteKind::ArrayBounds))?,
                    _ => self.agg_loc(e)?,
                };
                let off = self.push_loc_base(&loc, 0);
                self.wasm_load_scalar(scalar, off);
            }
            MirExprKind::Unary { op, operand } => return self.emit_unary(e, *op, operand),
            MirExprKind::Binary { op, lhs, rhs } => return self.emit_binary(e, *op, lhs, rhs),
            MirExprKind::Cast(inner) if matches!(inner.ty, MirType::Int(sal_core::numeric::IntWidth::Int128 | sal_core::numeric::IntWidth::UInt128)) => {
                return super::wide::wasm_wide_to_narrow(self, inner, scalar);
            }
            MirExprKind::Cast(inner) => {
                let src = self.emit_scalar(inner)?;
                emit_checked_wasm_cast(self, src, scalar, self.wasm_proved(e, sal_mir::fir::SiteKind::CastOverflow));
            }
            MirExprKind::Rotate { left, value, count } => return self.emit_rotate(*left, value, count, self.wasm_proved(e, sal_mir::fir::SiteKind::RotateCount)),
            MirExprKind::BitCount(kind, value) if matches!(value.ty, MirType::Int(sal_core::numeric::IntWidth::Int128 | sal_core::numeric::IntWidth::UInt128)) => {
                return super::wide::wasm_wide_popcount(self, *kind, value);
            }
            MirExprKind::BitCount(kind, value) => return self.emit_pop_count(*kind, value),
            MirExprKind::FloatMath { op, args } => return self.emit_float_math(*op, args, scalar),
            MirExprKind::Wrapping { op, lhs, rhs } => return super::bits::emit_wrapping(self, *op, lhs, rhs),
            MirExprKind::Call { callee, args } => {
                if self.emit_call(callee, args, None)?.is_none() {
                    self.code.i64_const(0);
                }
            }
            _ => return self.fail(format!("aggregate expression of type `{}` used as a scalar", type_name(&e.ty))),
        }
        Ok(scalar)
    }

    // @sace-calls wasm_load_scalar
    fn emit_local(&mut self, name: &str) -> Result<(), WasmError> {
        match self.locals.get(name).cloned() {
            Some(Binding::Scalar { idx, .. }) => self.code.local_get(idx),
            Some(Binding::EditScalar { addr_local, scalar }) => {
                self.code.local_get(addr_local);
                self.wasm_load_scalar(scalar, 0);
                if let WasmScalar::Int(w) = scalar {
                    emit_narrow_mask(&mut self.code, w);
                }
            }
            Some(Binding::Mem { .. }) => return self.fail(format!("aggregate `{name}` used as a scalar")),
            None => return self.fail(format!("unknown local `{name}`")),
        }
        Ok(())
    }

    // @sace-calls emit_bit_not
    fn emit_unary(&mut self, e: &MirExpr, op: UnaryOp, operand: &MirExpr) -> Result<WasmScalar, WasmError> {
        if op == UnaryOp::BitNot {
            return self.emit_bit_not(operand);
        }
        let scalar = self.emit_scalar(operand)?;
        match (op, scalar) {
            (UnaryOp::Neg, WasmScalar::Decimal) => {
                emit_dec_neg(self);
                Ok(WasmScalar::Decimal)
            }
            (UnaryOp::Neg, WasmScalar::Int(w)) => {
                let no_ovf = self.wasm_proved(e, sal_mir::fir::SiteKind::NegOverflow);
                let res = emit_checked_wasm_int_neg(self, w, no_ovf);
                self.lower_msg(res)
            }
            (UnaryOp::Neg, WasmScalar::F32) => {
                self.code.op(0x8C);
                Ok(WasmScalar::F32)
            }
            (UnaryOp::Neg, WasmScalar::F64) => {
                self.code.op(0x9A);
                Ok(WasmScalar::F64)
            }
            (UnaryOp::Not, WasmScalar::Bool | WasmScalar::Int(_)) => {
                self.code.op(if wasm_val_type(scalar) == ValType::I32 { 0x45 } else { 0x50 });
                self.code.op(0xAD);
                Ok(WasmScalar::Bool)
            }
            _ => self.fail("unsupported unary operand type in WASM"),
        }
    }

    // @sace-calls emit_bitwise_op
    // @sace-calls emit_logical
    // @sace-calls wasm_wide_cmp
    // @sace-calls int32_binop_provably_safe
    fn emit_binary(&mut self, e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<WasmScalar, WasmError> {
        use sal_mir::fir::SiteKind;
        if matches!(lhs.ty, MirType::Int(sal_core::numeric::IntWidth::Int128 | sal_core::numeric::IntWidth::UInt128)) {
            return super::wide::wasm_wide_cmp(self, op, lhs, rhs);
        }
        if op.is_bitwise() {
            return self.emit_bitwise_op(op, lhs, rhs, self.wasm_proved(e, SiteKind::ShiftCount));
        }
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.emit_logical(op == BinOp::And, lhs, rhs);
        }
        let lt = self.emit_scalar(lhs)?;
        let rt = self.emit_scalar(rhs)?;
        if wasm_val_type(lt) != wasm_val_type(rt) {
            return self.fail(format!("mismatched operand types for `{op}`"));
        }
        let no_ovf = match op {
            BinOp::Add => self.wasm_proved(e, SiteKind::AddOverflow),
            BinOp::Sub => self.wasm_proved(e, SiteKind::SubOverflow),
            BinOp::Mul => self.wasm_proved(e, SiteKind::MulOverflow),
            BinOp::Div => self.wasm_proved(e, SiteKind::DivOverflow),
            BinOp::Rem => self.wasm_proved(e, SiteKind::RemOverflow),
            _ => false,
        };
        let no_zero = match op {
            BinOp::Div => self.wasm_proved(e, SiteKind::DivZero),
            BinOp::Rem => self.wasm_proved(e, SiteKind::RemZero),
            _ => false,
        };
        let res = match lt {
            WasmScalar::Decimal => emit_dec_binop(self, op),
            WasmScalar::Int(IntWidth::Int32)
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                    && (no_ovf || super::range::int32_binop_provably_safe(op, lhs, rhs)) =>
            {
                self.code.op(match op {
                    BinOp::Add => 0x6A,
                    BinOp::Sub => 0x6B,
                    _ => 0x6C,
                });
                Ok(WasmScalar::Int(IntWidth::Int32))
            }
            WasmScalar::Int(w) => emit_checked_wasm_int_binop(self, op, w, no_ovf, no_zero),
            WasmScalar::Bool => emit_checked_wasm_int_binop(self, op, IntWidth::Int64, false, false),
            WasmScalar::F32 => emit_float_binop(&mut self.code, op, true),
            WasmScalar::F64 => emit_float_binop(&mut self.code, op, false),
        };
        self.lower_msg(res)
    }

    // @sace-calls emit_cond
    /// Short-circuit `and` / `or`: the right operand runs only when it decides the result.
    fn emit_logical(&mut self, is_and: bool, lhs: &MirExpr, rhs: &MirExpr) -> Result<WasmScalar, WasmError> {
        self.emit_cond(lhs)?;
        self.code.if_i64();
        if is_and {
            self.emit_cond(rhs)?;
            self.code.op(0xAD);
            self.code.else_();
            self.code.i64_const(0);
        } else {
            self.code.i64_const(1);
            self.code.else_();
            self.emit_cond(rhs)?;
            self.code.op(0xAD);
        }
        self.code.end();
        Ok(WasmScalar::Bool)
    }

    // @sace-calls heap_fail
    // @sace-calls widen_word
    // @sace-calls narrow_word
    // @sace-calls rt_heap_helper
    // @sace-calls emit_words_scalar
    /// `sal_rt_*` builtin: a heap family's builtin calls its in-module heap helper, the `Decimal128`
    /// set is imported from `"env"`, and every other heap-runtime builtin fails closed.
    fn emit_runtime(&mut self, symbol: &str, args: &[MirExpr], check_error: bool, ty: &MirType) -> Result<WasmScalar, WasmError> {
        if let Some(scalar) = self.emit_words_scalar(symbol, args, ty)? {
            return Ok(scalar);
        }
        if let Some(scalar) = self.emit_list_runtime(symbol, args, ty)? {
            return Ok(scalar);
        }
        let heap = super::heap::rt_heap_helper(self.mir, symbol, args, ty);
        if heap.is_none() && !is_wasm_dec_symbol(symbol) {
            let name = sal_core::builtins::BUILTIN_SPECS.iter().find(|s| s.rt_symbol == symbol).map_or(symbol, |s| s.name);
            return self.heap_fail(name);
        }
        for a in args {
            let scalar = self.emit_scalar(a)?;
            self.widen_word(scalar);
        }
        if let Some(helper) = heap {
            // Heap helpers trap in place, so there is no sticky flag to check afterwards.
            self.code.call_internal(helper);
        } else {
            self.call_rt(symbol);
            if check_error {
                emit_check_arith_error(self);
            }
        }
        let Some(scalar) = scalar_of(ty) else {
            return self.fail(format!("unsupported `{symbol}` result type `{}`", type_name(ty)));
        };
        self.narrow_word(scalar);
        Ok(scalar)
    }

    /// Converts the scalar on top of the stack into one 64-bit runtime word.
    pub fn widen_word(&mut self, scalar: WasmScalar) {
        match scalar {
            WasmScalar::Int(w) if wasm_val_type(scalar) == ValType::I32 => self.code.op(if w.is_signed() { 0xAC } else { 0xAD }),
            WasmScalar::F64 => self.code.op(0xBD),
            WasmScalar::F32 => {
                self.code.op(0xBC);
                self.code.op(0xAD);
            }
            _ => {}
        }
    }

    /// Converts a 64-bit runtime word on top of the stack back into `scalar`.
    pub fn narrow_word(&mut self, scalar: WasmScalar) {
        match scalar {
            WasmScalar::Int(w) if wasm_val_type(scalar) == ValType::I32 => {
                self.code.op(0xA7);
                emit_narrow_mask(&mut self.code, w);
            }
            WasmScalar::F64 => self.code.op(0xBF),
            WasmScalar::F32 => {
                self.code.op(0xA7);
                self.code.op(0xBE);
            }
            _ => {}
        }
    }
}

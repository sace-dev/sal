//! Integer bitwise operators, checked shifts and `rotateLeft` / `rotateRight` for
//! WebAssembly 1.0 over typed `SAL-MIR` operands.
//!
//! Narrow integers live canonically in `i32` (sign-extended for signed, zero-extended for
//! unsigned widths): `&`, `|`, `^` and right shifts preserve that form, while `<<`, `~` and the
//! 8/16-bit rotates re-canonicalise with [`emit_narrow_mask`]. Shift / rotate counts trap when
//! `< 0` or `>= bit_width` with one unsigned compare of the count at its own width; in-range
//! compile-time literal counts emit `i32.const` / `i64.const` directly with zero trap branch.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::WasmEmitter;
use super::numeric::{WasmScalar, emit_narrow_mask, wasm_val_type};
use super::WasmError;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirExprKind, MirType};

const fn int_val_type(w: IntWidth) -> ValType {
    wasm_val_type(WasmScalar::Int(w))
}

/// Returns `Some(count)` when `e` is a compile-time integer literal (or lossless integer cast of
/// one) in `0..value_width.bit_width()`, so the shift / rotate count needs no runtime trap check.
fn const_shift_count(e: &MirExpr, value_width: IntWidth) -> Option<u32> {
    let inner = match &e.kind {
        MirExprKind::Cast(src) if matches!(e.ty, MirType::Int(_)) && matches!(src.ty, MirType::Int(_)) => src,
        _ => e,
    };
    if let MirExprKind::Int(n) = inner.kind
        && matches!(inner.ty, MirType::Int(_))
        && let Ok(c) = u32::try_from(n)
        && c < value_width.bit_width()
    {
        Some(c)
    } else {
        None
    }
}

impl WasmEmitter<'_> {
    /// Pushes an integer operand and returns its width.
    fn emit_int_operand(&mut self, e: &MirExpr, what: &str) -> Result<IntWidth, WasmError> {
        match self.emit_scalar(e)? {
            WasmScalar::Int(w) => Ok(w),
            other => self.fail(format!("{what} requires integer operands, got {other:?}")),
        }
    }

    // @sace-calls trap_exit
    /// Pops a shift / rotate count, traps unless `0 <= count < bit_width(value_width)`, and
    /// returns a local holding the count in the shifted value's representation.
    fn store_checked_count(&mut self, count_width: IntWidth, value_width: IntWidth, proved: bool) -> u32 {
        let (cvty, vvty) = (int_val_type(count_width), int_val_type(value_width));
        let count = self.fresh_local(cvty);
        self.code.local_set(count);
        if !proved {
            self.code.local_get(count);
            let bits = value_width.bit_width();
            if cvty == ValType::I64 {
                self.code.i64_const(i64::from(bits));
                self.code.op(0x5A);
            } else {
                self.code.i32_const(bits.cast_signed());
                self.code.op(0x4F);
            }
            let exit = self.trap_exit();
            trap_if_top(&mut self.code, exit);
        }
        if cvty == vvty {
            return count;
        }
        self.code.local_get(count);
        self.code.op(if vvty == ValType::I64 { 0xAD } else { 0xA7 });
        let converted = self.fresh_local(vvty);
        self.code.local_set(converted);
        converted
    }

    // @sace-calls emit_int_operand
    // @sace-calls store_checked_count
    // @sace-calls const_shift_count
    /// `&`, `|`, `^`, `<<` and `>>` (arithmetic for signed, logical for unsigned widths).
    pub fn emit_bitwise_op(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, proved: bool) -> Result<WasmScalar, WasmError> {
        let lw = self.emit_int_operand(lhs, "bitwise operators")?;
        let wide = int_val_type(lw) == ValType::I64;
        let pick = |narrow: u8, wide_op: u8| if wide { wide_op } else { narrow };
        let opcode = match op {
            BinOp::Shl | BinOp::Shr => {
                if let Some(c) = const_shift_count(rhs, lw) {
                    if wide {
                        self.code.i64_const(i64::from(c));
                    } else {
                        self.code.i32_const(c.cast_signed());
                    }
                } else {
                    let rw = self.emit_int_operand(rhs, "bitwise operators")?;
                    let count = self.store_checked_count(rw, lw, proved);
                    self.code.local_get(count);
                }
                match op {
                    BinOp::Shl => pick(0x74, 0x86),
                    _ if lw.is_signed() => pick(0x75, 0x87),
                    _ => pick(0x76, 0x88),
                }
            }
            _ => {
                let rw = self.emit_int_operand(rhs, "bitwise operators")?;
                if lw != rw {
                    return self.fail(format!("bitwise `{op}` operand widths differ: {lw:?} vs {rw:?}"));
                }
                match op {
                    BinOp::BitAnd => pick(0x71, 0x83),
                    BinOp::BitOr => pick(0x72, 0x84),
                    BinOp::BitXor => pick(0x73, 0x85),
                    _ => return self.fail(format!("`{op}` is not a bitwise operator")),
                }
            }
        };
        self.code.op(opcode);
        if op == BinOp::Shl {
            emit_narrow_mask(&mut self.code, lw);
        }
        Ok(WasmScalar::Int(lw))
    }

    // @sace-calls emit_int_operand
    /// `~x`: bitwise complement in the operand's exact width.
    pub fn emit_bit_not(&mut self, operand: &MirExpr) -> Result<WasmScalar, WasmError> {
        let width = self.emit_int_operand(operand, "`~`")?;
        if int_val_type(width) == ValType::I64 {
            self.code.i64_const(-1);
            self.code.op(0x85);
        } else {
            self.code.i32_const(-1);
            self.code.op(0x73);
            emit_narrow_mask(&mut self.code, width);
        }
        Ok(WasmScalar::Int(width))
    }

    // @sace-calls emit_int_operand
    // @sace-calls store_checked_count
    // @sace-calls const_shift_count
    /// `rotateLeft(v, n)` / `rotateRight(v, n)`: checked count (elided for in-range literals),
    /// then a native 32/64-bit rotate or, for 8/16-bit widths, `(m << n) | (m >> (bits - n))` on
    /// the masked value.
    pub fn emit_rotate(&mut self, left: bool, value: &MirExpr, count: &MirExpr, proved: bool) -> Result<WasmScalar, WasmError> {
        let width = self.emit_int_operand(value, "rotate")?;
        let bits = width.bit_width();
        if let Some(c) = const_shift_count(count, width) {
            if 32 <= bits {
                if bits == 64 {
                    self.code.i64_const(i64::from(c));
                } else {
                    self.code.i32_const(c.cast_signed());
                }
                self.code.op(match (left, bits == 64) {
                    (true, false) => 0x77,
                    (false, false) => 0x78,
                    (true, true) => 0x89,
                    (false, true) => 0x8A,
                });
                return Ok(WasmScalar::Int(width));
            }
            let v = self.fresh_local(int_val_type(width));
            self.code.i32_const((1_i32 << bits) - 1);
            self.code.op(0x71);
            self.code.local_set(v);
            let (first, second) = if left { (0x74, 0x76) } else { (0x76, 0x74) };
            self.code.local_get(v);
            self.code.i32_const(c.cast_signed());
            self.code.op(first);
            self.code.local_get(v);
            self.code.i32_const((bits - c).cast_signed());
            self.code.op(second);
            self.code.op(0x72);
            emit_narrow_mask(&mut self.code, width);
            return Ok(WasmScalar::Int(width));
        }
        let v = self.fresh_local(int_val_type(width));
        self.code.local_set(v);
        let cw = self.emit_int_operand(count, "rotate")?;
        let n = self.store_checked_count(cw, width, proved);
        if 32 <= bits {
            self.code.local_get(v);
            self.code.local_get(n);
            self.code.op(match (left, bits == 64) {
                (true, false) => 0x77,
                (false, false) => 0x78,
                (true, true) => 0x89,
                (false, true) => 0x8A,
            });
            return Ok(WasmScalar::Int(width));
        }
        self.code.local_get(v);
        self.code.i32_const((1_i32 << bits) - 1);
        self.code.op(0x71);
        self.code.local_set(v);
        let (first, second) = if left { (0x74, 0x76) } else { (0x76, 0x74) };
        self.code.local_get(v);
        self.code.local_get(n);
        self.code.op(first);
        self.code.local_get(v);
        self.code.i32_const(bits.cast_signed());
        self.code.local_get(n);
        self.code.op(0x6B);
        self.code.op(second);
        self.code.op(0x72);
        emit_narrow_mask(&mut self.code, width);
        Ok(WasmScalar::Int(width))
    }

    // @sace-calls emit_int_operand
    /// Emit a total bit count at the operand width, widened to Int.
    pub fn emit_pop_count(&mut self, op: sal_mir::mir::BitCount, value: &MirExpr) -> Result<WasmScalar, WasmError> {
        use sal_mir::mir::BitCount;
        let width = self.emit_int_operand(value, "bit count")?;
        let bits = width.bit_width();
        if bits == 64 {
            self.code.op(match op { BitCount::Ones => 0x7B, BitCount::Leading => 0x79, BitCount::Trailing => 0x7A });
        } else {
            if bits < 32 {
                self.code.i32_const((1_i32 << bits) - 1);
                self.code.op(0x71);
            }
            // A sentinel at bit N caps ctz(0); clz instead subtracts the padding.
            if bits < 32 && op == BitCount::Trailing {
                self.code.i32_const(1_i32 << bits);
                self.code.op(0x72); // i32.or
            }
            self.code.op(match op { BitCount::Ones => 0x69, BitCount::Leading => 0x67, BitCount::Trailing => 0x68 });
            if bits < 32 && op == BitCount::Leading {
                self.code.i32_const(if bits == 8 { 24 } else { 16 });
                self.code.op(0x6B); // i32.sub
            }
            self.code.op(0xAD);
        }
        Ok(WasmScalar::Int(IntWidth::Int64))
    }
}

/// Fault-free two's-complement wrapping `+`/`-`/`*` at the operand width.
pub(super) fn emit_wrapping(e: &mut WasmEmitter<'_>, op: sal_mir::mir::WrapOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<WasmScalar, WasmError> {
    use sal_mir::mir::WrapOp;
    let lw = e.emit_int_operand(lhs, "wrapping arithmetic")?;
    let rw = e.emit_int_operand(rhs, "wrapping arithmetic")?;
    if lw != rw { return e.fail(format!("wrapping operand widths differ: {lw:?} vs {rw:?}")); }
    let wide = int_val_type(lw) == ValType::I64;
    let opcode = match (op, wide) {
        (WrapOp::Add, false) => 0x6A,
        (WrapOp::Sub, false) => 0x6B,
        (WrapOp::Mul, false) => 0x6C,
        (WrapOp::Add, true) => 0x7C,
        (WrapOp::Sub, true) => 0x7D,
        (WrapOp::Mul, true) => 0x7E,
    };
    e.code.op(opcode);
    if !wide { emit_narrow_mask(&mut e.code, lw); }
    Ok(WasmScalar::Int(lw))
}

//! Integer bitwise operators, checked shifts, and checked `rotateLeft` / `rotateRight` in
//! Cranelift IR.
//!
//! Every value lives in its exact Cranelift width (`i8`..`i64`), so `ishl` / `sshr` / `ushr`
//! and `rotl` / `rotr` already have exact two's-complement semantics once the count is known
//! to satisfy `0 <= count < bit_width`. That is checked with one unsigned compare of the count
//! in its own width (catching negative and too-large counts alike, `TRAP_OVERFLOW`), after
//! which a count of a different width is truncated or zero-extended to the value width.
//! `>>` is arithmetic for signed and logical for unsigned values; shifted-out bits are
//! discarded, matching the interpreter and `SAL-MIR` constant folding. A `ShiftCount` /
//! `RotateCount` site certified by `--proofs` skips the count compare and its trap branch.

use super::JitError;
use super::driver::scalar_type;
use super::lower::FnLowerer;
use sal_mir::mir::{MirExpr, MirType, TRAP_OVERFLOW};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module as ClifModule;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::cmp::Ordering;

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls checked_count
    /// `&`, `|`, `^`, `<<`, `>>` on integer operands (left operand evaluated first); `proved`:
    /// the shift count is certified in range.
    pub fn bitwise(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, proved: bool) -> Result<Value, JitError> {
        let MirType::Int(w) = lhs.ty else {
            return self.err(format!("bitwise `{op}` on non-integer {:?}", lhs.ty));
        };
        let l = self.scalar(lhs)?;
        let r = self.scalar(rhs)?;
        Ok(match op {
            BinOp::BitAnd => self.b.ins().band(l, r),
            BinOp::BitOr => self.b.ins().bor(l, r),
            BinOp::BitXor => self.b.ins().bxor(l, r),
            BinOp::Shl => {
                let c = self.checked_count(r, &rhs.ty, w, proved)?;
                self.b.ins().ishl(l, c)
            }
            BinOp::Shr => {
                let c = self.checked_count(r, &rhs.ty, w, proved)?;
                if w.is_signed() { self.b.ins().sshr(l, c) } else { self.b.ins().ushr(l, c) }
            }
            _ => return self.err(format!("`{op}` is not a bitwise operator")),
        })
    }

    // @sace-calls scalar_type
    /// Trap unless `0 <= count < bits(w)` (unless `proved`), then return the count in the
    /// value's width.
    fn checked_count(&mut self, count: Value, count_ty: &MirType, w: IntWidth, proved: bool) -> Result<Value, JitError> {
        let MirType::Int(cw) = count_ty else {
            return self.err(format!("shift / rotate count of type {count_ty:?}"));
        };
        if !proved {
            let bad = if cw.bit_width() == 128 {
                let limit = self.wide_const(i128::from(w.bit_width()));
                self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, count, limit)
            } else {
                self.b.ins().icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, count, i64::from(w.bit_width()))
            };
            self.trap_if(bad, TRAP_OVERFLOW);
        }
        let w = if w.bit_width() == 128 { IntWidth::UInt64 } else { w };
        let vt = scalar_type(&MirType::Int(w));
        Ok(match cw.bit_width().cmp(&w.bit_width()) {
            Ordering::Equal => count,
            Ordering::Less => self.b.ins().uextend(vt, count),
            Ordering::Greater => self.b.ins().ireduce(vt, count),
        })
    }

    // @sace-calls checked_count
    /// `rotateLeft` (`left`) / `rotateRight` of `value` by a checked (or `proved`) `count`.
    pub fn rotate(&mut self, left: bool, value: &MirExpr, count: &MirExpr, proved: bool) -> Result<Value, JitError> {
        let MirType::Int(w) = value.ty else {
            return self.err(format!("rotate of non-integer {:?}", value.ty));
        };
        let v = self.scalar(value)?;
        let c = self.scalar(count)?;
        let c = self.checked_count(c, &count.ty, w, proved)?;
        if w.bit_width() == 128 {
            let inverse = self.b.ins().ineg(c);
            let (l, r) = if left { (c, inverse) } else { (inverse, c) };
            let a = self.b.ins().ishl(v, l);
            let b = self.b.ins().ushr(v, r);
            return Ok(self.b.ins().bor(a, b));
        }
        Ok(if left { self.b.ins().rotl(v, c) } else { self.b.ins().rotr(v, c) })
    }

    /// Emit a total bit count at the operand width, widened to Int.
    pub fn jit_pop_count(&mut self, op: sal_mir::mir::BitCount, value: &MirExpr) -> Result<Value, JitError> {
        use sal_mir::mir::BitCount;
        let MirType::Int(w) = value.ty else {
            return self.err(format!("bit count of non-integer {:?}", value.ty));
        };
        let v = self.scalar(value)?;
        if w.bit_width() == 128 {
            let (lo, hi) = self.b.ins().isplit(v);
            if op == BitCount::Ones {
                let a = self.b.ins().popcnt(lo);
                let b = self.b.ins().popcnt(hi);
                return Ok(self.b.ins().iadd(a, b));
            }
            let (first, rest) = if op == BitCount::Leading {
                (self.b.ins().clz(hi), self.b.ins().clz(lo))
            } else {
                (self.b.ins().ctz(lo), self.b.ins().ctz(hi))
            };
            let empty = self.b.ins().icmp_imm_s(IntCC::Equal, first, 64);
            let total = self.b.ins().iadd(first, rest);
            return Ok(self.b.ins().select(empty, total, first));
        }
        let n = match op {
            BitCount::Ones => self.b.ins().popcnt(v),
            BitCount::Leading => self.b.ins().clz(v),
            BitCount::Trailing => self.b.ins().ctz(v),
        };
        Ok(if w.bit_width() == 64 { n } else { self.b.ins().uextend(scalar_type(&MirType::Int(IntWidth::Int64)), n) })
    }
}

/// Fault-free two's-complement wrapping `+`/`-`/`*` at the operand width.
pub(super) fn jit_wrapping<M: ClifModule>(f: &mut FnLowerer<'_, '_, '_, M>, op: sal_mir::mir::WrapOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<Value, JitError> {
    use sal_mir::mir::WrapOp;
    let MirType::Int(w) = lhs.ty else { return f.err(format!("wrapping op on non-integer {:?}", lhs.ty)); };
    let l = f.scalar(lhs)?;
    let r = f.scalar(rhs)?;
    Ok(match op {
        WrapOp::Add => f.b.ins().iadd(l, r),
        WrapOp::Sub => f.b.ins().isub(l, r),
        WrapOp::Mul if w.bit_width() == 128 => {
            let (al, ah) = f.b.ins().isplit(l);
            let (bl, bh) = f.b.ins().isplit(r);
            let lo = f.b.ins().imul(al, bl);
            let hi0 = f.b.ins().umulhi(al, bl);
            let c1 = f.b.ins().imul(ah, bl);
            let c2 = f.b.ins().imul(al, bh);
            let hi1 = f.b.ins().iadd(hi0, c1);
            let hi = f.b.ins().iadd(hi1, c2);
            f.b.ins().iconcat(lo, hi)
        }
        WrapOp::Mul => f.b.ins().imul(l, r),
    })
}

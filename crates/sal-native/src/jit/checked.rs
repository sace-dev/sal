//! Checked arithmetic, comparisons, and short-circuit logic in Cranelift IR.
//!
//! Integer `+ - *` trap on overflow (narrow widths compute in `i64` and range-check; 64-bit
//! widths use the XOR sign test, unsigned carry / borrow, and the high product word); `/` and
//! `%` guard `b == 0` and `MIN / -1`. Comparisons produce a 64-bit `Bool` (`0` / `1`), and
//! `Decimal128` operators call the runtime and check its sticky error flag. A check whose
//! `SAL-MIR` node `--proofs` certified (see `super::proofs`) is not emitted: the raw `iadd` /
//! `isub` / `imul` / `ineg` / `sdiv` / `udiv` / `srem` / `urem` runs with no trap branch.

use super::JitError;
use super::driver::scalar_type;
use super::expr::int_imm;
use super::lower::FnLowerer;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirType, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module as ClifModule;
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

fn int_cc(op: BinOp, signed: bool) -> Option<IntCC> {
    Some(match (op, signed) {
        (BinOp::Eq, _) => IntCC::Equal,
        (BinOp::Ne, _) => IntCC::NotEqual,
        (BinOp::Lt, true) => IntCC::SignedLessThan,
        (BinOp::Lt, false) => IntCC::UnsignedLessThan,
        (BinOp::Le, true) => IntCC::SignedLessThanOrEqual,
        (BinOp::Le, false) => IntCC::UnsignedLessThanOrEqual,
        (BinOp::Gt, true) => IntCC::SignedGreaterThan,
        (BinOp::Gt, false) => IntCC::UnsignedGreaterThan,
        (BinOp::Ge, true) => IntCC::SignedGreaterThanOrEqual,
        (BinOp::Ge, false) => IntCC::UnsignedGreaterThanOrEqual,
        _ => return None,
    })
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// A comparison flag as a 64-bit `Bool`.
    pub fn bool_of(&mut self, flag: Value) -> Value {
        self.b.ins().uextend(types::I64, flag)
    }

    // @sace-calls bool_of
    /// `op operand`; `no_ovf`: the `NegOverflow` check of this node is certified.
    pub fn unary(&mut self, op: UnaryOp, operand: &MirExpr, no_ovf: bool) -> Result<Value, JitError> {
        let v = self.scalar(operand)?;
        match (op, &operand.ty) {
            (UnaryOp::Not, _) => {
                let z = self.b.ins().icmp_imm_s(IntCC::Equal, v, 0);
                Ok(self.bool_of(z))
            }
            (UnaryOp::BitNot, MirType::Int(_)) => Ok(self.b.ins().bnot(v)),
            (UnaryOp::Neg, MirType::Decimal) => {
                let r = self.rt("sal_rt_dec_neg", &[v])?;
                self.check_rt_error()?;
                Ok(r)
            }
            (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => Ok(self.b.ins().fneg(v)),
            (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => {
                let ty = scalar_type(&operand.ty);
                if ty == types::I128 {
                    let zero = self.wide_const(0);
                    return Ok(if no_ovf { self.b.ins().isub(zero, v) } else { self.wide_arith(BinOp::Sub, *w, zero, v) });
                }
                if !no_ovf {
                    let is_min = self.b.ins().icmp_imm_s(IntCC::Equal, v, int_imm(w.min_val(), ty));
                    self.trap_if(is_min, TRAP_OVERFLOW);
                }
                Ok(self.b.ins().ineg(v))
            }
            (_, other) => self.err(format!("cannot negate {other:?}")),
        }
    }

    // @sace-calls logical
    // @sace-calls bitwise
    // @sace-calls decimal_binop
    // @sace-calls int_binop
    // @sace-calls clif_proved
    /// `lhs op rhs`, the operands of expression `node` (whose certified checks are skipped).
    pub fn binary(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, node: &MirExpr) -> Result<Value, JitError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.logical(op, lhs, rhs);
        }
        if op.is_bitwise() {
            return self.bitwise(op, lhs, rhs, self.clif_proved(node, SiteKind::ShiftCount));
        }
        let l = self.scalar(lhs)?;
        let r = self.scalar(rhs)?;
        match &lhs.ty {
            MirType::Decimal => self.decimal_binop(op, l, r),
            MirType::Float32 | MirType::Float64 => {
                let cc = match op {
                    BinOp::Add => return Ok(self.b.ins().fadd(l, r)),
                    BinOp::Sub => return Ok(self.b.ins().fsub(l, r)),
                    BinOp::Mul => return Ok(self.b.ins().fmul(l, r)),
                    BinOp::Div => return Ok(self.b.ins().fdiv(l, r)),
                    BinOp::Eq => FloatCC::Equal,
                    BinOp::Ne => FloatCC::NotEqual,
                    BinOp::Lt => FloatCC::LessThan,
                    BinOp::Le => FloatCC::LessThanOrEqual,
                    BinOp::Gt => FloatCC::GreaterThan,
                    BinOp::Ge => FloatCC::GreaterThanOrEqual,
                    _ => return self.err(format!("operator `{op}` is unsupported on Float")),
                };
                let flag = self.b.ins().fcmp(cc, l, r);
                Ok(self.bool_of(flag))
            }
            MirType::Int(w) => self.int_binop(op, *w, l, r, node),
            _ => self.int_binop(op, IntWidth::Int64, l, r, node),
        }
    }

    // @sace-calls checked_add_sub_mul
    // @sace-calls checked_div_rem
    // @sace-calls wide_arith
    // @sace-calls clif_proved
    // @sace-calls clif_raw_arith
    fn int_binop(&mut self, op: BinOp, w: IntWidth, l: Value, r: Value, node: &MirExpr) -> Result<Value, JitError> {
        if let Some(cc) = int_cc(op, w.is_signed()) {
            let flag = self.b.ins().icmp(cc, l, r);
            return Ok(self.bool_of(flag));
        }
        let (ovf_site, zero_site) = match op {
            BinOp::Add => (SiteKind::AddOverflow, None),
            BinOp::Sub => (SiteKind::SubOverflow, None),
            BinOp::Mul => (SiteKind::MulOverflow, None),
            BinOp::Div => (SiteKind::DivOverflow, Some(SiteKind::DivZero)),
            BinOp::Rem => (SiteKind::RemOverflow, Some(SiteKind::RemZero)),
            _ => return self.err(format!("unsupported integer operator `{op}`")),
        };
        // An unsigned `/` / `%` has no `MIN / -1` site: its overflow check is vacuous.
        let no_ovf = self.clif_proved(node, ovf_site) || (zero_site.is_some() && !w.is_signed());
        let no_zero = zero_site.is_some_and(|k| self.clif_proved(node, k));
        if let Some(raw) = self.clif_raw_arith(op, w, (l, r), no_ovf) {
            return Ok(raw);
        }
        if w.bit_width() == 128 {
            return Ok(self.wide_arith(op, w, l, r));
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => Ok(self.checked_add_sub_mul(op, w, l, r)),
            _ => Ok(self.checked_div_rem(op, w, l, r, (no_zero, no_ovf))),
        }
    }

    /// `l op r` for `op` in `+ - *`, trapping on overflow of width `w`.
    fn checked_add_sub_mul(&mut self, op: BinOp, w: IntWidth, l: Value, r: Value) -> Value {
        let signed = w.is_signed();
        if w.bit_width() < 64 {
            let (l64, r64) = if signed {
                (self.b.ins().sextend(types::I64, l), self.b.ins().sextend(types::I64, r))
            } else {
                (self.b.ins().uextend(types::I64, l), self.b.ins().uextend(types::I64, r))
            };
            let out = match op {
                BinOp::Add => self.b.ins().iadd(l64, r64),
                BinOp::Sub => self.b.ins().isub(l64, r64),
                _ => self.b.ins().imul(l64, r64),
            };
            let max = self.b.ins().iconst(types::I64, int_imm(w.max_val(), types::I64));
            let bad = if signed {
                let min = self.b.ins().iconst(types::I64, int_imm(w.min_val(), types::I64));
                let lo = self.b.ins().icmp(IntCC::SignedLessThan, out, min);
                let hi = self.b.ins().icmp(IntCC::SignedGreaterThan, out, max);
                self.b.ins().bor(lo, hi)
            } else {
                let under = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, out, 0);
                let over = self.b.ins().icmp(IntCC::SignedGreaterThan, out, max);
                self.b.ins().bor(under, over)
            };
            self.trap_if(bad, TRAP_OVERFLOW);
            return self.b.ins().ireduce(scalar_type(&MirType::Int(w)), out);
        }
        let (out, bad) = match (op, signed) {
            (BinOp::Add, true) => {
                let sum = self.b.ins().iadd(l, r);
                let (x1, x2) = (self.b.ins().bxor(sum, l), self.b.ins().bxor(sum, r));
                let both = self.b.ins().band(x1, x2);
                (sum, self.b.ins().icmp_imm_s(IntCC::SignedLessThan, both, 0))
            }
            (BinOp::Sub, true) => {
                let diff = self.b.ins().isub(l, r);
                let (x1, x2) = (self.b.ins().bxor(l, r), self.b.ins().bxor(l, diff));
                let both = self.b.ins().band(x1, x2);
                (diff, self.b.ins().icmp_imm_s(IntCC::SignedLessThan, both, 0))
            }
            (_, true) => {
                let lo = self.b.ins().imul(l, r);
                let hi = self.b.ins().smulhi(l, r);
                let sign = self.b.ins().sshr_imm_s(lo, 63);
                (lo, self.b.ins().icmp(IntCC::NotEqual, hi, sign))
            }
            (BinOp::Add, false) => {
                let sum = self.b.ins().iadd(l, r);
                (sum, self.b.ins().icmp(IntCC::UnsignedLessThan, sum, l))
            }
            (BinOp::Sub, false) => {
                let bad = self.b.ins().icmp(IntCC::UnsignedLessThan, l, r);
                (self.b.ins().isub(l, r), bad)
            }
            (_, false) => {
                let lo = self.b.ins().imul(l, r);
                let hi = self.b.ins().umulhi(l, r);
                (lo, self.b.ins().icmp_imm_s(IntCC::NotEqual, hi, 0))
            }
        };
        self.trap_if(bad, TRAP_OVERFLOW);
        out
    }

    /// `l / r` or `l % r`, trapping on `r == 0` (`TRAP_DIV_ZERO`) and on signed `MIN / -1` or
    /// `MIN % -1` (`TRAP_OVERFLOW`, matching `sal_core::numeric` and Lean `SAL.Numeric`), except
    /// where `(no_zero, no_ovf)` says that check is certified.
    pub(super) fn checked_div_rem(&mut self, op: BinOp, w: IntWidth, l: Value, r: Value, (no_zero, no_ovf): (bool, bool)) -> Value {
        let signed = w.is_signed();
        let ty = scalar_type(&MirType::Int(w));
        if !no_zero {
            let zero = self.b.ins().icmp_imm_s(IntCC::Equal, r, 0);
            self.trap_if(zero, TRAP_DIV_ZERO);
        }
        if signed && !no_ovf {
            let is_min = self.b.ins().icmp_imm_s(IntCC::Equal, l, int_imm(w.min_val(), ty));
            let is_m1 = self.b.ins().icmp_imm_s(IntCC::Equal, r, int_imm(-1, ty));
            let both = self.b.ins().band(is_min, is_m1);
            self.trap_if(both, TRAP_OVERFLOW);
        }
        let narrow = w.bit_width() < 32;
        let (wl, wr) = match (narrow, signed) {
            (false, _) => (l, r),
            (true, true) => (self.b.ins().sextend(types::I32, l), self.b.ins().sextend(types::I32, r)),
            (true, false) => (self.b.ins().uextend(types::I32, l), self.b.ins().uextend(types::I32, r)),
        };
        let raw = match (op, signed) {
            (BinOp::Div, true) => self.b.ins().sdiv(wl, wr),
            (BinOp::Div, false) => self.b.ins().udiv(wl, wr),
            (_, true) => self.b.ins().srem(wl, wr),
            (_, false) => self.b.ins().urem(wl, wr),
        };
        if narrow { self.b.ins().ireduce(ty, raw) } else { raw }
    }

        // @sace-calls decimal_binop_plan
    fn decimal_binop(&mut self, op: BinOp, l: Value, r: Value) -> Result<Value, JitError> {
        use crate::plan::{DecimalBinOp, DecimalCmp, decimal_binop_plan};
        match decimal_binop_plan(op) {
            Some(DecimalBinOp::Arith(symbol)) => {
                let out = self.rt(symbol, &[l, r])?;
                self.check_rt_error()?;
                Ok(out)
            }
            Some(DecimalBinOp::DirectBool(symbol)) => self.rt(symbol, &[l, r]),
            Some(DecimalBinOp::NotEq) => {
                let eq = self.rt("sal_rt_dec_eq", &[l, r])?;
                let flag = self.b.ins().icmp_imm_s(IntCC::Equal, eq, 0);
                Ok(self.bool_of(flag))
            }
            Some(DecimalBinOp::Cmp(cmp_op)) => {
                let cmp = self.rt("sal_rt_dec_cmp", &[l, r])?;
                let flag = match cmp_op {
                    DecimalCmp::Le => self.b.ins().icmp_imm_s(IntCC::SignedLessThanOrEqual, cmp, 0),
                    DecimalCmp::Gt => self.b.ins().icmp_imm_s(IntCC::Equal, cmp, 1),
                    DecimalCmp::Ge => self.b.ins().icmp_imm_s(IntCC::SignedGreaterThanOrEqual, cmp, 0),
                };
                Ok(self.bool_of(flag))
            }
            None => self.err(format!("operator `{op}` is unsupported on Decimal")),
        }
    }

    // @sace-calls is_nonzero
    /// Short-circuit `and` / `or`: the right operand runs only when it decides the result.
    fn logical(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<Value, JitError> {
        let l = self.scalar(lhs)?;
        let (rhs_blk, merge) = (self.b.create_block(), self.b.create_block());
        let result = self.b.append_block_param(merge, types::I64);
        let short = self.b.ins().iconst(types::I64, i64::from(op == BinOp::Or));
        if op == BinOp::And {
            self.b.ins().brif(l, rhs_blk, &[], merge, &[short.into()]);
        } else {
            self.b.ins().brif(l, merge, &[short.into()], rhs_blk, &[]);
        }
        self.b.switch_to_block(rhs_blk);
        let r = self.scalar(rhs)?;
        let flag = self.is_nonzero(r);
        let rb = self.bool_of(flag);
        self.b.ins().jump(merge, &[rb.into()]);
        self.b.switch_to_block(merge);
        Ok(result)
    }
}

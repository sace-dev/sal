//! Two-limb lowering for operations without portable Cranelift I128 instructions.

use super::lower::FnLowerer;
use cranelift_codegen::ir::{InstBuilder, Value, condcodes::IntCC, types};
use cranelift_module::Module;
use sal_core::{BinOp, IntWidth};
use sal_mir::mir::{TRAP_DIV_ZERO, TRAP_OVERFLOW};

impl<M: Module> FnLowerer<'_, '_, '_, M> {
    #[allow(clippy::cast_possible_truncation)]
    pub(super) fn wide_const(&mut self, n: i128) -> Value {
        let lo = self.b.ins().iconst(types::I64, n as i64);
        let hi = self.b.ins().iconst(types::I64, (n >> 64) as i64);
        self.b.ins().iconcat(lo, hi)
    }

    fn wide_sign(&mut self, v: Value) -> Value {
        let (_, high) = self.b.ins().isplit(v);
        self.b.ins().icmp_imm_s(IntCC::SignedLessThan, high, 0)
    }

    fn signed_magnitude(&mut self, v: Value, neg: Value) -> Value {
        let zero = self.wide_const(0);
        let opposite = self.b.ins().isub(zero, v);
        self.b.ins().select(neg, opposite, v)
    }

    // @sace-calls wide_product
    // @sace-calls wide_divide
    // @sace-calls signed_magnitude
    // @sace-calls wide_sign
    pub(super) fn wide_arith(&mut self, op: BinOp, w: IntWidth, lhs: Value, rhs: Value) -> Value {
        let signed = w.is_signed();
        if matches!(op, BinOp::Add | BinOp::Sub) {
            let add = op == BinOp::Add;
            let out = if add { self.b.ins().iadd(lhs, rhs) } else { self.b.ins().isub(lhs, rhs) };
            let bad = if signed {
                let x = self.b.ins().bxor(lhs, out);
                let y = self.b.ins().bxor(if add { out } else { lhs }, rhs);
                let both = self.b.ins().band(x, y);
                self.wide_sign(both)
            } else if add {
                self.b.ins().icmp(IntCC::UnsignedLessThan, out, lhs)
            } else {
                self.b.ins().icmp(IntCC::UnsignedLessThan, lhs, rhs)
            };
            self.trap_if(bad, TRAP_OVERFLOW);
            return out;
        }
        let neg_l = self.wide_sign(lhs);
        let neg_r = self.wide_sign(rhs);
        let a = if signed { self.signed_magnitude(lhs, neg_l) } else { lhs };
        let b = if signed { self.signed_magnitude(rhs, neg_r) } else { rhs };
        let neg = self.b.ins().bxor(neg_l, neg_r);
        let value = if op == BinOp::Mul {
            self.wide_product(a, b)
        } else {
            let zero = self.wide_const(0);
            let div_zero = self.b.ins().icmp(IntCC::Equal, b, zero);
            self.trap_if(div_zero, TRAP_DIV_ZERO);
            if signed {
                let min = self.wide_const(i128::MIN);
                let minus_one = self.wide_const(-1);
                let x = self.b.ins().icmp(IntCC::Equal, lhs, min);
                let y = self.b.ins().icmp(IntCC::Equal, rhs, minus_one);
                let bad = self.b.ins().band(x, y);
                self.trap_if(bad, TRAP_OVERFLOW);
            }
            self.wide_divide(a, b, op == BinOp::Rem)
        };
        if !signed { return value; }
        if op == BinOp::Mul {
            let positive = self.wide_const(i128::MAX);
            let negative = self.wide_const(i128::MIN);
            let limit = self.b.ins().select(neg, negative, positive);
            let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThan, value, limit);
            self.trap_if(bad, TRAP_OVERFLOW);
        }
        self.signed_magnitude(value, if op == BinOp::Rem { neg_l } else { neg })
    }

    // Both high limbs nonzero implies a product of at least 2^128.
    // Otherwise at most one cross-product contributes to the high word.
    fn wide_product(&mut self, a: Value, b: Value) -> Value {
        let (al, ah) = self.b.ins().isplit(a);
        let (bl, bh) = self.b.ins().isplit(b);
        let x = self.b.ins().icmp_imm_s(IntCC::NotEqual, ah, 0);
        let y = self.b.ins().icmp_imm_s(IntCC::NotEqual, bh, 0);
        let both = self.b.ins().band(x, y);
        self.trap_if(both, TRAP_OVERFLOW);
        let high = self.b.ins().bor(ah, bh);
        let other = self.b.ins().select(x, bl, al);
        let excess = self.b.ins().umulhi(high, other);
        let bad = self.b.ins().icmp_imm_s(IntCC::NotEqual, excess, 0);
        self.trap_if(bad, TRAP_OVERFLOW);
        let cross = self.b.ins().imul(high, other);
        let carry = self.b.ins().umulhi(al, bl);
        let hi = self.b.ins().iadd(cross, carry);
        let overflow = self.b.ins().icmp(IntCC::UnsignedLessThan, hi, carry);
        self.trap_if(overflow, TRAP_OVERFLOW);
        let lo = self.b.ins().imul(al, bl);
        self.b.ins().iconcat(lo, hi)
    }

    // Restoring division, one dividend bit per iteration. The partial
    // remainder never exceeds the dividend prefix consumed so far.
    fn wide_divide(&mut self, a: Value, b: Value, remainder: bool) -> Value {
        let head = self.b.create_block();
        let done = self.b.create_block();
        let q = self.b.append_block_param(head, types::I128);
        let r = self.b.append_block_param(head, types::I128);
        let count = self.b.append_block_param(head, types::I64);
        let zero = self.wide_const(0);
        let n = self.b.ins().iconst(types::I64, 128);
        self.b.ins().jump(head, &[a.into(), zero.into(), n.into()]);
        self.b.switch_to_block(head);
        let top = self.wide_sign(q);
        let bit = self.b.ins().uextend(types::I128, top);
        let twice = self.b.ins().iadd(r, r);
        let next = self.b.ins().bor(twice, bit);
        let ge = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, next, b);
        let reduced = self.b.ins().isub(next, b);
        let rem = self.b.ins().select(ge, reduced, next);
        let low = self.b.ins().uextend(types::I128, ge);
        let shifted = self.b.ins().iadd(q, q);
        let quot = self.b.ins().bor(shifted, low);
        let left = self.b.ins().iadd_imm_s(count, -1);
        self.b.ins().brif(left, head, &[quot.into(), rem.into(), left.into()], done, &[]);
        self.b.switch_to_block(done);
        if remainder { rem } else { quot }
    }
}

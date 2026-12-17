//! Bitwise operators, checked shifts, and checked rotates in LLVM IR.
//!
//! `&` / `|` / `^` / `~` map to `and` / `or` / `xor` / `xor -1`. A shift or rotate count must
//! lie in `0..bits` of the value width: one unsigned `icmp uge` on the count catches both
//! negative and too-large counts and traps with `TRAP_OVERFLOW`. A `UInt32` count for a narrower
//! or wider value is range-checked in `i32` first, then `trunc` / `zext`-ed to the value width.
//! `>>` is `ashr` for signed and `lshr` for unsigned values; rotates use the
//! `llvm.fshl.iN(v, v, c)` / `llvm.fshr.iN(v, v, c)` funnel-shift intrinsics, and `popCount`
//! uses `llvm.ctpop.iN` (never traps; the count is zero-extended to the `i64` result).
//!
//! Shifted-out bits are discarded (no overflow trap), matching the interpreter and
//! `SAL-MIR` constant folding, which never folds an out-of-range count. The count guard is
//! omitted when the count's proved range (see [`super::range`]) already lies in `0..bits`.

use super::func::FnEmitter;
use super::{LlvmError, llvm_ty};
use sal_mir::mir::{MirExpr, MirType, SiteKind, TRAP_OVERFLOW};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::cmp::Ordering;

impl FnEmitter<'_> {
    // @sace-calls checked_count
    // @sace-calls ll_certified
    /// `&`, `|`, `^`, `<<`, `>>` on integer operands (left operand evaluated first) of `node`.
    pub(super) fn bitwise(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, node: &MirExpr) -> Result<String, LlvmError> {
        let MirType::Int(w) = lhs.ty else {
            return self.err(format!("bitwise `{op}` on non-integer {:?}", lhs.ty));
        };
        let l = self.scalar(lhs)?;
        let r = self.scalar(rhs)?;
        let lt = llvm_ty(&lhs.ty);
        let instr = match op {
            BinOp::BitAnd => "and",
            BinOp::BitOr => "or",
            BinOp::BitXor => "xor",
            BinOp::Shl => "shl",
            BinOp::Shr if w.is_signed() => "ashr",
            BinOp::Shr => "lshr",
            _ => return self.err(format!("`{op}` is not a bitwise operator")),
        };
        let r = if matches!(op, BinOp::Shl | BinOp::Shr) { self.checked_count(&r, rhs, w, self.ll_certified(node, SiteKind::ShiftCount))? } else { r };
        Ok(self.assign(&format!("{instr} {lt} {l}, {r}")))
    }

    // @sace-calls expr_range
    /// Trap unless `0 <= count < bits(w)` (or `proved`), then return the count in the value's width.
    fn checked_count(&mut self, count: &str, count_expr: &MirExpr, w: IntWidth, proved: bool) -> Result<String, LlvmError> {
        let count_ty = &count_expr.ty;
        let MirType::Int(cw) = count_ty else {
            return self.err(format!("shift / rotate count of type {count_ty:?}"));
        };
        let (ct, vt) = (llvm_ty(count_ty), llvm_ty(&MirType::Int(w)));
        let bits = i128::from(w.bit_width());
        if !proved && !self.expr_range(count_expr).is_some_and(|r| r.lo >= 0 && r.hi < bits) {
            let bad = self.assign(&format!("icmp uge {ct} {count}, {}", w.bit_width()));
            self.trap_if(&bad, TRAP_OVERFLOW);
        }
        Ok(match cw.bit_width().cmp(&w.bit_width()) {
            Ordering::Equal => count.to_string(),
            Ordering::Less => self.assign(&format!("zext {ct} {count} to {vt}")),
            Ordering::Greater => self.assign(&format!("trunc {ct} {count} to {vt}")),
        })
    }

    // @sace-calls checked_count
    /// `rotateLeft` (`left`) / `rotateRight` through the funnel-shift intrinsics.
    pub(super) fn rotate(&mut self, left: bool, value: &MirExpr, count: &MirExpr, proved: bool) -> Result<String, LlvmError> {
        let MirType::Int(w) = value.ty else {
            return self.err(format!("rotate of non-integer {:?}", value.ty));
        };
        let v = self.scalar(value)?;
        let c = self.scalar(count)?;
        let c = self.checked_count(&c, count, w, proved)?;
        let vt = llvm_ty(&value.ty);
        let intrinsic = format!("llvm.{}.{vt}", if left { "fshl" } else { "fshr" });
        self.st.declare(&intrinsic, vt, &format!("{vt}, {vt}, {vt}"));
        Ok(self.assign(&format!("call {vt} @\"{intrinsic}\"({vt} {v}, {vt} {v}, {vt} {c})")))
    }

    /// Emit a total bit count at the operand width, widened to Int.
    pub(super) fn ll_pop_count(&mut self, op: sal_mir::mir::BitCount, value: &MirExpr) -> Result<String, LlvmError> {
        use sal_mir::mir::BitCount;
        let MirType::Int(width) = value.ty else {
            return self.err(format!("bit count of non-integer {:?}", value.ty));
        };
        let v = self.scalar(value)?;
        let vt = llvm_ty(&value.ty);
        let stem = match op {
            BitCount::Ones => "ctpop",
            BitCount::Leading => "ctlz",
            BitCount::Trailing => "cttz",
        };
        // is_zero_poison must be false: zero maps to the operand width.
        let (param, arg) = if op == BitCount::Ones { ("", "") } else { (", i1", ", i1 false") };
        let intrinsic = format!("llvm.{stem}.{vt}");
        self.st.declare(&intrinsic, vt, &format!("{vt}{param}"));
        // Metadata belongs to the intrinsic's native result, before conversion to Int.
        let limit = width.bit_width() + 1;
        let n = self.assign(&format!("call {vt} @\"{intrinsic}\"({vt} {v}{arg}), !range !{{{vt} 0, {vt} {limit}}}"));
        Ok(if vt == "i128" { self.assign(&format!("trunc i128 {n} to i64")) } else if vt == "i64" { n } else { self.assign(&format!("zext {vt} {n} to i64")) })
    }
}

/// Fault-free two's-complement wrapping `+`/`-`/`*` (no nsw/nuw, no trap).
pub(super) fn ll_wrapping(f: &mut FnEmitter<'_>, op: sal_mir::mir::WrapOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, LlvmError> {
    use sal_mir::mir::WrapOp;
    if !matches!(lhs.ty, MirType::Int(_)) {
        return f.err(format!("wrapping op on non-integer {:?}", lhs.ty));
    }
    let l = f.scalar(lhs)?;
    let r = f.scalar(rhs)?;
    let vt = llvm_ty(&lhs.ty);
    let mnem = match op { WrapOp::Add => "add", WrapOp::Sub => "sub", WrapOp::Mul => "mul" };
    Ok(f.assign(&format!("{mnem} {vt} {l}, {r}")))
}

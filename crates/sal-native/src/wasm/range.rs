//! Conservative, mathematically sound `i128` interval analysis for pure `SAL-MIR`
//! expressions so provably in-bounds `Int32` `+`, `-`, and `*` can emit raw 1-byte
//! WebAssembly `i32.add` / `i32.sub` / `i32.mul` instructions without overflow traps.
//!
//! Soundness invariant: whenever [`expr_range`] returns `Some(iv)` and the expression
//! evaluates without trapping, its mathematical value lies inside `[iv.lo, iv.hi]`
//! (a subset of its `MirType` range). Any unknown, mutable, or potentially `i128`-
//! overflowing sub-expression yields `None`, keeping the checked trap path intact.

use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirExprKind, MirType};

/// Closed mathematical integer interval `[lo, hi]` with invariant `lo <= hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Interval {
    lo: i128,
    hi: i128,
}

const fn interval_new(lo: i128, hi: i128) -> Option<Interval> {
    if lo <= hi { Some(Interval { lo, hi }) } else { None }
}

const fn interval_singleton(v: i128) -> Interval {
    Interval { lo: v, hi: v }
}

const fn interval_intersect(a: Interval, b: Interval) -> Option<Interval> {
    let lo = if a.lo > b.lo { a.lo } else { b.lo };
    let hi = if a.hi < b.hi { a.hi } else { b.hi };
    interval_new(lo, hi)
}

const fn interval_fits_i32(iv: Interval) -> bool {
    iv.lo >= IntWidth::Int32.min_val() && iv.hi <= IntWidth::Int32.max_val()
}

/// Full signed `i128` value range of an integer width; `None` for `UInt128` because
/// `u128::MAX` exceeds `i128::MAX`.
const fn int_type_range(w: IntWidth) -> Option<Interval> {
    match w {
        IntWidth::UInt128 => None,
        _ => Some(Interval { lo: w.min_val(), hi: w.max_val() }),
    }
}

/// Tight value range of sub-32-bit scalar types guaranteed by canonical masking / typing.
const fn narrow_type_range(ty: &MirType) -> Option<Interval> {
    match ty {
        MirType::Bool => Some(Interval { lo: 0, hi: 1 }),
        MirType::Int(
            w @ (IntWidth::Int8 | IntWidth::UInt8 | IntWidth::Int16 | IntWidth::UInt16),
        ) => int_type_range(*w),
        _ => None,
    }
}

/// Exact `i128` interval arithmetic for `+`, `-`, and `*`; returns `None` on any `i128` overflow.
fn interval_arith(op: BinOp, a: Interval, b: Interval) -> Option<Interval> {
    match op {
        BinOp::Add => interval_new(a.lo.checked_add(b.lo)?, a.hi.checked_add(b.hi)?),
        BinOp::Sub => interval_new(a.lo.checked_sub(b.hi)?, a.hi.checked_sub(b.lo)?),
        BinOp::Mul => {
            let p1 = a.lo.checked_mul(b.lo)?;
            let p2 = a.lo.checked_mul(b.hi)?;
            let p3 = a.hi.checked_mul(b.lo)?;
            let p4 = a.hi.checked_mul(b.hi)?;
            interval_new(p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4))
        }
        _ => None,
    }
}

/// Sound interval for bitwise `lhs & rhs` at integer width `w`.
fn bitand_range(lhs: &MirExpr, rhs: &MirExpr, w: IntWidth, ty_iv: Interval) -> Option<Interval> {
    let mask_bound = |other: &MirExpr, mask: i128| -> Option<Interval> {
        if mask < 0 || !w.in_range(mask) {
            return None;
        }
        let hi = match expr_range(other) {
            Some(o) if o.lo >= 0 => mask.min(o.hi),
            _ => mask,
        };
        interval_intersect(interval_new(0, hi)?, ty_iv)
    };
    if let MirExprKind::Int(mask) = rhs.kind
        && let Some(iv) = mask_bound(lhs, mask)
    {
        return Some(iv);
    }
    if let MirExprKind::Int(mask) = lhs.kind
        && let Some(iv) = mask_bound(rhs, mask)
    {
        return Some(iv);
    }
    let (Some(a), Some(b)) = (expr_range(lhs), expr_range(rhs)) else {
        return None;
    };
    if a.lo >= 0 && b.lo >= 0 {
        return interval_intersect(interval_new(0, a.hi.min(b.hi))?, ty_iv);
    }
    None
}

/// Sound interval for arithmetic (signed) or logical (unsigned) right shift by a valid constant.
fn shr_range(lhs: &MirExpr, rhs: &MirExpr, w: IntWidth, ty_iv: Interval) -> Option<Interval> {
    let MirExprKind::Int(k) = rhs.kind else {
        return None;
    };
    if k < 0 || k >= i128::from(w.bit_width()) {
        return None;
    }
    let shift = u32::try_from(k).ok()?;
    if shift == 0 {
        return interval_intersect(expr_range(lhs)?, ty_iv);
    }
    let a = match expr_range(lhs) {
        Some(iv) => interval_intersect(iv, ty_iv)?,
        None => ty_iv,
    };
    interval_intersect(interval_new(a.lo >> shift, a.hi >> shift)?, ty_iv)
}

/// Sound interval for truncated integer division by a non-zero constant.
fn div_range(lhs: &MirExpr, rhs: &MirExpr, ty_iv: Interval) -> Option<Interval> {
    let MirExprKind::Int(d) = rhs.kind else {
        return None;
    };
    if d == 0 {
        return None;
    }
    let a = match expr_range(lhs) {
        Some(iv) => interval_intersect(iv, ty_iv)?,
        None if d.unsigned_abs() >= 2 => ty_iv,
        None => return None,
    };
    let q1 = a.lo.checked_div(d)?;
    let q2 = a.hi.checked_div(d)?;
    interval_intersect(interval_new(q1.min(q2), q1.max(q2))?, ty_iv)
}

/// Sound interval for truncated integer remainder by a non-zero constant.
fn rem_range(lhs: &MirExpr, rhs: &MirExpr, ty_iv: Interval) -> Option<Interval> {
    let MirExprKind::Int(d) = rhs.kind else {
        return None;
    };
    if d == 0 {
        return None;
    }
    let max_mag = d.checked_abs()?.checked_sub(1)?;
    let a = match expr_range(lhs) {
        Some(iv) => interval_intersect(iv, ty_iv)?,
        None => ty_iv,
    };
    let lo = if a.lo >= 0 { 0 } else { (-max_mag).max(a.lo) };
    let hi = if a.hi <= 0 { 0 } else { max_mag.min(a.hi) };
    interval_intersect(interval_new(lo, hi)?, ty_iv)
}

/// Sound interval for unary signed negation.
fn neg_range(operand: &MirExpr, ty: &MirType) -> Option<Interval> {
    let MirType::Int(w) = *ty else {
        return None;
    };
    if !w.is_signed() {
        return None;
    }
    let ty_iv = int_type_range(w)?;
    let a = expr_range(operand)?;
    let lo = a.hi.checked_neg()?;
    let hi = a.lo.checked_neg()?;
    interval_intersect(interval_new(lo, hi)?, ty_iv)
}

/// Sound interval for a checked scalar cast into `ty`.
fn cast_range(inner: &MirExpr, ty: &MirType) -> Option<Interval> {
    if *ty == MirType::Bool {
        return Some(Interval { lo: 0, hi: 1 });
    }
    let MirType::Int(dst_w) = *ty else {
        return None;
    };
    let dst_iv = int_type_range(dst_w)?;
    match &inner.ty {
        MirType::Bool => {
            let src_iv = expr_range(inner).unwrap_or(Interval { lo: 0, hi: 1 });
            interval_intersect(src_iv, dst_iv)
        }
        MirType::Int(src_w) if *src_w != IntWidth::UInt128 => {
            if let Some(src_iv) = expr_range(inner).or_else(|| narrow_type_range(&inner.ty)) {
                interval_intersect(src_iv, dst_iv)
            } else {
                narrow_type_range(ty)
            }
        }
        _ => narrow_type_range(ty),
    }
}

/// Sound interval for a binary integer expression of type `ty`.
fn binary_range(op: BinOp, lhs: &MirExpr, rhs: &MirExpr, ty: &MirType) -> Option<Interval> {
    let MirType::Int(w) = *ty else {
        return None;
    };
    let ty_iv = int_type_range(w)?;
    match op {
        BinOp::BitAnd if lhs.ty == *ty && rhs.ty == *ty => bitand_range(lhs, rhs, w, ty_iv),
        BinOp::Shr if lhs.ty == *ty => shr_range(lhs, rhs, w, ty_iv),
        BinOp::Add | BinOp::Sub | BinOp::Mul if lhs.ty == *ty && rhs.ty == *ty => {
            let (a, b) = (expr_range(lhs)?, expr_range(rhs)?);
            interval_intersect(interval_arith(op, a, b)?, ty_iv)
        }
        BinOp::Div if lhs.ty == *ty && rhs.ty == *ty => div_range(lhs, rhs, ty_iv),
        BinOp::Rem if lhs.ty == *ty && rhs.ty == *ty => rem_range(lhs, rhs, ty_iv),
        _ => None,
    }
}

/// Conservative `i128` value interval for `e`, or `None` when unbounded / unknown.
fn expr_range(e: &MirExpr) -> Option<Interval> {
    match &e.kind {
        MirExprKind::Int(v) => match e.ty {
            MirType::Int(w) if w != IntWidth::UInt128 && w.in_range(*v) => {
                Some(interval_singleton(*v))
            }
            _ => None,
        },
        MirExprKind::Zero => match e.ty {
            MirType::Bool => Some(interval_singleton(0)),
            MirType::Int(w) if w != IntWidth::UInt128 => Some(interval_singleton(0)),
            _ => None,
        },
        MirExprKind::Bool(b) => Some(interval_singleton(i128::from(*b))),
        MirExprKind::Unary { op: UnaryOp::Neg, operand } => neg_range(operand, &e.ty),
        MirExprKind::Binary { op, lhs, rhs } => binary_range(*op, lhs, rhs, &e.ty),
        MirExprKind::Cast(inner) => cast_range(inner, &e.ty),
        _ => None,
    }
}

/// Returns `true` ONLY when `op` is `Int32` `+`, `-`, or `*` and BOTH `lhs` and `rhs`
/// have provably sound `i128` intervals whose exact mathematical min and max for `op`
/// lie inside `[i32::MIN, i32::MAX]`.
#[must_use]
pub(super) fn int32_binop_provably_safe(op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> bool {
    if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        return false;
    }
    if lhs.ty != MirType::Int(IntWidth::Int32) || rhs.ty != MirType::Int(IntWidth::Int32) {
        return false;
    }
    let (Some(a), Some(b)) = (expr_range(lhs), expr_range(rhs)) else {
        return false;
    };
    interval_arith(op, a, b).is_some_and(interval_fits_i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn i32_lit(v: i128) -> MirExpr {
        MirExpr::new(MirType::Int(IntWidth::Int32), MirExprKind::Int(v))
    }

    fn local(name: &str, ty: MirType) -> MirExpr {
        MirExpr::new(ty, MirExprKind::Local(name.to_string()))
    }

    fn bin(ty: MirType, op: BinOp, lhs: MirExpr, rhs: MirExpr) -> MirExpr {
        MirExpr::new(ty, MirExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
    }

    fn cast(ty: MirType, inner: MirExpr) -> MirExpr {
        MirExpr::new(ty, MirExprKind::Cast(Box::new(inner)))
    }

    #[test]
    fn bitand_mask_and_negative_mask_soundness() {
        let i32_ty = MirType::Int(IntWidth::Int32);
        let x = local("x", i32_ty.clone());
        let masked = bin(i32_ty.clone(), BinOp::BitAnd, x.clone(), i32_lit(255));
        assert_eq!(expr_range(&masked), Some(Interval { lo: 0, hi: 255 }));
        let commuted = bin(i32_ty.clone(), BinOp::BitAnd, i32_lit(1023), x.clone());
        assert_eq!(expr_range(&commuted), Some(Interval { lo: 0, hi: 1023 }));

        let scaled = bin(i32_ty.clone(), BinOp::Mul, masked.clone(), i32_lit(3));
        assert!(int32_binop_provably_safe(BinOp::Mul, &masked, &i32_lit(3)));
        assert!(int32_binop_provably_safe(BinOp::Add, &scaled, &i32_lit(5)));

        // Negative masks keep bit 31 set, so results can be negative / arbitrary.
        let neg_mask = bin(i32_ty.clone(), BinOp::BitAnd, x.clone(), i32_lit(-1));
        assert_eq!(expr_range(&neg_mask), None);
        assert!(!int32_binop_provably_safe(BinOp::Add, &neg_mask, &i32_lit(1)));

        let min_mask = bin(i32_ty, BinOp::BitAnd, x, i32_lit(i128::from(i32::MIN)));
        assert_eq!(expr_range(&min_mask), None);
    }

    #[test]
    fn i32_boundary_and_min_edge_cases() {
        let max = i32_lit(i128::from(i32::MAX));
        let min = i32_lit(i128::from(i32::MIN));
        assert!(int32_binop_provably_safe(BinOp::Add, &max, &i32_lit(0)));
        assert!(!int32_binop_provably_safe(BinOp::Add, &max, &i32_lit(1)));
        assert!(int32_binop_provably_safe(BinOp::Sub, &min, &i32_lit(0)));
        assert!(!int32_binop_provably_safe(BinOp::Sub, &min, &i32_lit(1)));
        assert!(!int32_binop_provably_safe(BinOp::Mul, &min, &i32_lit(-1)));
        assert!(int32_binop_provably_safe(BinOp::Mul, &min, &i32_lit(1)));

        let neg_min = MirExpr::new(
            MirType::Int(IntWidth::Int32),
            MirExprKind::Unary { op: UnaryOp::Neg, operand: Box::new(min) },
        );
        assert_eq!(expr_range(&neg_min), None);
    }

    #[test]
    fn shr_narrow_cast_div_rem_and_i128_overflow_soundness() {
        let i32_ty = MirType::Int(IntWidth::Int32);
        let x = local("x", i32_ty.clone());
        let shifted = bin(i32_ty.clone(), BinOp::Shr, x.clone(), i32_lit(16));
        assert_eq!(expr_range(&shifted), Some(Interval { lo: -32_768, hi: 32_767 }));
        assert!(int32_binop_provably_safe(BinOp::Mul, &shifted, &i32_lit(2)));
        assert_eq!(expr_range(&bin(i32_ty.clone(), BinOp::Shr, x.clone(), i32_lit(32))), None);
        assert_eq!(expr_range(&bin(i32_ty.clone(), BinOp::Shr, x.clone(), i32_lit(-1))), None);

        let u8_cast = cast(i32_ty.clone(), local("b", MirType::Int(IntWidth::UInt8)));
        let i8_cast = cast(i32_ty.clone(), local("s", MirType::Int(IntWidth::Int8)));
        let u16_cast = cast(i32_ty.clone(), local("u", MirType::Int(IntWidth::UInt16)));
        let i16_cast = cast(i32_ty.clone(), local("t", MirType::Int(IntWidth::Int16)));
        let bool_cast = cast(i32_ty.clone(), local("flag", MirType::Bool));
        assert_eq!(expr_range(&u8_cast), Some(Interval { lo: 0, hi: 255 }));
        assert_eq!(expr_range(&i8_cast), Some(Interval { lo: -128, hi: 127 }));
        assert_eq!(expr_range(&u16_cast), Some(Interval { lo: 0, hi: 65_535 }));
        assert_eq!(expr_range(&i16_cast), Some(Interval { lo: -32_768, hi: 32_767 }));
        assert_eq!(expr_range(&bool_cast), Some(Interval { lo: 0, hi: 1 }));
        assert!(int32_binop_provably_safe(BinOp::Mul, &u16_cast, &i16_cast));

        let halved = bin(i32_ty.clone(), BinOp::Div, x.clone(), i32_lit(2));
        assert_eq!(expr_range(&halved), Some(Interval { lo: -1_073_741_824, hi: 1_073_741_823 }));
        assert!(int32_binop_provably_safe(BinOp::Add, &halved, &halved));
        assert_eq!(expr_range(&bin(i32_ty.clone(), BinOp::Div, x.clone(), i32_lit(0))), None);

        let modded = bin(i32_ty.clone(), BinOp::Rem, x.clone(), i32_lit(100));
        assert_eq!(expr_range(&modded), Some(Interval { lo: -99, hi: 99 }));
        assert!(int32_binop_provably_safe(BinOp::Mul, &modded, &modded));
        assert_eq!(expr_range(&bin(i32_ty, BinOp::Rem, x, i32_lit(0))), None);

        // `i128` arithmetic overflow must yield `None`, never wrap or panic.
        let huge = Interval { lo: i128::MIN, hi: i128::MAX };
        assert_eq!(interval_arith(BinOp::Add, huge, interval_singleton(1)), None);
        assert_eq!(interval_arith(BinOp::Sub, huge, interval_singleton(1)), None);
        assert_eq!(interval_arith(BinOp::Mul, huge, interval_singleton(2)), None);
    }
}

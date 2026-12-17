//! Exact `WideInt` intervals for proved integer narrowing.
//!
//! A [`NarrowIv`] `[lo, hi]` over-approximates every value an integer expression holds on a
//! path that has not trapped. Every checked `SAL-MIR` operation either yields an in-range value
//! or traps, so a result is clamped to its own type; an operation this domain does not model
//! yields the full range of its type. Nothing here ever wraps: a failed checked `WideInt`
//! operation means "unknown", never a wrapped endpoint.

use crate::mir::MirType;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;

/// Closed mathematical integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct NarrowIv {
    pub lo: WideInt,
    pub hi: WideInt,
}

impl NarrowIv {
    pub(super) fn exact(v: WideInt) -> Self {
        Self { lo: v, hi: v }
    }

    /// Every value of `w`.
    pub(super) fn of_width(w: IntWidth) -> Self {
        Self { lo: WideInt::from(w.min_val()), hi: w.wide_max() }
    }

    /// Every value of integer type `ty` (`None` for a non-integer type).
    pub(super) fn of_type(ty: &MirType) -> Option<Self> {
        match ty {
            MirType::Int(w) => Some(Self::of_width(*w)),
            _ => None,
        }
    }

    pub(super) fn join(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    /// `self` restricted to `w` (all of `w` when disjoint: such a path always traps).
    pub(super) fn clamp(self, w: IntWidth) -> Self {
        let full = Self::of_width(w);
        let (lo, hi) = (self.lo.max(full.lo), self.hi.min(full.hi));
        if lo <= hi { Self { lo, hi } } else { full }
    }

    pub(super) fn fits(self, w: IntWidth) -> bool {
        let full = Self::of_width(w);
        self.lo >= full.lo && self.hi <= full.hi
    }

    /// `self` with `hi` lowered to `bound` (empty: `None`).
    pub(super) fn below_or_at(self, bound: WideInt) -> Option<Self> {
        (self.lo <= bound).then(|| Self { lo: self.lo, hi: self.hi.min(bound) })
    }

    /// `self` with `lo` raised to `bound` (empty: `None`).
    pub(super) fn above_or_at(self, bound: WideInt) -> Option<Self> {
        (bound <= self.hi).then(|| Self { lo: self.lo.max(bound), hi: self.hi })
    }

    fn corners(self, rhs: Self) -> Option<Self> {
        let c = [self.lo.checked_mul(rhs.lo)?, self.lo.checked_mul(rhs.hi)?, self.hi.checked_mul(rhs.lo)?, self.hi.checked_mul(rhs.hi)?];
        Some(Self { lo: c.iter().copied().min()?, hi: c.iter().copied().max()? })
    }
}

// @sace-calls corners
/// Exact range of arithmetic `op` on operands in `l` / `r` *before* any overflow check, for the
/// operators narrowing may re-type (`None`: not modelled). `/` is modelled only where every
/// division semantics agree (non-negative dividend, positive divisor) and `%` only for a positive
/// divisor (the result then takes the dividend's sign and never reaches the divisor), so neither
/// can hit a signed `MIN / -1` overflow in any width. `l % r == l` only when every dividend is
/// below *every* divisor (`l.hi < r.lo`): `100 % r` for `r` in `[50, 200]` is `0` at `r == 100`.
pub(super) fn narrow_binop(op: BinOp, l: NarrowIv, r: NarrowIv) -> Option<NarrowIv> {
    match op {
        BinOp::Add => Some(NarrowIv { lo: l.lo.checked_add(r.lo)?, hi: l.hi.checked_add(r.hi)? }),
        BinOp::Sub => Some(NarrowIv { lo: l.lo.checked_sub(r.hi)?, hi: l.hi.checked_sub(r.lo)? }),
        BinOp::Mul => l.corners(r),
        BinOp::Div if l.lo >= 0 && r.lo >= 1 => Some(NarrowIv { lo: l.lo / r.hi, hi: l.hi / r.lo }),
        BinOp::Rem if r.lo >= 1 => {
            let m = r.hi - 1;
            if l.lo >= 0 && l.hi < r.lo {
                return Some(l);
            }
            Some(NarrowIv { lo: if l.lo >= 0 { WideInt::ZERO } else { l.lo.max(-m) }, hi: if l.hi <= 0 { WideInt::ZERO } else { l.hi.min(m) } })
        }
        _ => None,
    }
}

/// `true` for the arithmetic operators [`narrow_binop`] models.
pub(super) const fn narrowable_op(op: BinOp) -> bool {
    matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem)
}

/// `true` for an integer comparison.
pub(super) const fn comparison_op(op: BinOp) -> bool {
    matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
}

/// The 64-bit source widths narrowing rewrites.
pub(super) const fn wide_source(w: IntWidth) -> bool {
    matches!(w, IntWidth::Int64 | IntWidth::UInt64)
}

/// Narrower widths of `w`'s signedness, smallest first, no narrower than `min_bits`.
pub(super) fn narrower(w: IntWidth, min_bits: u32) -> Vec<IntWidth> {
    let all: [IntWidth; 3] = if w.is_signed() { [IntWidth::Int8, IntWidth::Int16, IntWidth::Int32] } else { [IntWidth::UInt8, IntWidth::UInt16, IntWidth::UInt32] };
    all.into_iter().filter(|n| n.bit_width() >= min_bits && n.bit_width() < w.bit_width()).collect()
}

#[cfg(test)]
mod iv_tests {
    use super::{NarrowIv, narrow_binop, narrower};
    use sal_core::ast::BinOp;
    use sal_core::numeric::IntWidth;
    use sal_core::numeric::wide::WideInt;

    fn iv(lo: i64, hi: i64) -> NarrowIv {
        NarrowIv { lo: WideInt::from(lo), hi: WideInt::from(hi) }
    }

    #[test]
    fn ranges_fit_clamp_and_model_only_safe_division() {
        assert!(iv(-128, 127).fits(IntWidth::Int8) && !iv(-129, 0).fits(IntWidth::Int8));
        assert!(iv(0, 255).fits(IntWidth::UInt8) && !iv(-1, 0).fits(IntWidth::UInt8));
        assert_eq!(narrow_binop(BinOp::Mul, iv(-3, 2), iv(4, 5)), Some(iv(-15, 10)));
        assert_eq!(narrow_binop(BinOp::Rem, iv(-9, 9), iv(4, 4)), Some(iv(-3, 3)));
        assert_eq!(narrow_binop(BinOp::Rem, iv(0, 2), iv(3, 9)), Some(iv(0, 2)));
        assert_eq!(narrow_binop(BinOp::Rem, iv(100, 100), iv(50, 200)), Some(iv(0, 100)), "100 % 100 == 0: never `l` alone");
        assert_eq!(narrow_binop(BinOp::Rem, iv(0, 8), iv(9, 9)), Some(iv(0, 8)));
        assert_eq!(narrow_binop(BinOp::Div, iv(-1, 9), iv(1, 2)), None, "negative dividend is not modelled");
        assert_eq!(narrow_binop(BinOp::Rem, iv(0, 9), iv(-1, 1)), None, "a divisor that may be -1 or 0 is not modelled");
        assert_eq!(iv(-5, 5).clamp(IntWidth::UInt8), iv(0, 5));
        assert_eq!(iv(300, 400).clamp(IntWidth::UInt8), iv(0, 255), "a disjoint path always traps");
        assert_eq!(narrower(IntWidth::Int64, 32), [IntWidth::Int32]);
        assert_eq!(narrower(IntWidth::UInt64, 8), [IntWidth::UInt8, IntWidth::UInt16, IntWidth::UInt32]);
    }
}

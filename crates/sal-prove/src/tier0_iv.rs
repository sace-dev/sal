//! Tier 0 abstract values: integer intervals (with a symbolic `sliceLength` bound) and
//! three-valued booleans, plus the transfer functions of every total [`FirPrim`] and the
//! decision procedure of every check predicate. Every function here over-approximates: an
//! interval always contains every concrete value, and a predicate is `Some(true)` only when it
//! holds for every value in its operands' intervals. Soundness of `add` / `sub` / `mul` /
//! clamping is proved in `proofs/SAL/Prove/Interval.lean`.

use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use sal_mir::fir::{FirCmp, FirPrim, FirType, FirVar};

/// A closed integer interval `lo..=hi` (`lo <= hi`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Iv {
    pub lo: WideInt,
    pub hi: WideInt,
}

impl Iv {
    #[must_use]
    pub fn exact(v: i128) -> Self {
        Self { lo: v.into(), hi: v.into() }
    }

    #[must_use]
    pub fn of_width(w: IntWidth) -> Self {
        let limit = WideInt::ONE << (w.bit_width() - u32::from(w.is_signed()));
        Self { lo: w.min_val().into(), hi: limit - 1 }
    }

    #[must_use]
    pub fn within(self, lo: WideInt, hi: WideInt) -> bool {
        self.lo >= lo && self.hi <= hi
    }

    #[must_use]
    pub fn fits(self, w: IntWidth) -> bool {
        let bounds = Self::of_width(w);
        self.within(bounds.lo, bounds.hi)
    }

    #[must_use]
    pub fn join(self, o: Self) -> Self {
        Self { lo: self.lo.min(o.lo), hi: self.hi.max(o.hi) }
    }

    #[must_use]
    pub fn meet(self, o: Self) -> Option<Self> {
        let (lo, hi) = (self.lo.max(o.lo), self.hi.min(o.hi));
        (lo <= hi).then_some(Self { lo, hi })
    }

    /// The interval clamped to `w` (the whole width when they are disjoint).
    #[must_use]
    pub fn clamp(self, w: IntWidth) -> Self {
        self.meet(Self::of_width(w)).unwrap_or(Self::of_width(w))
    }
}

/// An abstract value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Abs {
    /// An integer in `iv`; `len_of`: equals `sliceLength(s)`; `below_len`: is `< sliceLength(s)`.
    Int { iv: Iv, len_of: Option<FirVar>, below_len: Option<FirVar> },
    /// A boolean, `None` when unknown.
    Bool(Option<bool>),
    /// Same length as this input slice, not necessarily the same contents.
    Slice(FirVar),
    Tuple(Vec<Abs>),
    Top,
}

impl Abs {
    #[must_use]
    pub const fn int(iv: Iv) -> Self {
        Self::Int { iv, len_of: None, below_len: None }
    }

    /// The least precise value of `ty`.
    #[must_use]
    pub fn top_of(ty: &FirType) -> Self {
        match ty {
            FirType::Int(w) => Self::int(Iv::of_width(*w)),
            FirType::Bool => Self::Bool(None),
            FirType::Tuple(ts) => Self::Tuple(ts.iter().map(Self::top_of).collect()),
            _ => Self::Top,
        }
    }

    /// `self` as a value of `ty` (integers clamped to the width; mismatches become top).
    #[must_use]
    pub fn coerce(self, ty: &FirType) -> Self {
        match (self, ty) {
            (Self::Int { iv, len_of, below_len }, FirType::Int(w)) => Self::Int { iv: iv.clamp(*w), len_of, below_len },
            (b @ Self::Slice(_), FirType::Slice(_)) | (b @ Self::Bool(_), FirType::Bool) => b,
            (Self::Tuple(vs), FirType::Tuple(ts)) if vs.len() == ts.len() => {
                Self::Tuple(vs.into_iter().zip(ts).map(|(v, t)| v.coerce(t)).collect())
            }
            (_, ty) => Self::top_of(ty),
        }
    }

    #[must_use]
    pub const fn iv(&self) -> Option<Iv> {
        if let Self::Int { iv, .. } = self { Some(*iv) } else { None }
    }

    #[must_use]
    pub const fn is_true(&self) -> bool {
        matches!(self, Self::Bool(Some(true)))
    }

    /// Least upper bound.
    #[must_use]
    pub fn join(&self, o: &Self) -> Self {
        match (self, o) {
            (Self::Int { iv: a, len_of: la, below_len: ba }, Self::Int { iv: b, len_of: lb, below_len: bb }) => Self::Int {
                iv: a.join(*b),
                len_of: if la == lb { *la } else { None },
                below_len: if ba == bb { *ba } else { None },
            },
            (Self::Slice(a), Self::Slice(b)) if a == b => Self::Slice(*a),
            (Self::Bool(a), Self::Bool(b)) => Self::Bool(if a == b { *a } else { None }),
            (Self::Tuple(a), Self::Tuple(b)) if a.len() == b.len() => Self::Tuple(a.iter().zip(b).map(|(x, y)| x.join(y)).collect()),
            _ => Self::Top,
        }
    }

    /// `true` when every value of `self` is a value of `o`.
    #[must_use]
    pub fn le(&self, o: &Self) -> bool {
        self.join(o) == *o
    }
}

/// Exact `op` over two intervals (corner analysis), `None` on `WideInt` overflow.
fn tier0_corners(a: Iv, b: Iv, op: fn(WideInt, WideInt) -> Option<WideInt>) -> Option<Iv> {
    let cs = [op(a.lo, b.lo)?, op(a.lo, b.hi)?, op(a.hi, b.lo)?, op(a.hi, b.hi)?];
    Some(Iv { lo: cs.iter().copied().min()?, hi: cs.iter().copied().max()? })
}

/// The smallest `2^k - 1 >= v` for `v >= 0`.
fn tier0_mask_above(v: WideInt) -> WideInt {
    let mut m: WideInt = WideInt::ZERO;
    while m < v {
        m = m.saturating_mul(WideInt::from(2)).saturating_add(WideInt::ONE);
    }
    m
}

/// Interval of a bitwise `op` when both operands are non-negative.
fn tier0_bitwise(op: FirPrim, a: Iv, b: Iv) -> Option<Iv> {
    if a.lo < 0 || b.lo < 0 {
        return None;
    }
    match op {
        FirPrim::BitAnd(_) => Some(Iv { lo: WideInt::ZERO, hi: a.hi.min(b.hi) }),
        FirPrim::BitOr(_) | FirPrim::BitXor(_) => Some(Iv { lo: WideInt::ZERO, hi: tier0_mask_above(a.hi.max(b.hi)) }),
        _ => None,
    }
}

/// Interval of `a / b` or `a % b` (truncating) for a divisor interval excluding zero.
fn tier0_divrem(rem: bool, a: Iv, b: Iv) -> Option<Iv> {
    if b.lo <= 0 && b.hi >= 0 {
        return None;
    }
    if rem {
        let m = b.lo.checked_abs()?.max(b.hi.checked_abs()?).checked_sub(WideInt::ONE)?;
        return Some(if a.lo >= 0 { Iv { lo: WideInt::ZERO, hi: a.hi.min(m) } } else { Iv { lo: -m, hi: m } });
    }
    tier0_corners(a, b, WideInt::checked_div)
}

/// Decides `a <op> b` over intervals (`None`: depends on the values).
#[must_use]
pub fn tier0_cmp(op: FirCmp, a: Iv, b: Iv) -> Option<bool> {
    match op {
        FirCmp::Lt => (a.hi < b.lo).then_some(true).or_else(|| (a.lo >= b.hi).then_some(false)),
        FirCmp::Le => (a.hi <= b.lo).then_some(true).or_else(|| (a.lo > b.hi).then_some(false)),
        FirCmp::Gt => tier0_cmp(FirCmp::Lt, b, a),
        FirCmp::Ge => tier0_cmp(FirCmp::Le, b, a),
        FirCmp::Eq if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo => Some(true),
        FirCmp::Eq => a.meet(b).is_none().then_some(false),
        FirCmp::Ne => tier0_cmp(FirCmp::Eq, a, b).map(|x| !x),
    }
}

/// Whether a check predicate provably holds (`false`: not proved, never "refuted").
fn tier0_pred(op: FirPrim, ivs: &[Iv]) -> bool {
    let exact = |f: fn(WideInt, WideInt) -> Option<WideInt>, w: IntWidth| match ivs {
        [a, b] => tier0_corners(*a, *b, f).is_some_and(|r| r.fits(w)),
        _ => false,
    };
    match (op, ivs) {
        (FirPrim::AddOk(w), _) => exact(WideInt::checked_add, w),
        (FirPrim::SubOk(w), _) => exact(WideInt::checked_sub, w),
        (FirPrim::MulOk(w), _) => exact(WideInt::checked_mul, w),
        (FirPrim::NegOk(w), [a]) => Iv { lo: -a.hi, hi: -a.lo }.fits(w),
        (FirPrim::NonZero(_), [b]) => b.lo > 0 || b.hi < 0,
        (FirPrim::DivOk(w), [a, b]) => !w.is_signed() || a.lo > w.min_val() || b.lo > -1 || b.hi < -1,
        (FirPrim::CountOk(w), [c]) => c.within(WideInt::ZERO, WideInt::from(w.bit_width()) - 1),
        (FirPrim::CastOk { to, .. }, [v]) => v.fits(to),
        (FirPrim::IndexOk(n), [i]) => i128::try_from(n).is_ok_and(|n| i.within(WideInt::ZERO, WideInt::from(n) - 1)),
        _ => false,
    }
}

/// Transfer function of a total primitive (`args` are the operand values).
// @sace-calls tier0_pred
// @sace-calls tier0_bitwise
// @sace-calls tier0_divrem
// @sace-calls tier0_cmp
#[must_use]
pub fn tier0_prim(op: FirPrim, args: &[Abs]) -> Abs {
    let ivs: Option<Vec<Iv>> = args.iter().map(Abs::iv).collect();
    let ivs = ivs.unwrap_or_default();
    let int = |iv: Option<Iv>, w: IntWidth| Abs::int(iv.map_or(Iv::of_width(w), |iv| iv.clamp(w)));
    match (op, ivs.as_slice()) {
        (FirPrim::Add(w), [a, b]) => int(tier0_corners(*a, *b, WideInt::checked_add), w),
        (FirPrim::Sub(w), [a, b]) => int(tier0_corners(*a, *b, WideInt::checked_sub), w),
        (FirPrim::Mul(w), [a, b]) => int(tier0_corners(*a, *b, WideInt::checked_mul), w),
        (FirPrim::Div(w), [a, b]) => int(tier0_divrem(false, *a, *b), w),
        (FirPrim::Rem(w), [a, b]) => int(tier0_divrem(true, *a, *b), w),
        (FirPrim::Neg(w), [a]) => int(Some(Iv { lo: -a.hi, hi: -a.lo }), w),
        (FirPrim::BitAnd(w) | FirPrim::BitOr(w) | FirPrim::BitXor(w), [a, b]) => int(tier0_bitwise(op, *a, *b), w),
        (FirPrim::BitNot(w), [a]) => int(Some(Iv { lo: -a.hi - 1, hi: -a.lo - 1 }).filter(|_| w.is_signed()).or_else(|| Some(Iv { lo: Iv::of_width(w).hi - a.hi, hi: Iv::of_width(w).hi - a.lo })), w),
        (FirPrim::Shr(w), [a, c]) if !w.is_signed() && a.lo >= 0 && c.lo >= 0 && c.lo < 128 => int(Some(Iv { lo: WideInt::ZERO, hi: a.hi >> c.lo.as_u32() }), w),
        (FirPrim::Cast { to, .. }, [a]) => int(Some(*a).filter(|a| a.fits(to)), to),
        (FirPrim::Cmp(c, Some(_)), [a, b]) => Abs::Bool(tier0_cmp(c, *a, *b)),
        (FirPrim::Cmp(c, None), _) => match args {
            [Abs::Bool(Some(a)), Abs::Bool(Some(b))] => Abs::Bool(match c {
                FirCmp::Eq => Some(a == b),
                FirCmp::Ne => Some(a != b),
                _ => None,
            }),
            _ => Abs::Bool(None),
        },
        (FirPrim::Not, _) => match args {
            [Abs::Bool(b)] => Abs::Bool(b.map(|b| !b)),
            _ => Abs::Bool(None),
        },
        (
            FirPrim::AddOk(_)
            | FirPrim::SubOk(_)
            | FirPrim::MulOk(_)
            | FirPrim::NegOk(_)
            | FirPrim::NonZero(_)
            | FirPrim::DivOk(_)
            | FirPrim::CountOk(_)
            | FirPrim::CastOk { .. }
            | FirPrim::IndexOk(_),
            _,
        ) => Abs::Bool(tier0_pred(op, &ivs).then_some(true)),
        (FirPrim::SliceIndexOk | FirPrim::SubSliceOk, _) => Abs::Bool(None),
        (
            FirPrim::Add(w)
            | FirPrim::Sub(w)
            | FirPrim::Mul(w)
            | FirPrim::Div(w)
            | FirPrim::Rem(w)
            | FirPrim::Neg(w)
            | FirPrim::BitAnd(w)
            | FirPrim::BitOr(w)
            | FirPrim::BitXor(w)
            | FirPrim::BitNot(w)
            | FirPrim::Shl(w)
            | FirPrim::Shr(w)
            | FirPrim::RotL(w)
            | FirPrim::RotR(w)
            | FirPrim::Wrap(_, w),
            _,
        ) => Abs::int(Iv::of_width(w)),
        (FirPrim::Cast { to, .. }, _) => Abs::int(Iv::of_width(to)),
        (FirPrim::BitCount(_, w), _) => Abs::int(Iv { lo: WideInt::ZERO, hi: WideInt::from(w.bit_width()) }),
        (FirPrim::SliceLen, _) => Abs::int(Iv { lo: WideInt::ZERO, hi: WideInt::from(i64::MAX) }),
        _ => Abs::Top,
    }
}

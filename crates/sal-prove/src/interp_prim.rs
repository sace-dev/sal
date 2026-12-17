//! Concrete semantics of every `FIR` primitive (see [`crate::interp`]).

use crate::interp::{FirVal, Stop, interp_wrap};
use sal_core::numeric::{Decimal128, IntWidth};
use sal_mir::fir::{FirCmp, FirPrim};

fn bad<T>(op: FirPrim) -> Result<T, Stop> {
    Err(Stop::Unsupported(format!("operands of {op:?}")))
}

/// `x` rotated left by `k` within `w` (`k < bits`).
// @sace-calls tv_mask
// @sace-calls tv_bits
#[allow(clippy::many_single_char_names)]
fn interp_rotl(x: i128, k: i128, w: IntWidth) -> i128 {
    let bits = w.bit_width();
    let mask = crate::smt::term_eval::tv_mask(bits);
    let u = crate::smt::term_eval::tv_bits(x, bits);
    let k = u32::try_from(k.rem_euclid(i128::from(bits))).unwrap_or(0);
    let r = if k == 0 { u } else { ((u << k) | (u >> (bits - k))) & mask };
    interp_wrap(r.cast_signed(), w)
}

fn interp_cmp(c: FirCmp, a: i128, b: i128) -> bool {
    match c {
        FirCmp::Eq => a == b,
        FirCmp::Ne => a != b,
        FirCmp::Lt => a < b,
        FirCmp::Le => a <= b,
        FirCmp::Gt => a > b,
        FirCmp::Ge => a >= b,
    }
}

/// `Decimal` primitives on the runtime's own `Decimal128` (`None`: not a `Decimal` primitive).
/// An unchecked result outside `Decimal128` (never reached under its `Dec*Ok` check) stops.
// @sace-calls interp_cmp
fn interp_dec(op: FirPrim, args: &[FirVal]) -> Option<Result<FirVal, Stop>> {
    let dec = |r: Result<Decimal128, sal_core::numeric::ArithError>| r.map(|d| FirVal::Dec(d.normalize())).or_else(|_| bad(op));
    let ord = |o: std::cmp::Ordering| match o {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    };
    Some(match (op, args) {
        (FirPrim::DecAdd, [FirVal::Dec(a), FirVal::Dec(b)]) => dec(a.checked_add(*b)),
        (FirPrim::DecSub, [FirVal::Dec(a), FirVal::Dec(b)]) => dec(a.checked_sub(*b)),
        (FirPrim::DecMul, [FirVal::Dec(a), FirVal::Dec(b)]) => dec(a.checked_mul(*b)),
        (FirPrim::DecNeg, [FirVal::Dec(a)]) => Ok(FirVal::Dec(a.neg().normalize())),
        (FirPrim::DecAddOk, [FirVal::Dec(a), FirVal::Dec(b)]) => Ok(FirVal::Bool(a.checked_add(*b).is_ok())),
        (FirPrim::DecSubOk, [FirVal::Dec(a), FirVal::Dec(b)]) => Ok(FirVal::Bool(a.checked_sub(*b).is_ok())),
        (FirPrim::DecMulOk, [FirVal::Dec(a), FirVal::Dec(b)]) => Ok(FirVal::Bool(a.checked_mul(*b).is_ok())),
        (FirPrim::DecCmp(c), [FirVal::Dec(a), FirVal::Dec(b)]) => Ok(FirVal::Bool(interp_cmp(c, ord(a.cmp_val(*b)), 0))),
        (FirPrim::DecFromInt(w), [FirVal::Int(x, _)]) => {
            let d = if w.is_signed() { i64::try_from(*x).ok().map(Decimal128::from_int) } else { u64::try_from(*x).ok().map(Decimal128::from_u64) };
            d.map_or_else(|| bad(op), |d| Ok(FirVal::Dec(d)))
        }
        (
            FirPrim::DecAdd | FirPrim::DecSub | FirPrim::DecMul | FirPrim::DecNeg | FirPrim::DecAddOk | FirPrim::DecSubOk | FirPrim::DecMulOk
            | FirPrim::DecCmp(_) | FirPrim::DecFromInt(_),
            _,
        ) => bad(op),
        _ => return None,
    })
}

/// Integer operands of a binary primitive.
fn ints2(args: &[FirVal]) -> Option<(i128, i128)> {
    match args {
        [FirVal::Int(a, _), FirVal::Int(b, _)] => Some((*a, *b)),
        _ => None,
    }
}

// @sace-calls interp_rotl
// @sace-calls interp_cmp
// @sace-calls ints2
// @sace-calls interp_prim_agg
// @sace-calls interp_dec
/// Applies primitive `op` to concrete operands.
///
/// # Errors
/// [`Stop::Unsupported`] for ill-typed operands.
pub fn interp_prim(op: FirPrim, args: &[FirVal]) -> Result<FirVal, Stop> {
    if let Some(r) = interp_dec(op, args) {
        return r;
    }
    let int = |v: i128, w: IntWidth| Ok(FirVal::Int(interp_wrap(v, w), w));
    let pred = |b: bool| Ok(FirVal::Bool(b));
    let two = ints2(args);
    let one = match args {
        [FirVal::Int(a, _)] => Some(*a),
        _ => None,
    };
    match (op, two, one) {
        (FirPrim::Add(w), Some((a, b)), _) => int(a.wrapping_add(b), w),
        (FirPrim::Sub(w), Some((a, b)), _) => int(a.wrapping_sub(b), w),
        (FirPrim::Mul(w), Some((a, b)), _) => int(a.wrapping_mul(b), w),
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Add, w), Some((a, b)), _) => int(a.wrapping_add(b), w),
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Sub, w), Some((a, b)), _) => int(a.wrapping_sub(b), w),
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Mul, w), Some((a, b)), _) => int(a.wrapping_mul(b), w),
        (FirPrim::Div(IntWidth::UInt128), Some((a, b)), _) if b != 0 =>
            int((a.cast_unsigned() / b.cast_unsigned()).cast_signed(), IntWidth::UInt128),
        (FirPrim::Div(w), Some((a, b)), _) if b != 0 => int(a.wrapping_div(b), w),
        (FirPrim::Rem(IntWidth::UInt128), Some((a, b)), _) if b != 0 =>
            int((a.cast_unsigned() % b.cast_unsigned()).cast_signed(), IntWidth::UInt128),
        (FirPrim::Rem(w), Some((a, b)), _) if b != 0 => int(a.wrapping_rem(b), w),
        (FirPrim::Div(w) | FirPrim::Rem(w), Some(_), _) => int(0, w),
        (FirPrim::Neg(w), _, Some(a)) => int(a.wrapping_neg(), w),
        (FirPrim::BitAnd(w), Some((a, b)), _) => int(a & b, w),
        (FirPrim::BitOr(w), Some((a, b)), _) => int(a | b, w),
        (FirPrim::BitXor(w), Some((a, b)), _) => int(a ^ b, w),
        (FirPrim::BitNot(w), _, Some(a)) => int(!a, w),
        (FirPrim::Shl(w), Some((a, c)), _) => int(if (0..i128::from(w.bit_width())).contains(&c) { a << c } else { 0 }, w),
        (FirPrim::Shr(w), Some((a, c)), _) => int(if (0..i128::from(w.bit_width())).contains(&c) { if w.is_signed() { a >> c } else { (a.cast_unsigned() >> c).cast_signed() } } else { 0 }, w),
        (FirPrim::RotL(w), Some((a, c)), _) => int(interp_rotl(a, c, w), w),
        (FirPrim::RotR(w), Some((a, c)), _) => int(interp_rotl(a, i128::from(w.bit_width()) - c.rem_euclid(i128::from(w.bit_width())), w), w),
        (FirPrim::BitCount(kind, w), _, Some(a)) => {
            use sal_mir::mir::BitCount;
            let bits = w.bit_width();
            let u = crate::smt::term_eval::tv_bits(a, bits);
            let n = match kind {
                BitCount::Ones => u.count_ones(),
                BitCount::Leading => u.leading_zeros() - (128 - bits),
                BitCount::Trailing => u.trailing_zeros().min(bits),
            };
            int(i128::from(n), IntWidth::Int64)
        }
        (FirPrim::Cast { to, .. }, _, Some(a)) => int(a, to),
        (FirPrim::Cmp(c, Some(IntWidth::UInt128)), Some((a, b)), _) => pred(interp_cmp(c, a ^ i128::MIN, b ^ i128::MIN)),
        (FirPrim::Cmp(c, Some(_)), Some((a, b)), _) => pred(interp_cmp(c, a, b)),
        (FirPrim::Cmp(c, None), _, _) => match args {
            [a, b] if c == FirCmp::Eq => pred(a == b),
            [a, b] if c == FirCmp::Ne => pred(a != b),
            [FirVal::Bool(a), FirVal::Bool(b)] => pred(interp_cmp(c, i128::from(*a), i128::from(*b))),
            _ => bad(op),
        },
        (FirPrim::Not, _, _) => match args {
            [FirVal::Bool(b)] => pred(!*b),
            _ => bad(op),
        },
        (FirPrim::AddOk(IntWidth::UInt128), Some((a, b)), _) => pred(a.cast_unsigned().checked_add(b.cast_unsigned()).is_some()),
        (FirPrim::AddOk(w), Some((a, b)), _) => pred(a.checked_add(b).is_some_and(|v| w.in_range(v))),
        (FirPrim::SubOk(IntWidth::UInt128), Some((a, b)), _) => pred(a.cast_unsigned().checked_sub(b.cast_unsigned()).is_some()),
        (FirPrim::SubOk(w), Some((a, b)), _) => pred(a.checked_sub(b).is_some_and(|v| w.in_range(v))),
        (FirPrim::MulOk(IntWidth::UInt128), Some((a, b)), _) => pred(a.cast_unsigned().checked_mul(b.cast_unsigned()).is_some()),
        (FirPrim::MulOk(w), Some((a, b)), _) => pred(a.checked_mul(b).is_some_and(|v| w.in_range(v))),
        (FirPrim::NegOk(w), _, Some(a)) => pred(a.checked_neg().is_some_and(|v| w.in_range(v))),
        (FirPrim::NonZero(_), _, Some(b)) => pred(b != 0),
        (FirPrim::DivOk(w), Some((a, b)), _) => pred(!(w.is_signed() && a == w.min_val() && b == -1)),
        (FirPrim::CountOk(w), _, Some(c)) => pred((0..i128::from(w.bit_width())).contains(&c)),
        (FirPrim::CastOk { from: IntWidth::UInt128, to }, _, Some(a)) => pred(to == IntWidth::UInt128 || (a >= 0 && to.in_range(a))),
        (FirPrim::CastOk { to, .. }, _, Some(a)) => pred(to.in_range(a)),
        (FirPrim::IndexOk(n), _, Some(i)) => pred(i >= 0 && i128::try_from(n).is_ok_and(|n| i < n)),
        _ => interp_prim_agg(op, args),
    }
}

/// Array, slice and `FIR` 3.2 sequence primitives (a sequence value is a `Slice`).
fn interp_prim_agg(op: FirPrim, args: &[FirVal]) -> Result<FirVal, Stop> {
    let idx = |i: &i128| usize::try_from(*i).ok();
    match (op, args) {
        (FirPrim::ArrayGet, [FirVal::Array(xs), FirVal::Int(i, _)]) | (FirPrim::SliceGet | FirPrim::SeqGet, [FirVal::Slice(xs), FirVal::Int(i, _)]) => {
            idx(i).and_then(|i| xs.get(i)).cloned().map_or_else(|| bad(op), Ok)
        }
        (FirPrim::ArraySet, [FirVal::Array(xs), FirVal::Int(i, _), v])
        | (FirPrim::SliceSet, [FirVal::Slice(xs), FirVal::Int(i, _), v]) => {
            let mut xs = xs.clone();
            match idx(i).and_then(|i| xs.get_mut(i)) {
                Some(slot) => *slot = v.clone(),
                None => return bad(op),
            }
            Ok(if op == FirPrim::SliceSet { FirVal::Slice(xs) } else { FirVal::Array(xs) })
        }
        (FirPrim::AsSlice, [FirVal::Array(xs)]) => Ok(FirVal::Slice(xs.clone())),
        // A sequence write out of range leaves it unchanged (the runtime returns `false`).
        (FirPrim::SeqSet, [FirVal::Slice(xs), FirVal::Int(i, _), v]) => {
            let mut xs = xs.clone();
            if let Some(slot) = idx(i).and_then(|i| xs.get_mut(i)) {
                *slot = v.clone();
            }
            Ok(FirVal::Slice(xs))
        }
        (FirPrim::SeqPush, [FirVal::Slice(xs), v]) => Ok(FirVal::Slice(xs.iter().chain(std::iter::once(v)).cloned().collect())),
        (FirPrim::SeqEq, [FirVal::Slice(a), FirVal::Slice(b)]) => Ok(FirVal::Bool(a == b)),
        (FirPrim::SliceLen | FirPrim::SeqLen, [FirVal::Slice(xs)]) => Ok(FirVal::Int(i128::try_from(xs.len()).unwrap_or(i128::MAX), IntWidth::Int64)),
        (FirPrim::SliceIndexOk | FirPrim::SeqIndexOk, [FirVal::Slice(xs), FirVal::Int(i, _)]) => Ok(FirVal::Bool(idx(i).is_some_and(|i| i < xs.len()))),
        (FirPrim::SubSliceOk | FirPrim::SeqSliceOk, [FirVal::Slice(xs), FirVal::Int(a, _), FirVal::Int(b, _)]) => {
            Ok(FirVal::Bool(matches!((idx(a), idx(b)), (Some(a), Some(b)) if a <= b && b <= xs.len())))
        }
        (FirPrim::SubSlice | FirPrim::SeqSlice, [FirVal::Slice(xs), FirVal::Int(a, _), FirVal::Int(b, _)]) => match (idx(a), idx(b)) {
            (Some(a), Some(b)) if a <= b && b <= xs.len() => Ok(FirVal::Slice(xs[a..b].to_vec())),
            _ => bad(op),
        },
        _ => bad(op),
    }
}

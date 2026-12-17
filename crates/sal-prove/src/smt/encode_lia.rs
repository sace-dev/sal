//! `QF_LIA` dialect for linear obligations (fast on Z3): every SAL integer is an exact
//! mathematical integer constrained to its width's range when declared. A checked operation's
//! exact value equals SAL's on every path where its side condition held (and a path where it
//! failed trapped), so `AddOk(w)` is simply `MIN <= a + b <= MAX`. Bitwise operations,
//! shifts, rotates, division and non-constant multiplication are outside this dialect: such
//! obligations fall back to [`super::encode_bv::BvDialect`]. A `Decimal` is its exact
//! fixed-point integer `value * 10^28` (see `sal_mir::fir::DEC_FIXED_SCALE`); only this dialect
//! encodes it, so `Decimal` owners go to Z3 alone.

use super::{Dialect, EncodeError, EncoderBugs, Leaf, LeafSort, SmtLogic, smt_cmp};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirPrim};

/// The linear-integer dialect.
#[derive(Debug, Clone, Copy, Default)]
pub struct LiaDialect;

/// Integer literal (`(- 5)` for negatives).
#[must_use]
pub fn lia_lit(v: i128) -> String {
    if v < 0 { format!("(- {})", v.unsigned_abs()) } else { v.to_string() }
}

/// `lo <= t <= hi`.
fn lia_in(t: &str, lo: i128, hi: impl std::fmt::Display) -> String {
    format!("(and (<= {} {t}) (<= {t} {}))", lia_lit(lo), hi)
}

/// `true` for an integer literal term (of any size).
pub(super) fn lia_is_lit(t: &str) -> bool {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit());
    digits(t) || t.strip_prefix("(- ").and_then(|r| r.strip_suffix(')')).is_some_and(digits)
}

/// `10^28`, the fixed-point unit of a `Decimal`.
const LIA_DEC_UNIT: &str = "10000000000000000000000000000";

/// The largest `Decimal128` coefficient, `10^34 - 1`.
const LIA_DEC_COEFF: &str = "9999999999999999999999999999999999";

/// `t` (a fixed-point `Decimal`) is a `Decimal128`: some `k <= 28` with `10^k | t` and
/// `|t / 10^k| <= 10^34 - 1` (`k` is `28 -` the scale of its normal form).
fn lia_dec_fits(t: &str) -> String {
    let c = LIA_DEC_COEFF;
    let mut alts = vec![format!("(and (<= (- {c}) {t}) (<= {t} {c}))")];
    for k in 1..=28 {
        let p = format!("1{}", "0".repeat(k));
        alts.push(format!("(and (= (mod {t} {p}) 0) (<= (- {c}) (div {t} {p})) (<= (div {t} {p}) {c}))"));
    }
    format!("(or {})", alts.join(" "))
}

// @sace-calls lia_in
// @sace-calls lia_is_lit
// @sace-calls smt_cmp
// @sace-calls lia_lit
fn lia_prim(op: FirPrim, args: &[Leaf]) -> Result<String, EncodeError> {
    let t: Vec<&str> = args.iter().map(|l| l.term.as_str()).collect();
    let linear_mul = |a: &str, b: &str| lia_is_lit(a) || lia_is_lit(b);
    Ok(match (op, t.as_slice()) {
        (FirPrim::Add(_), [a, b]) => format!("(+ {a} {b})"),
        (FirPrim::Sub(_), [a, b]) => format!("(- {a} {b})"),
        (FirPrim::Mul(_), [a, b]) if linear_mul(a, b) => format!("(* {a} {b})"),
        (FirPrim::Neg(_), [a]) => format!("(- {a})"),
        (FirPrim::Cast { .. }, [a]) => (*a).to_string(),
        (FirPrim::Cmp(c, Some(_)), [a, b]) => smt_cmp(c, ("<", "<=", ">", ">="), a, b),
        (FirPrim::Cmp(FirCmp::Eq, None), [a, b]) => format!("(= {a} {b})"),
        (FirPrim::Cmp(FirCmp::Ne, None), [a, b]) => format!("(not (= {a} {b}))"),
        (FirPrim::Not, [a]) => format!("(not {a})"),
        (FirPrim::AddOk(w), [a, b]) => lia_in(&format!("(+ {a} {b})"), w.min_val(), w.wide_max()),
        (FirPrim::SubOk(w), [a, b]) => lia_in(&format!("(- {a} {b})"), w.min_val(), w.wide_max()),
        (FirPrim::MulOk(w), [a, b]) if linear_mul(a, b) => lia_in(&format!("(* {a} {b})"), w.min_val(), w.wide_max()),
        (FirPrim::NegOk(w), [a]) => lia_in(&format!("(- {a})"), w.min_val(), w.wide_max()),
        (FirPrim::NonZero(_), [b]) => format!("(not (= {b} 0))"),
        (FirPrim::DivOk(w), [a, b]) if w.is_signed() => format!("(not (and (= {a} {}) (= {b} (- 1))))", lia_lit(w.min_val())),
        (FirPrim::DivOk(_), _) => "true".into(),
        (FirPrim::CountOk(w), [c]) => lia_in(c, 0, i128::from(w.bit_width()) - 1),
        (FirPrim::CastOk { to, .. }, [a]) => lia_in(a, to.min_val(), to.wide_max()),
        (FirPrim::IndexOk(n), [i]) => lia_in(i, 0, i128::try_from(n).unwrap_or(i128::MAX) - 1),
        (FirPrim::SliceIndexOk, [len, i]) => format!("(and (<= 0 {i}) (< {i} {len}))"),
        (FirPrim::DecAdd, [a, b]) => format!("(+ {a} {b})"),
        (FirPrim::DecSub, [a, b]) => format!("(- {a} {b})"),
        (FirPrim::DecNeg, [a]) => format!("(- {a})"),
        (FirPrim::DecMul, [a, b]) if linear_mul(a, b) => format!("(div (* {a} {b}) {LIA_DEC_UNIT})"),
        (FirPrim::DecFromInt(_), [a]) => format!("(* {a} {LIA_DEC_UNIT})"),
        (FirPrim::DecCmp(c), [a, b]) => smt_cmp(c, ("<", "<=", ">", ">="), a, b),
        (FirPrim::DecAddOk, [a, b]) => lia_dec_fits(&format!("(+ {a} {b})")),
        (FirPrim::DecSubOk, [a, b]) => lia_dec_fits(&format!("(- {a} {b})")),
        (FirPrim::DecMulOk, [a, b]) if linear_mul(a, b) => {
            format!("(and (= (mod (* {a} {b}) {LIA_DEC_UNIT}) 0) {})", lia_dec_fits(&format!("(div (* {a} {b}) {LIA_DEC_UNIT})")))
        }
        _ => return Err(format!("{op:?} is not linear-integer arithmetic")),
    })
}

impl Dialect for LiaDialect {
    fn logic(&self) -> SmtLogic {
        SmtLogic::Lia
    }

    fn int_sort(&self, _w: IntWidth) -> String {
        "Int".to_string()
    }

    fn lit(&self, v: i128, _w: IntWidth) -> String {
        lia_lit(v)
    }

    fn domain(&self, term: &str, w: IntWidth) -> Option<String> {
        Some(lia_in(term, w.min_val(), w.wide_max()))
    }

    fn index64(&self, term: &str, _w: IntWidth) -> String {
        term.to_string()
    }

    // @sace-calls lia_prim
    fn prim(&self, op: FirPrim, args: &[Leaf], _bugs: EncoderBugs) -> Result<String, EncodeError> {
        if args.iter().any(|l| matches!(l.sort, LeafSort::Arr(_))) {
            return Err("array operand in a scalar primitive".into());
        }
        lia_prim(op, args)
    }

    // @sace-calls lia_is_lit
    fn dec_lit(&self, fixed: &str) -> Result<String, EncodeError> {
        let lit = fixed.strip_prefix('-').map_or_else(|| fixed.to_string(), |d| format!("(- {d})"));
        if lia_is_lit(&lit) { Ok(lit) } else { Err(format!("bad `Decimal` literal `{fixed}`")) }
    }

    // @sace-calls lia_dec_fits
    fn dec_domain(&self, term: &str) -> Option<String> {
        Some(lia_dec_fits(term))
    }
}

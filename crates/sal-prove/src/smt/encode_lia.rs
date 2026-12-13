//! `QF_LIA` dialect for linear obligations (fast on Z3): every SAL integer is an exact
//! mathematical integer constrained to its width's range when declared. A checked operation's
//! exact value equals SAL's on every path where its side condition held (and a path where it
//! failed trapped), so `AddOk(w)` is simply `MIN <= a + b <= MAX`. Bitwise operations,
//! shifts, rotates, division and non-constant multiplication are outside this dialect: such
//! obligations fall back to [`super::encode_bv::BvDialect`].

use super::{Dialect, EncodeError, EncoderBugs, Leaf, LeafSort, SmtLogic};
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

/// `true` for an integer literal term.
fn lia_is_lit(t: &str) -> bool {
    t.parse::<i128>().is_ok() || (t.starts_with("(- ") && t.trim_start_matches("(- ").trim_end_matches(')').parse::<u128>().is_ok())
}

fn lia_cmp(op: FirCmp, a: &str, b: &str) -> String {
    match op {
        FirCmp::Eq => format!("(= {a} {b})"),
        FirCmp::Ne => format!("(not (= {a} {b}))"),
        FirCmp::Lt => format!("(< {a} {b})"),
        FirCmp::Le => format!("(<= {a} {b})"),
        FirCmp::Gt => format!("(> {a} {b})"),
        FirCmp::Ge => format!("(>= {a} {b})"),
    }
}

// @sace-calls lia_in
// @sace-calls lia_is_lit
// @sace-calls lia_cmp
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
        (FirPrim::Cmp(c, Some(_)), [a, b]) => lia_cmp(c, a, b),
        (FirPrim::Cmp(FirCmp::Eq, None), [a, b]) => format!("(= {a} {b})"),
        (FirPrim::Cmp(FirCmp::Ne, None), [a, b]) => format!("(not (= {a} {b}))"),
        (FirPrim::Not, [a]) => format!("(not {a})"),
        (FirPrim::AddOk(w), [a, b]) => lia_in(&format!("(+ {a} {b})"), w.min_val(), crate::tier0_iv::Iv::of_width(w).hi),
        (FirPrim::SubOk(w), [a, b]) => lia_in(&format!("(- {a} {b})"), w.min_val(), crate::tier0_iv::Iv::of_width(w).hi),
        (FirPrim::MulOk(w), [a, b]) if linear_mul(a, b) => lia_in(&format!("(* {a} {b})"), w.min_val(), crate::tier0_iv::Iv::of_width(w).hi),
        (FirPrim::NegOk(w), [a]) => lia_in(&format!("(- {a})"), w.min_val(), crate::tier0_iv::Iv::of_width(w).hi),
        (FirPrim::NonZero(_), [b]) => format!("(not (= {b} 0))"),
        (FirPrim::DivOk(w), [a, b]) if w.is_signed() => format!("(not (and (= {a} {}) (= {b} (- 1))))", lia_lit(w.min_val())),
        (FirPrim::DivOk(_), _) => "true".into(),
        (FirPrim::CountOk(w), [c]) => lia_in(c, 0, i128::from(w.bit_width()) - 1),
        (FirPrim::CastOk { to, .. }, [a]) => lia_in(a, to.min_val(), crate::tier0_iv::Iv::of_width(to).hi),
        (FirPrim::IndexOk(n), [i]) => lia_in(i, 0, i128::try_from(n).unwrap_or(i128::MAX) - 1),
        (FirPrim::SliceIndexOk, [len, i]) => format!("(and (<= 0 {i}) (< {i} {len}))"),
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
        Some(lia_in(term, w.min_val(), crate::tier0_iv::Iv::of_width(w).hi))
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
}

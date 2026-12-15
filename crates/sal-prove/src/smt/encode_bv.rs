//! `QF_ABV` dialect: every SAL integer is an exact two's-complement bit-vector of its width,
//! so the encoding needs no solver-specific extension and runs on both Bitwuzla and Z3:
//!
//! * overflow side conditions extend operands to `w + 1` bits (add / sub) or `2w` bits (mul)
//!   and compare with the extended wrapped result;
//! * signed `/` and `%` are `bvsdiv` / `bvsrem` (truncating, like SAL), and `DivOk` rules out
//!   `MIN / -1`;
//! * a shift / rotate count is guarded by `CountOk` (`0 <= c < width`), never taken modulo
//!   the width; casts sign- / zero-extend or extract.

use super::{Dialect, EncodeError, EncoderBugs, Leaf, LeafSort, SmtLogic};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirPrim};

/// The bit-vector dialect.
#[derive(Debug, Clone, Copy, Default)]
pub struct BvDialect;

/// Bit-vector literal of `v` in `bits` bits (two's complement).
#[must_use]
pub fn bv_lit(v: i128, bits: u32) -> String {
    let m = v.cast_unsigned() & (u128::MAX >> (128 - bits));
    format!("(_ bv{m} {bits})")
}

/// `popCount` of the `bits`-wide term `a`: its zero-extended bits summed as a balanced tree
/// of binary 64-bit `bvadd`s (depth `log2(bits)`).
fn bv_popcount(a: &str, bits: u32) -> String {
    let mut terms: Vec<String> = (0..bits).map(|i| format!("((_ zero_extend 63) ((_ extract {i} {i}) {a}))")).collect();
    while terms.len() > 1 {
        terms = terms.chunks(2).map(|p| if let [l, r] = p { format!("(bvadd {l} {r})") } else { p.concat() }).collect();
    }
    terms.concat()
}

fn bv_width(l: &Leaf) -> Result<IntWidth, EncodeError> {
    if let LeafSort::Int(w) = l.sort { Ok(w) } else { Err("bit-vector operand expected".into()) }
}

/// `term` (of width `from`) converted to `to_bits` bits (sign- or zero-extended, or truncated).
fn bv_resize(term: &str, from: IntWidth, to_bits: u32) -> String {
    let fb = from.bit_width();
    match fb.cmp(&to_bits) {
        std::cmp::Ordering::Equal => term.to_string(),
        std::cmp::Ordering::Less if from.is_signed() => format!("((_ sign_extend {}) {term})", to_bits - fb),
        std::cmp::Ordering::Less => format!("((_ zero_extend {}) {term})", to_bits - fb),
        std::cmp::Ordering::Greater => format!("((_ extract {} 0) {term})", to_bits - 1),
    }
}

/// `a op b` fits `w`, by extension to `extra` more bits.
fn bv_fits(op: &str, a: &str, b: &str, w: IntWidth, extra: u32) -> String {
    let n = w.bit_width();
    let ext = if w.is_signed() { "sign_extend" } else { "zero_extend" };
    let wide = format!("({op} ((_ {ext} {extra}) {a}) ((_ {ext} {extra}) {b}))");
    if w.is_signed() {
        format!("(= {wide} ((_ sign_extend {extra}) ({op} {a} {b})))")
    } else {
        format!("(= ((_ extract {} {n}) {wide}) (_ bv0 {extra}))", n + extra - 1)
    }
}

// @sace-calls smt_and
/// `lo <= v <= hi` for `v` of width `w` (bounds clamped to `w`; trivially true halves dropped).
fn bv_in(v: &str, w: IntWidth, lo: i128, hi: i128) -> String {
    let (lo, hi) = (lo.max(w.min_val()), hi.min(w.max_val()));
    if lo > hi {
        return "false".into();
    }
    let n = w.bit_width();
    let (ge, le) = if w.is_signed() { ("bvsge", "bvsle") } else { ("bvuge", "bvule") };
    let mut parts = Vec::new();
    if lo > w.min_val() {
        parts.push(format!("({ge} {v} {})", bv_lit(lo, n)));
    }
    if w == IntWidth::UInt128 || hi < w.max_val() {
        parts.push(format!("({le} {v} {})", bv_lit(hi, n)));
    }
    super::flatten::smt_and(&parts)
}

/// The planted Euclidean (floor-style) signed division / remainder.
#[allow(clippy::many_single_char_names)]
fn bv_euclid(div: bool, a: &str, b: &str, n: u32) -> String {
    let (q, r) = (format!("(bvsdiv {a} {b})"), format!("(bvsrem {a} {b})"));
    let neg = format!("(bvslt {r} (_ bv0 {n}))");
    let pos_b = format!("(bvsgt {b} (_ bv0 {n}))");
    if div {
        format!("(ite {neg} (ite {pos_b} (bvsub {q} (_ bv1 {n})) (bvadd {q} (_ bv1 {n}))) {q})")
    } else {
        format!("(ite {neg} (ite {pos_b} (bvadd {r} {b}) (bvsub {r} {b})) {r})")
    }
}

/// Comparison `op` on bit-vectors (`signed` picks `bvs*`).
fn bv_cmp(op: FirCmp, signed: bool, a: &str, b: &str) -> String {
    let s = if signed { "s" } else { "u" };
    match op {
        FirCmp::Eq => format!("(= {a} {b})"),
        FirCmp::Ne => format!("(not (= {a} {b}))"),
        FirCmp::Lt => format!("(bv{s}lt {a} {b})"),
        FirCmp::Le => format!("(bv{s}le {a} {b})"),
        FirCmp::Gt => format!("(bv{s}gt {a} {b})"),
        FirCmp::Ge => format!("(bv{s}ge {a} {b})"),
    }
}

// @sace-calls bv_resize
/// `0 <= i < len` for an index `i` of width `iw` and a slice length `len` (`Int64`), exact on
/// every value: both are extended (never truncated) to `w = max(width(iw), 64)` bits by their
/// own signedness, which is the `w + 1`-bit signed comparison folded into `w` bits — a signed
/// index compares signed, an unsigned one (never negative) unsigned against a non-negative
/// `len`. So `UInt64::MAX` is out of bounds of every slice and a 128-bit `2^64` is never `0`.
fn bv_slice_index_ok(len: &str, i: &str, iw: IntWidth) -> String {
    let w = iw.bit_width().max(64);
    let (i, len) = (bv_resize(i, iw, w), bv_resize(len, IntWidth::Int64, w));
    let zero = format!("(_ bv0 {w})");
    if iw.is_signed() {
        format!("(and (bvsge {i} {zero}) (bvslt {i} {len}))")
    } else {
        format!("(and (bvsge {len} {zero}) (bvult {i} {len}))")
    }
}

// @sace-calls smt_and
// @sace-calls bv_width
// @sace-calls bv_resize
// @sace-calls bv_slice_index_ok
// @sace-calls bv_fits
// @sace-calls bv_in
// @sace-calls bv_euclid
// @sace-calls bv_cmp
// @sace-calls bv_lit
// @sace-calls bv_popcount
#[allow(clippy::many_single_char_names)]
fn bv_prim(op: FirPrim, args: &[Leaf], bugs: EncoderBugs) -> Result<String, EncodeError> {
    let t: Vec<&str> = args.iter().map(|l| l.term.as_str()).collect();
    let bin = |name: &str| match t.as_slice() {
        [a, b] => Ok(format!("({name} {a} {b})")),
        _ => Err(format!("{name} arity")),
    };
    let count = |w: IntWidth| -> Result<String, EncodeError> {
        let c = args.get(1).ok_or("shift count")?;
        let k = bv_resize(&c.term, bv_width(c)?, w.bit_width());
        Ok(if bugs.mod_width_shift { format!("(bvurem {k} {})", bv_lit(i128::from(w.bit_width()), w.bit_width())) } else { k })
    };
    Ok(match (op, t.as_slice()) {
        (FirPrim::Add(_), _) => bin("bvadd")?,
        (FirPrim::Sub(_), _) => bin("bvsub")?,
        (FirPrim::Mul(_), _) => bin("bvmul")?,
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Add, _), _) => bin("bvadd")?,
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Sub, _), _) => bin("bvsub")?,
        (FirPrim::Wrap(sal_mir::mir::WrapOp::Mul, _), _) => bin("bvmul")?,
        (FirPrim::Div(w), [a, b]) if w.is_signed() && bugs.euclid_div => bv_euclid(true, a, b, w.bit_width()),
        (FirPrim::Rem(w), [a, b]) if w.is_signed() && bugs.euclid_div => bv_euclid(false, a, b, w.bit_width()),
        (FirPrim::Div(w), _) => bin(if w.is_signed() { "bvsdiv" } else { "bvudiv" })?,
        (FirPrim::Rem(w), _) => bin(if w.is_signed() { "bvsrem" } else { "bvurem" })?,
        (FirPrim::Neg(_), [a]) => format!("(bvneg {a})"),
        (FirPrim::BitAnd(_), _) => bin("bvand")?,
        (FirPrim::BitOr(_), _) => bin("bvor")?,
        (FirPrim::BitXor(_), _) => bin("bvxor")?,
        (FirPrim::BitNot(_), [a]) => format!("(bvnot {a})"),
        (FirPrim::Shl(w), [a, _]) => format!("(bvshl {a} {})", count(w)?),
        (FirPrim::Shr(w), [a, _]) => format!("({} {a} {})", if w.is_signed() { "bvashr" } else { "bvlshr" }, count(w)?),
        (FirPrim::RotL(w) | FirPrim::RotR(w), [a, _]) => {
            let (k, n) = (count(w)?, w.bit_width());
            let back = format!("(bvsub {} {k})", bv_lit(i128::from(n), n));
            let (first, second) = if matches!(op, FirPrim::RotL(_)) { ("bvshl", "bvlshr") } else { ("bvlshr", "bvshl") };
            format!("(bvor ({first} {a} {k}) ({second} {a} {back}))")
        }
        (FirPrim::BitCount(kind, w), [a]) => {
            use sal_mir::mir::BitCount;
            match kind {
                BitCount::Ones => bv_popcount(a, w.bit_width()),
                BitCount::Leading | BitCount::Trailing => {
                    // Outermost test is the first bit scanned. No set bit yields N.
                    let bits = w.bit_width();
                    (0..bits).rev().fold(bv_lit(i128::from(bits), 64), |rest, n| {
                        let i = if kind == BitCount::Leading { bits - 1 - n } else { n };
                        format!("(ite (= ((_ extract {i} {i}) {a}) #b1) (_ bv{n} 64) {rest})")
                    })
                }
            }
        }
        (FirPrim::Cast { from, to }, [a]) if from.is_signed() == to.is_signed() || from.bit_width() != to.bit_width() => bv_resize(a, from, to.bit_width()),
        (FirPrim::Cast { .. }, [a]) => (*a).to_string(),
        (FirPrim::Cmp(c, Some(w)), [a, b]) => bv_cmp(c, w.is_signed(), a, b),
        (FirPrim::Cmp(FirCmp::Eq, None), [a, b]) => format!("(= {a} {b})"),
        (FirPrim::Cmp(FirCmp::Ne, None), [a, b]) => format!("(not (= {a} {b}))"),
        (FirPrim::Not, [a]) => format!("(not {a})"),
        (FirPrim::AddOk(w), [a, b]) => bv_fits("bvadd", a, b, w, 1),
        (FirPrim::SubOk(w), [a, b]) if w.is_signed() => bv_fits("bvsub", a, b, w, 1),
        (FirPrim::SubOk(_), [a, b]) => format!("(bvuge {a} {b})"),
        (FirPrim::MulOk(w), [a, b]) => bv_fits("bvmul", a, b, w, w.bit_width()),
        (FirPrim::NegOk(w), [a]) if w.is_signed() => format!("(not (= {a} {}))", bv_lit(w.min_val(), w.bit_width())),
        (FirPrim::NegOk(w), [a]) => format!("(= {a} {})", bv_lit(0, w.bit_width())),
        (FirPrim::NonZero(w), [b]) => format!("(not (= {b} {}))", bv_lit(0, w.bit_width())),
        (FirPrim::DivOk(w), [a, b]) if w.is_signed() => {
            let n = w.bit_width();
            format!("(not (and (= {a} {}) (= {b} {})))", bv_lit(w.min_val(), n), bv_lit(-1, n))
        }
        (FirPrim::DivOk(_), _) => "true".into(),
        (FirPrim::CountOk(_), [_]) if bugs.mod_width_shift => "true".into(),
        (FirPrim::CountOk(w), [c]) => bv_in(c, bv_width(&args[0])?, 0, i128::from(w.bit_width()) - 1),
        (FirPrim::CastOk { from, to: IntWidth::UInt128 }, [a]) => {
            if from.is_signed() { format!("(bvsge {a} {})", bv_lit(0, from.bit_width())) } else { "true".into() }
        }
        (FirPrim::CastOk { from, to }, [a]) => bv_in(a, from, to.min_val(), to.max_val()),
        (FirPrim::IndexOk(n), [i]) => bv_in(i, bv_width(&args[0])?, 0, i128::try_from(n).unwrap_or(i128::MAX) - 1),
        (FirPrim::SliceIndexOk, [len, i]) => bv_slice_index_ok(len, i, bv_width(&args[1])?),
        _ => return Err(format!("{op:?} is not a bit-vector scalar primitive")),
    })
}

impl Dialect for BvDialect {
    fn logic(&self) -> SmtLogic {
        SmtLogic::Bv
    }

    fn int_sort(&self, w: IntWidth) -> String {
        format!("(_ BitVec {})", w.bit_width())
    }

    fn lit(&self, v: i128, w: IntWidth) -> String {
        bv_lit(v, w.bit_width())
    }

    fn domain(&self, _term: &str, _w: IntWidth) -> Option<String> {
        None
    }

    fn index64(&self, term: &str, w: IntWidth) -> String {
        bv_resize(term, w, 64)
    }

    // @sace-calls bv_prim
    fn prim(&self, op: FirPrim, args: &[Leaf], bugs: EncoderBugs) -> Result<String, EncodeError> {
        bv_prim(op, args, bugs)
    }
}

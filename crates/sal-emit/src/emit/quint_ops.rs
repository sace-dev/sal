//! `FIR` primitives as Quint expressions for `sal emit quint`, and the runtime helpers they use.
//!
//! Integers are unbounded Quint `int`s. A checked operation (`+`, `-`, `*`, unary `-`, `/`,
//! narrowing casts) sits under the `FIR` check of its side condition, so it is emitted as the
//! exact mathematical operation exactly when an enclosing check proves it in range; otherwise
//! (and for SAL's explicit wrapping operators) the result is wrapped into the width, matching
//! `FIR`'s total two's-complement semantics. Division and shifts never use Quint's `/` on a
//! negative operand (its rounding differs between the simulator and Apalache).

use super::quint_types::{quint_in_range, quint_in_range_def};
use super::{EmitError, QuintHelper, quint_unsupported};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirExpr, FirLit, FirPrim};
use sal_mir::mir::{BitCount, WrapOp};
use std::collections::BTreeSet;

/// Bracket depth after each character of `s` (string literals excluded), or `None` once a
/// closing bracket has no opener.
fn quint_depths(s: &str) -> Option<Vec<i32>> {
    let (mut depth, mut quoted, mut out) = (0i32, false, Vec::with_capacity(s.len()));
    for c in s.chars() {
        match c {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth -= 1,
            _ => {}
        }
        if depth < 0 {
            return None;
        }
        out.push(depth);
    }
    Some(out)
}

/// `true` when `needle` (starting with a space) occurs outside every bracket of `s`.
fn quint_top_level(s: &str, needle: &str) -> bool {
    let Some(depths) = quint_depths(s) else { return false };
    s.char_indices().zip(depths).any(|((i, _), d)| d == 0 && s[i..].starts_with(needle))
}

/// `s` as an operand of `and` / `or` (`op`): parenthesized only when a looser operator, an
/// `if` or a `match` is outermost.
pub(super) fn quint_logic(s: &str, op: &str) -> String {
    let looser: &[&str] = if op == "and" { &[" or ", " implies ", " iff "] } else { &[" implies ", " iff "] };
    let wrap = s.starts_with("if ") || s.starts_with("match ") || looser.iter().any(|n| quint_top_level(s, n));
    if wrap { format!("({s})") } else { s.to_string() }
}

/// The negation of Boolean term `s` (`not(x)` negates to `x`).
// @sace-calls quint_flip_cmp
// @sace-calls quint_depths
pub(super) fn quint_negate(s: &str) -> String {
    match s.strip_prefix("not(").and_then(|r| r.strip_suffix(')')) {
        Some(inner) if quint_depths(inner).is_some_and(|d| d.last().is_none_or(|x| *x == 0)) => inner.to_string(),
        _ => quint_flip_cmp(s).unwrap_or_else(|| format!("not({s})")),
    }
}

/// `s` with its single outermost comparison flipped (`b != 0` → `b == 0`), when that is
/// all `s` is.
fn quint_flip_cmp(s: &str) -> Option<String> {
    const FLIP: [(&str, &str); 6] = [(" == ", " != "), (" != ", " == "), (" < ", " >= "), (" >= ", " < "), (" > ", " <= "), (" <= ", " > ")];
    let logic = [" and ", " or ", " implies ", " iff "].iter().any(|n| quint_top_level(s, n));
    if logic || s.starts_with("if ") || s.starts_with("match ") || s.contains('"') {
        return None;
    }
    let depths = quint_depths(s)?;
    let hits: Vec<(usize, &str, &str)> = s
        .char_indices()
        .zip(depths)
        .filter(|(_, d)| *d == 0)
        .flat_map(|((i, _), _)| FLIP.iter().filter(move |(from, _)| s[i..].starts_with(from)).map(move |(from, to)| (i, *from, *to)))
        .collect();
    let [(i, from, to)] = hits.as_slice() else { return None };
    Some(format!("{}{to}{}", &s[..*i], &s[*i + from.len()..]))
}

/// `s` parenthesized unless it is already atomic (a name, a non-negative literal, a call, an
/// index, a field access or a bracketed / parenthesized whole).
pub(super) fn quint_atom(s: &str) -> String {
    let bare = !s.is_empty()
        && !s.starts_with('-')
        && !s.starts_with("if ")
        && !s.starts_with("match ")
        && quint_depths(s).is_some_and(|d| s.chars().zip(d).all(|(c, d)| d > 0 || !c.is_whitespace()));
    if bare { s.to_string() } else { format!("({s})") }
}

fn quint_bounds(w: IntWidth) -> (String, String) {
    if w.is_signed() { (w.min_val().to_string(), w.max_val().to_string()) } else { ("0".to_string(), w.max_u128().to_string()) }
}

/// `x` wrapped into the range of `w`.
fn quint_wrap(uses: &mut BTreeSet<QuintHelper>, x: &str, w: IntWidth) -> String {
    uses.insert(QuintHelper::Wrap);
    let (lo, hi) = quint_bounds(w);
    format!("salWrap({x}, {lo}, {hi})")
}

/// `exact` when the check `guard(args)` encloses it, else `exact` wrapped into `w`.
fn quint_guarded(uses: &mut BTreeSet<QuintHelper>, guards: &[FirExpr], guard: FirPrim, args: &[FirExpr], exact: String, w: IntWidth) -> String {
    let wanted = FirExpr::Prim { op: guard, args: args.to_vec() };
    if guards.contains(&wanted) { exact } else { quint_wrap(uses, &exact, w) }
}

fn quint_cmp(c: FirCmp) -> &'static str {
    match c {
        FirCmp::Eq => "==",
        FirCmp::Ne => "!=",
        FirCmp::Lt => "<",
        FirCmp::Le => "<=",
        FirCmp::Gt => ">",
        FirCmp::Ge => ">=",
    }
}

/// `op(args)` given each argument already rendered (`a`); `guards` are the enclosing checks.
// @sace-calls quint_guarded
// @sace-calls quint_wrap
// @sace-calls quint_in_range
pub(super) fn quint_prim(uses: &mut BTreeSet<QuintHelper>, guards: &[FirExpr], op: FirPrim, args: &[FirExpr], a: &[String]) -> Result<String, EmitError> {
    let at = |i: usize| a.get(i).map(|s| quint_atom(s)).ok_or_else(|| quint_unsupported(format!("malformed `{op:?}`")));
    let bin = |o: &str| -> Result<String, EmitError> { Ok(format!("{} {o} {}", at(0)?, at(1)?)) };
    let mut range = |w: IntWidth, x: String| {
        uses.insert(QuintHelper::InRange(w));
        format!("{}({x})", quint_in_range(w))
    };
    let bits = |w: IntWidth| w.bit_width();
    Ok(match op {
        FirPrim::Add(w) => quint_guarded(uses, guards, FirPrim::AddOk(w), args, bin("+")?, w),
        FirPrim::Sub(w) => quint_guarded(uses, guards, FirPrim::SubOk(w), args, bin("-")?, w),
        FirPrim::Mul(w) => quint_guarded(uses, guards, FirPrim::MulOk(w), args, bin("*")?, w),
        FirPrim::Neg(w) => quint_guarded(uses, guards, FirPrim::NegOk(w), args, format!("-{}", at(0)?), w),
        FirPrim::Wrap(o, w) => {
            let sym = match o { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
            quint_wrap(uses, &bin(sym)?, w)
        }
        FirPrim::Div(w) => {
            uses.insert(QuintHelper::Quot);
            let q = format!("salQuot({}, {})", at(0)?, at(1)?);
            if w.is_signed() { quint_guarded(uses, guards, FirPrim::DivOk(w), args, q, w) } else { q }
        }
        FirPrim::Rem(_) => {
            uses.insert(QuintHelper::Rem);
            format!("salRem({}, {})", at(0)?, at(1)?)
        }
        FirPrim::BitAnd(w) | FirPrim::BitOr(w) | FirPrim::BitXor(w) => {
            uses.insert(QuintHelper::BitOp);
            let code = match op { FirPrim::BitAnd(_) => 0, FirPrim::BitOr(_) => 1, _ => 2 };
            format!("salBitOp({}, {}, {}, {}, {code})", at(0)?, at(1)?, bits(w), w.is_signed())
        }
        FirPrim::BitNot(w) if w.is_signed() => format!("-{} - 1", at(0)?),
        FirPrim::BitNot(w) => format!("{} - {}", w.max_u128(), at(0)?),
        FirPrim::Shl(w) => quint_wrap(uses, &format!("{} * (2^{})", at(0)?, at(1)?), w),
        FirPrim::Shr(w) if w.is_signed() => {
            uses.insert(QuintHelper::FloorDiv);
            format!("salFloorDiv({}, 2^{})", at(0)?, at(1)?)
        }
        FirPrim::Shr(_) => format!("{} / (2^{})", at(0)?, at(1)?),
        FirPrim::RotL(w) | FirPrim::RotR(w) => {
            uses.insert(QuintHelper::Rot);
            let n = bits(w);
            let k = if matches!(op, FirPrim::RotL(_)) { at(1)? } else { format!("({n} - {}) % {n}", at(1)?) };
            format!("salRotl({}, {k}, {n}, {})", at(0)?, w.is_signed())
        }
        FirPrim::BitCount(kind, w) => {
            uses.insert(QuintHelper::BitCount);
            let code = match kind { BitCount::Ones => 0, BitCount::Leading => 1, BitCount::Trailing => 2 };
            format!("salBitCount({}, {}, {code})", at(0)?, bits(w))
        }
        FirPrim::Cast { from, to } if IntWidth::can_widen(from, to) => a.first().cloned().unwrap_or_default(),
        FirPrim::Cast { from, to } => quint_guarded(uses, guards, FirPrim::CastOk { from, to }, args, at(0)?, to),
        FirPrim::Cmp(FirCmp::Lt, None) => format!("not({}) and {}", at(0)?, at(1)?),
        FirPrim::Cmp(FirCmp::Le, None) => format!("not({}) or {}", at(0)?, at(1)?),
        FirPrim::Cmp(FirCmp::Gt, None) => format!("{} and not({})", at(0)?, at(1)?),
        FirPrim::Cmp(FirCmp::Ge, None) => format!("{} or not({})", at(0)?, at(1)?),
        FirPrim::Cmp(c, _) => bin(quint_cmp(c))?,
        FirPrim::Not => format!("not({})", a.first().cloned().unwrap_or_default()),
        FirPrim::AddOk(w) => range(w, bin("+")?),
        FirPrim::SubOk(w) => range(w, bin("-")?),
        FirPrim::MulOk(w) => range(w, bin("*")?),
        FirPrim::NegOk(w) => range(w, format!("-{}", at(0)?)),
        FirPrim::CastOk { to, .. } => range(to, a.first().cloned().unwrap_or_default()),
        FirPrim::NonZero(_) => format!("{} != 0", at(0)?),
        FirPrim::DivOk(w) if w.is_signed() => format!("not({} == {} and {} == -1)", at(0)?, w.min_val(), at(1)?),
        FirPrim::DivOk(_) => "true".to_string(),
        FirPrim::CountOk(w) => format!("0 <= {0} and {0} < {1}", at(0)?, bits(w)),
        FirPrim::IndexOk(len) => format!("0 <= {0} and {0} < {len}", at(0)?),
        FirPrim::ArrayGet => format!("{}[{}]", at(0)?, a.get(1).cloned().unwrap_or_default()),
        FirPrim::ArraySet => format!("{}.replaceAt({}, {})", at(0)?, a.get(1).cloned().unwrap_or_default(), a.get(2).cloned().unwrap_or_default()),
        FirPrim::AsSlice | FirPrim::SliceLen | FirPrim::SliceIndexOk | FirPrim::SliceGet | FirPrim::SliceSet | FirPrim::SubSliceOk | FirPrim::SubSlice => {
            return Err(quint_unsupported("`Slice` views (borrowed, runtime-length)"));
        }
        FirPrim::DecAdd | FirPrim::DecSub | FirPrim::DecMul | FirPrim::DecNeg | FirPrim::DecFromInt(_) | FirPrim::DecCmp(_) | FirPrim::DecAddOk | FirPrim::DecSubOk | FirPrim::DecMulOk => {
            return Err(quint_unsupported("`Decimal` (no exact Quint model of Decimal128)"));
        }
        FirPrim::SeqLen | FirPrim::SeqIndexOk | FirPrim::SeqGet | FirPrim::SeqSet | FirPrim::SeqPush | FirPrim::SeqSliceOk | FirPrim::SeqSlice | FirPrim::SeqEq => {
            return Err(quint_unsupported("`List` / `Bytes` / `String` sequences (no Quint model yet)"));
        }
        FirPrim::LoopNext | FirPrim::LoopBreak | FirPrim::LoopReturn => return Err(quint_unsupported("a loop step outside a loop body")),
    })
}

const QUINT_RESULT: &str = "  // A computation that can fail a SAL check; `SalFault` names the failed obligation site.
  type SalR[a] = | SalOk(a) | SalFault(str)
";

const QUINT_WRAP: &str = "  // Two's-complement wrap of `x` into `lo..hi` (SAL's explicit wrapping operators).
  pure def salWrap(x: int, lo: int, hi: int): int = {
    val salM = hi - lo + 1
    ((x - lo) % salM + salM) % salM + lo
  }
";

const QUINT_QUOT: &str = "  // Truncating division (SAL semantics; Quint's `/` only ever sees non-negative operands).
  pure def salQuot(a: int, b: int): int =
    if (b == 0) 0
    else {
      val salQ = (if (a < 0) -a else a) / (if (b < 0) -b else b)
      if ((a < 0) == (b < 0)) salQ else -salQ
    }
";

const QUINT_REM: &str = "  pure def salRem(a: int, b: int): int = a - b * salQuot(a, b)
";

const QUINT_FLOOR_DIV: &str = "  // Floor division by `m > 0` (arithmetic shift right).
  pure def salFloorDiv(a: int, m: int): int = if (a >= 0) a / m else -((m - 1 - a) / m)
";

const QUINT_BITS: &str = "  // The `bits`-bit two's-complement pattern of `x` as a natural number, and back.
  pure def salToBits(x: int, bits: int): int = if (x < 0) x + 2^bits else x
  pure def salOfBits(u: int, bits: int, signed: bool): int = if (signed and u >= 2^(bits - 1)) u - 2^bits else u
";

const QUINT_BIT_OP: &str = "  // Bitwise `and` (op 0), `or` (1) and `xor` (2) of two `bits`-bit patterns.
  pure def salBitOp(a: int, b: int, bits: int, signed: bool, op: int): int = {
    val salR = range(0, bits).foldl((0, 1, salToBits(a, bits), salToBits(b, bits)), (salAcc, salI) => {
      val salX = salAcc._3 % 2
      val salY = salAcc._4 % 2
      val salZ = if (op == 0) salX * salY else if (op == 1) (if (salX + salY > 0) 1 else 0) else (salX + salY) % 2
      (salAcc._1 + salZ * salAcc._2, salAcc._2 * 2, salAcc._3 / 2, salAcc._4 / 2)
    })
    salOfBits(salR._1, bits, signed)
  }
";

const QUINT_ROT: &str = "  // Rotate the `bits`-bit pattern of `a` left by `k` (`0 <= k < bits`).
  pure def salRotl(a: int, k: int, bits: int, signed: bool): int = {
    val salU = salToBits(a, bits)
    salOfBits((salU * 2^k) % 2^bits + salU / 2^(bits - k), bits, signed)
  }
";

const QUINT_BIT_COUNT: &str = "  // Ones (kind 0), leading zeros (1) and trailing zeros (2) of a `bits`-bit pattern.
  pure def salBitCount(a: int, bits: int, kind: int): int = {
    val salU = salToBits(a, bits)
    val salR = range(0, bits).foldl((0, 0, 0, true), (salAcc, salI) => {
      val salB = (salU / 2^salI) % 2
      (salAcc._1 + salB, if (salB == 1) salI + 1 else salAcc._2,
       if (salAcc._4 and salB == 0) salAcc._3 + 1 else salAcc._3, salAcc._4 and salB == 0)
    })
    if (kind == 0) salR._1 else if (kind == 1) bits - salR._2 else salR._3
  }
";

const QUINT_CLAUSE: &str = "  // \"\" when contract clause `c` holds, else the failed site (or the clause's own fault).
  pure def salClause(c: SalR[bool], site: str): str = match c { | SalOk(salB) => if (salB) \"\" else site | SalFault(salF) => salF }
";

/// The runtime prelude: every helper in `uses` (and the helpers those need), in a fixed order.
// @sace-calls quint_in_range_def
pub(super) fn quint_prelude(uses: &BTreeSet<QuintHelper>) -> String {
    let has = |h: QuintHelper| uses.contains(&h);
    let bits = has(QuintHelper::BitOp) || has(QuintHelper::Rot) || has(QuintHelper::BitCount);
    let mut out = String::new();
    if has(QuintHelper::Result) || has(QuintHelper::Clause) {
        out.push_str(QUINT_RESULT);
    }
    for h in uses {
        if let QuintHelper::InRange(w) = h {
            out.push_str(&quint_in_range_def(*w));
        }
    }
    let parts = [
        (has(QuintHelper::Wrap), QUINT_WRAP),
        (has(QuintHelper::Quot) || has(QuintHelper::Rem), QUINT_QUOT),
        (has(QuintHelper::Rem), QUINT_REM),
        (has(QuintHelper::FloorDiv), QUINT_FLOOR_DIV),
        (bits, QUINT_BITS),
        (has(QuintHelper::BitOp), QUINT_BIT_OP),
        (has(QuintHelper::Rot), QUINT_ROT),
        (has(QuintHelper::BitCount), QUINT_BIT_COUNT),
        (has(QuintHelper::Clause), QUINT_CLAUSE),
    ];
    for (used, text) in parts {
        if used {
            out.push_str(text);
        }
    }
    out
}

/// `true` for a check condition that holds for constant operands (`4 != 0`, `x / 4` cannot
/// overflow, a literal index in bounds, ...): the check is omitted, but still guards.
pub(super) fn quint_const_true(cond: &FirExpr) -> bool {
    let lit = |e: &FirExpr| if let FirExpr::Lit(FirLit::Int(v, _)) = e { Some(*v) } else { None };
    let FirExpr::Prim { op, args } = cond else { return matches!(cond, FirExpr::Lit(FirLit::Bool(true))) };
    let (a, b) = (args.first().and_then(lit), args.get(1).and_then(lit));
    match op {
        FirPrim::NonZero(_) => a.is_some_and(|a| a != 0),
        FirPrim::DivOk(w) => !w.is_signed() || b.is_some_and(|b| b != -1) || a.is_some_and(|a| a != w.min_val()),
        FirPrim::IndexOk(len) => a.is_some_and(|i| i >= 0 && usize::try_from(i).is_ok_and(|i| i < *len)),
        FirPrim::CountOk(w) => a.is_some_and(|k| (0..i128::from(w.bit_width())).contains(&k)),
        FirPrim::CastOk { to, .. } => a.is_some_and(|v| to.in_range(v)),
        FirPrim::AddOk(w) => a.zip(b).and_then(|(a, b)| a.checked_add(b)).is_some_and(|v| w.in_range(v)),
        FirPrim::SubOk(w) => a.zip(b).and_then(|(a, b)| a.checked_sub(b)).is_some_and(|v| w.in_range(v)),
        FirPrim::MulOk(w) => a.zip(b).and_then(|(a, b)| a.checked_mul(b)).is_some_and(|v| w.in_range(v)),
        _ => false,
    }
}

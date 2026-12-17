//! Total `FIR` primitives as Lean 4 terms for `sal emit lean`: wrapping machine arithmetic,
//! the `Bool` check predicates of `SalRt` (`addOk`, `countOk`, `inRange` ..), total conversions
//! (`SalRt.cvt*`), the total array / slice / `FIR` 3.2 sequence (`SalRt.seq*`) accessors,
//! operand types, and literal (`Int` / `Bool`) matches as `if` chains.

#![forbid(unsafe_code)]

use super::lean_expr::LeanExprCx;
use super::lean_names::lean_var_type;
use super::lean_types::{int_lean, int_tag};
use super::{EmitError, lean_unsupported};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirExpr, FirLit, FirPattern, FirPrim, FirType};

// @sace-calls lean_unsupported
fn lean_arity(op: FirPrim) -> EmitError {
    lean_unsupported(format!("primitive {op:?} with an unexpected operand count"))
}

/// The `FIR` type of a pure operand, when it is evident.
// @sace-calls lean_prim_type
// @sace-calls lean_var_type
pub(super) fn lean_type_of(cx: &LeanExprCx<'_>, e: &FirExpr) -> Option<FirType> {
    match e {
        FirExpr::Var(v) => lean_var_type(&cx.vars, *v).cloned(),
        FirExpr::Lit(FirLit::Int(_, w)) => Some(FirType::Int(*w)),
        FirExpr::Lit(FirLit::Bool(_)) => Some(FirType::Bool),
        FirExpr::Lit(FirLit::Unit) => Some(FirType::Unit),
        FirExpr::Lit(FirLit::Dec(..)) => Some(FirType::Decimal),
        FirExpr::Default(t) | FirExpr::Ctor { ty: t, .. } => Some(t.clone()),
        FirExpr::Field { base, field } => match lean_type_of(cx, base)? {
            FirType::Record(n) => cx.fir.records.get(&n)?.fields.iter().find(|(f, _)| f == field).map(|(_, t)| t.clone()),
            _ => None,
        },
        FirExpr::Let { body, .. } | FirExpr::Ret(body) => lean_type_of(cx, body),
        FirExpr::Prim { op, args } => lean_prim_type(cx, *op, args),
        _ => None,
    }
}

/// The integer width of a pure operand.
// @sace-calls lean_type_of
// @sace-calls lean_unsupported
pub(super) fn lean_width_of(cx: &LeanExprCx<'_>, e: &FirExpr) -> Result<IntWidth, EmitError> {
    match lean_type_of(cx, e) {
        Some(FirType::Int(w)) => Ok(w),
        _ => Err(lean_unsupported("an integer operand of unknown width")),
    }
}

/// The `FIR` type a primitive yields.
fn lean_prim_type(cx: &LeanExprCx<'_>, op: FirPrim, args: &[FirExpr]) -> Option<FirType> {
    let first = || args.first().and_then(|a| lean_type_of(cx, a));
    let elem = |t: FirType| match t {
        FirType::Array(e, _) | FirType::Slice(e) | FirType::List(e) => Some(*e),
        FirType::Bytes | FirType::String => Some(FirType::Int(IntWidth::UInt8)),
        _ => None,
    };
    match op {
        FirPrim::Add(w)
        | FirPrim::Wrap(_, w)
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
        | FirPrim::Cast { to: w, .. } => Some(FirType::Int(w)),
        FirPrim::DecAdd | FirPrim::DecSub | FirPrim::DecMul | FirPrim::DecNeg | FirPrim::DecFromInt(_) => Some(FirType::Decimal),
        FirPrim::ArrayGet | FirPrim::SliceGet | FirPrim::SeqGet => first().and_then(elem),
        FirPrim::LoopNext | FirPrim::LoopBreak | FirPrim::LoopReturn => None,
        FirPrim::ArraySet | FirPrim::SliceSet | FirPrim::SubSlice | FirPrim::SeqSet | FirPrim::SeqPush | FirPrim::SeqSlice => first(),
        FirPrim::AsSlice => first().and_then(elem).map(|e| FirType::Slice(Box::new(e))),
        FirPrim::SliceLen | FirPrim::SeqLen | FirPrim::BitCount(..) => Some(FirType::Int(IntWidth::Int64)),
        _ => Some(FirType::Bool),
    }
}

/// The `SalRt.val*` of an integer operand (its exact `Int` value).
// @sace-calls int_tag
// @sace-calls lean_width_of
fn lean_val(cx: &LeanExprCx<'_>, e: &FirExpr, s: &str) -> Result<String, EmitError> {
    Ok(format!("(SalRt.val{} {s})", int_tag(lean_width_of(cx, e)?)))
}

/// A shift count as the shifted width's type (counts carry their own integer type in `FIR`).
// @sace-calls int_lean
// @sace-calls lean_val
// @sace-calls lean_width_of
fn lean_count(cx: &LeanExprCx<'_>, w: IntWidth, e: &FirExpr, s: &str) -> Result<String, EmitError> {
    if lean_width_of(cx, e)? == w {
        return Ok(s.to_string());
    }
    Ok(format!("({}.ofNat {}.toNat)", int_lean(w), lean_val(cx, e, s)?))
}

/// An array / slice index as the `Int64` the `SalRt` accessors take: `Int32` / `UInt32`
/// indices are widened (`SalRt.cvt*I64`, exact for every in-bounds index).
// @sace-calls int_tag
// @sace-calls lean_type_of
fn lean_index(cx: &LeanExprCx<'_>, e: &FirExpr, s: &str) -> String {
    match lean_type_of(cx, e) {
        Some(FirType::Int(w)) if w != IntWidth::Int64 => format!("(SalRt.cvt{}I64 {s})", int_tag(w)),
        _ => s.to_string(),
    }
}

/// `subSliceOk(s, a, b)`. `SalRt.subSliceOk` takes `Int64` bounds (exact for every narrower
/// index); a 128-bit bound is compared by its unbounded `SalRt.val*` instead, like
/// `SliceIndexOk`, so `2^64` is never truncated to an in-bounds `0`.
// @sace-calls lean_index
// @sace-calls lean_type_of
// @sace-calls lean_val
// @sace-calls lean_arity
fn lean_sub_slice_ok(cx: &LeanExprCx<'_>, args: &[FirExpr], (s, a, b): (String, String, String)) -> Result<String, EmitError> {
    let [_, ea, eb] = args else { return Err(lean_arity(FirPrim::SubSliceOk)) };
    let wide = |e: &FirExpr| matches!(lean_type_of(cx, e), Some(FirType::Int(w)) if w.bit_width() == 128);
    if !wide(ea) && !wide(eb) {
        return Ok(format!("SalRt.subSliceOk {s} {} {}", lean_index(cx, ea, &a), lean_index(cx, eb, &b)));
    }
    let (va, vb) = (lean_val(cx, ea, &a)?, lean_val(cx, eb, &b)?);
    Ok(format!("_root_.Decidable.decide (0 ≤ {va} ∧ {va} ≤ {vb} ∧ {vb} ≤ ({s}.size : Int))"))
}

/// The Lean comparison operator of a `FIR` comparison.
const fn lean_cmp(c: FirCmp) -> &'static str {
    match c {
        FirCmp::Eq => "=",
        FirCmp::Ne => "≠",
        FirCmp::Lt => "<",
        FirCmp::Le => "≤",
        FirCmp::Gt => ">",
        FirCmp::Ge => "≥",
    }
}

/// A total primitive over operands `args`, already rendered as application arguments `xs`.
// @sace-calls int_tag
// @sace-calls lean_arity
// @sace-calls lean_cmp
// @sace-calls lean_count
// @sace-calls lean_index
// @sace-calls lean_val
// @sace-calls lean_sub_slice_ok
pub(super) fn lean_prim(cx: &LeanExprCx<'_>, op: FirPrim, args: &[FirExpr], xs: &[String]) -> Result<String, EmitError> {
    let one = || match xs {
        [a] => Ok(a.clone()),
        _ => Err(lean_arity(op)),
    };
    let two = || match xs {
        [a, b] => Ok((a.clone(), b.clone())),
        _ => Err(lean_arity(op)),
    };
    let three = || match xs {
        [a, b, c] => Ok((a.clone(), b.clone(), c.clone())),
        _ => Err(lean_arity(op)),
    };
    let infix = |sym: &str| two().map(|(a, b)| format!("{a} {sym} {b}"));
    let index = |k: usize, s: &str| args.get(k).map_or_else(|| s.to_string(), |e| lean_index(cx, e, s));
    let last_arg = args.last().ok_or_else(|| lean_arity(op))?;
    let last = xs.last().ok_or_else(|| lean_arity(op))?;
    Ok(match op {
        FirPrim::Add(_) => infix("+")?,
        FirPrim::Sub(_) => infix("-")?,
        FirPrim::Mul(_) => infix("*")?,
        FirPrim::Wrap(sal_mir::mir::WrapOp::Add, _) => infix("+")?,
        FirPrim::Wrap(sal_mir::mir::WrapOp::Sub, _) => infix("-")?,
        FirPrim::Wrap(sal_mir::mir::WrapOp::Mul, _) => infix("*")?,
        FirPrim::Div(IntWidth::Int128) => two().map(|(a,b)| format!("BitVec.sdiv {a} {b}"))?,
        FirPrim::Rem(IntWidth::Int128) => two().map(|(a,b)| format!("BitVec.srem {a} {b}"))?,
        FirPrim::Div(_) => infix("/")?,
        FirPrim::Rem(_) => infix("%")?,
        FirPrim::BitAnd(_) => infix("&&&")?,
        FirPrim::BitOr(_) => infix("|||")?,
        FirPrim::BitXor(_) => infix("^^^")?,
        FirPrim::Neg(_) => format!("-{}", one()?),
        FirPrim::BitNot(_) => format!("~~~{}", one()?),
        FirPrim::Not => format!("!{}", one()?),
        FirPrim::Shl(w) | FirPrim::Shr(w) if w.bit_width() == 128 => {
            let (a, c) = two()?;
            let count = lean_val(cx, last_arg, &c)?;
            match op {
                FirPrim::Shl(_) => format!("{a} <<< {count}.toNat"),
                _ if w.is_signed() => format!("BitVec.sshiftRight {a} {count}.toNat"),
                _ => format!("{a} >>> {count}.toNat"),
            }
        }
        FirPrim::Shl(w) | FirPrim::Shr(w) => {
            let (a, c) = two()?;
            let sym = if matches!(op, FirPrim::Shl(_)) { "<<<" } else { ">>>" };
            format!("{a} {sym} {}", lean_count(cx, w, last_arg, &c)?)
        }
        FirPrim::RotL(w) | FirPrim::RotR(w) => {
            let (a, c) = two()?;
            let dir = if matches!(op, FirPrim::RotL(_)) { "rotl" } else { "rotr" };
            format!("SalRt.{dir}{} {a} {}.toNat", int_tag(w), lean_val(cx, last_arg, &c)?)
        }
        FirPrim::BitCount(kind, w) => {
            use sal_mir::mir::BitCount;
            match kind {
                BitCount::Ones => format!("SalRt.popcnt{} {}", int_tag(w), one()?),
                BitCount::Leading | BitCount::Trailing => {
                    let leading = kind == BitCount::Leading;
                    let bits = if w.bit_width() == 128 { "" } else { ".toBitVec" };
                    format!("Int64.ofNat (SalRt.countZeros {leading} {} ({}{bits}).toNat)", w.bit_width(), one()?)
                }
            }
        }
        FirPrim::Cast { from, to } if from == to => one()?,
        FirPrim::Cast { from, to } => format!("SalRt.cvt{}{} {}", int_tag(from), int_tag(to), one()?),
        FirPrim::Cmp(c, Some(IntWidth::Int128)) => two().map(|(a, b)| format!("_root_.Decidable.decide (SalRt.valI128 {a} {} SalRt.valI128 {b})", lean_cmp(c)))?,
        FirPrim::Cmp(c, _) => two().map(|(a, b)| format!("_root_.Decidable.decide ({a} {} {b})", lean_cmp(c)))?,
        FirPrim::AddOk(w) => two().map(|(a, b)| format!("SalRt.addOk{} {a} {b}", int_tag(w)))?,
        FirPrim::SubOk(w) => two().map(|(a, b)| format!("SalRt.subOk{} {a} {b}", int_tag(w)))?,
        FirPrim::MulOk(w) => two().map(|(a, b)| format!("SalRt.mulOk{} {a} {b}", int_tag(w)))?,
        FirPrim::DivOk(w) => two().map(|(a, b)| format!("SalRt.divOk{} {a} {b}", int_tag(w)))?,
        FirPrim::NegOk(w) => format!("SalRt.negOk{} {}", int_tag(w), one()?),
        FirPrim::NonZero(w) => format!("SalRt.nonZero{} {}", int_tag(w), one()?),
        FirPrim::CountOk(w) => format!("SalRt.countOk {} {}", w.bit_width(), lean_val(cx, last_arg, &one()?)?),
        FirPrim::CastOk { from, to } => format!("SalRt.inRange{} (SalRt.val{} {})", int_tag(to), int_tag(from), one()?),
        FirPrim::IndexOk(n) => format!("SalRt.indexOk {n} {}", lean_val(cx, last_arg, last)?),
        FirPrim::ArrayGet | FirPrim::SliceGet => two().map(|(a, i)| format!("SalRt.arrayGetD {a} {}", index(1, &i)))?,
        FirPrim::SliceSet => three().map(|(a, i, v)| format!("SalRt.sliceSet {a} {} {v}", index(1, &i)))?,
        FirPrim::ArraySet => three().map(|(a, i, v)| format!("SalRt.arraySetD {a} {} {v}", index(1, &i)))?,
        FirPrim::LoopNext | FirPrim::LoopBreak | FirPrim::LoopReturn => return Err(lean_unsupported("loop step as pure operand")),
        FirPrim::AsSlice => one()?,
        FirPrim::SliceLen => format!("SalRt.sliceLen {}", one()?),
        FirPrim::SliceIndexOk => {
            let (s, i) = two()?;
            format!("SalRt.indexOk {s}.size {}", lean_val(cx, last_arg, &i)?)
        }
        FirPrim::SubSliceOk => lean_sub_slice_ok(cx, args, three()?)?,
        FirPrim::SubSlice => three().map(|(s, a, b)| format!("SalRt.subSliceD {s} {} {}", index(1, &a), index(2, &b)))?,
        FirPrim::DecAdd => infix("+")?,
        FirPrim::DecSub => infix("-")?,
        FirPrim::DecNeg => format!("(-{})", one()?),
        FirPrim::DecMul => two().map(|(a, b)| format!("SalRt.decMul {a} {b}"))?,
        FirPrim::DecFromInt(w) => format!("SalRt.decOfInt (SalRt.val{} {})", int_tag(w), one()?),
        FirPrim::DecCmp(c) => two().map(|(a, b)| format!("_root_.Decidable.decide ({a} {} {b})", lean_cmp(c)))?,
        FirPrim::DecAddOk => two().map(|(a, b)| format!("SalRt.decFits ({a} + {b})"))?,
        FirPrim::DecSubOk => two().map(|(a, b)| format!("SalRt.decFits ({a} - {b})"))?,
        FirPrim::DecMulOk => two().map(|(a, b)| format!("SalRt.decMulOk {a} {b}"))?,
        FirPrim::SeqLen => format!("SalRt.seqLen {}", one()?),
        FirPrim::SeqIndexOk => two().and_then(|(s, i)| Ok(format!("SalRt.indexOk {s}.length {}", lean_val(cx, last_arg, &i)?)))?,
        FirPrim::SeqGet => two().map(|(s, i)| format!("SalRt.seqGetD {s} {}", index(1, &i)))?,
        FirPrim::SeqSet => three().map(|(s, i, v)| format!("SalRt.seqSet {s} {} {v}", index(1, &i)))?,
        FirPrim::SeqPush => two().map(|(s, v)| format!("SalRt.seqPush {s} {v}"))?,
        FirPrim::SeqSliceOk => three().map(|(s, a, b)| format!("SalRt.seqSliceOk {s} {} {}", index(1, &a), index(2, &b)))?,
        FirPrim::SeqSlice => three().map(|(s, a, b)| format!("SalRt.seqSlice {s} {} {}", index(1, &a), index(2, &b)))?,
        FirPrim::SeqEq => two().map(|(a, b)| format!("_root_.Decidable.decide ({a} = {b})"))?,
    })
}

/// A match on an integer or `Bool` scrutinee `s` as an `if` chain over the arms' patterns and
/// rendered bodies (a wildcard arm, or the last arm of a `Bool` match, is the final `else`).
// @sace-calls int_lean
// @sace-calls lean_unsupported
pub(super) fn lean_literal_match(s: &str, ty: Option<&FirType>, arms: &[(&FirPattern, String)], monadic: bool) -> Result<String, EmitError> {
    let mut conds = Vec::new();
    let mut fallback = None;
    for (i, (pattern, body)) in arms.iter().enumerate() {
        let cond = match (pattern, ty) {
            (FirPattern::Wildcard, _) => None,
            (FirPattern::Bool(_), Some(FirType::Bool)) if i + 1 == arms.len() && i > 0 => None,
            (FirPattern::Bool(b), Some(FirType::Bool)) => Some(format!("{s} = {b}")),
            (FirPattern::Int(v), Some(FirType::Int(IntWidth::UInt128))) => Some(format!("{s} = ({} : SalRt.U128)", v.cast_unsigned())),
            (FirPattern::Int(v), Some(FirType::Int(w))) => Some(format!("{s} = ({v} : {})", int_lean(*w))),
            _ => return Err(lean_unsupported("a match pattern that does not fit its scrutinee")),
        };
        match cond {
            Some(c) => conds.push((c, body)),
            None => {
                fallback = Some(body.clone());
                break;
            }
        }
    }
    let fallback = match (fallback, monadic) {
        (Some(b), _) => b,
        (None, true) => ".error SalRt.SalFault.assert".to_string(),
        (None, false) => return Err(lean_unsupported("a non-exhaustive literal match in a pure position")),
    };
    if conds.is_empty() {
        return Ok(fallback);
    }
    let mut out = String::new();
    for (c, body) in &conds {
        out.push_str(&format!("if {c} then\n  ({})\nelse ", body.replace('\n', "\n   ")));
    }
    out.push_str(&format!("({})", fallback.replace('\n', "\n ")));
    Ok(format!("({})", out.replace('\n', "\n ")))
}

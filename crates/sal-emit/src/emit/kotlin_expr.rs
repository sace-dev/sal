//! Kotlin expressions over `SAL-MIR`: literals typed by their `MirType`, locals through the
//! per-function [`super::kotlin_names::Names`], checked integer arithmetic (`salAddI64` ...),
//! `Decimal` through `BigDecimal.compareTo` / `salDec*`, IEEE 754 float operators, and value
//! copies ([`owned`]) for array / record places flowing into a new owner.

#![forbid(unsafe_code)]

use super::kotlin_agg::{kt_copy_paren, kt_needs_copy};
use super::kotlin_stmt::FnCx;
use super::{TARGET, kt_ident, kt_name, kt_type};
use crate::emit::{EmitError, escape_quoted_str, unsupported};
use crate::emit::float_math::{FloatLang, render_float_math};
use sal_mir::mir::{MirExpr, MirExprKind, MirField, MirModule, MirPlace, MirType, ViewOp};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// A `Nothing`-typed placeholder for values on paths that never complete.
const UNREACHABLE: &str = "throw IllegalStateException(\"SAL: unreachable value\")";

pub const fn kt_int_tag(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "I8",
        IntWidth::Int16 => "I16",
        IntWidth::Int32 => "I32",
        IntWidth::Int64 => "I64",
        IntWidth::UInt8 => "U8",
        IntWidth::UInt16 => "U16",
        IntWidth::UInt32 => "U32",
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => "U64",
    }
}

pub const fn kt_to_method(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "toByte",
        IntWidth::Int16 => "toShort",
        IntWidth::Int32 => "toInt",
        IntWidth::Int64 => "toLong",
        IntWidth::UInt8 => "toUByte",
        IntWidth::UInt16 => "toUShort",
        IntWidth::UInt32 => "toUInt",
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => "toULong",
    }
}

pub fn emit_kt_str_lit(s: &str) -> String {
    escape_quoted_str(s, |out, c| match c {
        '$' => {
            out.push_str("\\$");
            true
        }
        c if c.is_control() => {
            let _ = write!(out, "\\u{:04x}", u32::from(c));
            true
        }
        _ => false,
    })
}

pub fn format_kt_int(w: IntWidth, n: i128) -> String {
    match w {
        IntWidth::Int64 if n == i128::from(i64::MIN) => "Long.MIN_VALUE".to_string(),
        IntWidth::Int64 => format!("{n}L"),
        IntWidth::Int32 if n == i128::from(i32::MIN) => "Int.MIN_VALUE".to_string(),
        IntWidth::Int32 => format!("{n}"),
        IntWidth::Int16 if n == i128::from(i16::MIN) => "Short.MIN_VALUE".to_string(),
        IntWidth::Int16 => format!("({n}).toShort()"),
        IntWidth::Int8 if n == i128::from(i8::MIN) => "Byte.MIN_VALUE".to_string(),
        IntWidth::Int8 => format!("({n}).toByte()"),
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => format!("{n}uL"),
        IntWidth::UInt32 => format!("{n}u"),
        IntWidth::UInt16 => format!("({n}u).toUShort()"),
        IntWidth::UInt8 => format!("({n}u).toUByte()"),
    }
}

/// `n` as a `ty` integer literal (fails closed outside the type's range).
pub fn int_lit(ty: &MirType, n: i128) -> Result<String, EmitError> {
    match ty {
        MirType::Int(w) if w.in_range(n) => Ok(format_kt_int(*w, n)),
        _ => Err(unsupported(TARGET, format!("integer literal `{n}` of type `{ty:?}`"))),
    }
}

/// A float literal of `ty` (non-finite folds become `Double.NaN` / `Float.POSITIVE_INFINITY` ...).
#[allow(clippy::cast_possible_truncation)] // `Float32` literals already hold an exact `f32` value.
fn float_lit(f: f64, ty: &MirType) -> String {
    let single = *ty == MirType::Float32;
    let kind = if single { "Float" } else { "Double" };
    if f.is_nan() {
        return format!("{kind}.NaN");
    }
    if f.is_infinite() {
        return format!("{kind}.{}_INFINITY", if f > 0.0 { "POSITIVE" } else { "NEGATIVE" });
    }
    if single { format!("{:?}f", f as f32) } else { format!("{f:?}") }
}

/// The all-zero value of `ty` (a branch temporary's initial value; `Slice<T>` is an empty list).
pub fn zero(ty: &MirType, mir: &MirModule) -> Result<String, EmitError> {
    let fields = |fs: &[MirField]| -> Result<String, EmitError> {
        let parts = fs.iter().map(|f| Ok(format!("{} = {}", kt_ident(&f.name), zero(&f.ty, mir)?)));
        Ok(parts.collect::<Result<Vec<String>, EmitError>>()?.join(", "))
    };
    Ok(match ty {
        MirType::Int(w) => format_kt_int(*w, 0),
        MirType::Float32 => "0.0f".to_string(),
        MirType::Float64 => "0.0".to_string(),
        MirType::Bool => "false".to_string(),
        MirType::Decimal => "BigDecimal.ZERO".to_string(),
        MirType::String => "\"\"".to_string(),
        MirType::Unit => "Unit".to_string(),
        MirType::Array(elem, len) => format!("Array<{}>({len}) {{ {} }}", kt_type(elem)?, zero(elem, mir)?),
        MirType::Record(n) => match mir.records.get(n) {
            Some(r) => format!("{}({})", kt_name(n), fields(&r.fields)?),
            None => return Err(unsupported(TARGET, format!("unknown record `{n}`"))),
        },
        MirType::Choice(n) => match mir.choices.get(n).and_then(|c| c.variants.first()) {
            Some(v) if v.fields.is_empty() => format!("{}.{}", kt_name(n), kt_name(&v.name)),
            Some(v) => format!("{}.{}({})", kt_name(n), kt_name(&v.name), fields(&v.fields)?),
            None => return Err(unsupported(TARGET, format!("unknown choice `{n}`"))),
        },
        MirType::Slice(_) => "emptyList()".to_string(),
        MirType::Bytes => "ByteArray(0)".to_string(),
        _ => UNREACHABLE.to_string(),
    })
}

/// `local.a.b` of an assignable place.
pub fn place(p: &MirPlace, cx: &FnCx<'_>) -> String {
    let mut out = cx.names.local(&p.local);
    for f in &p.fields {
        out.push('.');
        out.push_str(&kt_ident(f));
    }
    out
}

/// `true` for reads that alias existing storage (so an owner needs a copy).
fn is_place(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } | MirExprKind::View { op: ViewOp::SliceGet, .. })
}

/// `e` as a fresh owned value: array / record places are deep-copied, fresh values kept.
// @sace-calls kt_copy_paren
pub fn owned(e: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let v = expr(e, cx)?;
    Ok(if kt_needs_copy(&e.ty) && is_place(e) { kt_copy_paren(&v, &e.ty) } else { v })
}

/// `e` as a Kotlin `Boolean` (an integer condition is true when non-zero).
pub fn cond(e: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let v = expr(e, cx)?;
    match &e.ty {
        MirType::Bool => Ok(v),
        MirType::Int(w) => Ok(format!("(({v}) != {})", format_kt_int(*w, 0))),
        other => Err(unsupported(TARGET, format!("condition of type `{other:?}`"))),
    }
}

// @sace-calls format_kt_int
// @sace-calls kt_int_tag
// @sace-calls direct_neg
/// Unary `op` of node `e` on `v` (a certified signed negation is unchecked).
fn unary(e: &MirExpr, op: UnaryOp, v: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let x = expr(v, cx)?;
    Ok(match (op, &v.ty) {
        (UnaryOp::Not, MirType::Int(w)) => format!("(({x}) == {})", format_kt_int(*w, 0)),
        (UnaryOp::Not, MirType::Bool) => format!("!({x})"),
        (UnaryOp::Neg, MirType::Decimal) => format!("salDecNeg({x})"),
        (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => {
            super::kotlin_proved::direct_neg(e, *w, &x, cx).unwrap_or_else(|| format!("salNeg{}({x})", kt_int_tag(*w)))
        }
        (UnaryOp::Neg, MirType::Int(w)) => {
            let z = format_kt_int(*w, 0);
            format!("(if (({x}) != {z}) throw ArithmeticException(\"SAL unsigned negation overflow\") else {z})")
        }
        (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => format!("-({x})"),
        (UnaryOp::BitNot, MirType::Int(w)) => format!("({x}).toLong().inv().{}()", kt_to_method(*w)),
        _ => return Err(unsupported(TARGET, format!("unary `{op:?}` on `{:?}`", v.ty))),
    })
}

const fn compare_token(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::Eq => Some("=="),
        BinOp::Ne => Some("!="),
        BinOp::Lt => Some("<"),
        BinOp::Le => Some("<="),
        BinOp::Gt => Some(">"),
        BinOp::Ge => Some(">="),
        _ => None,
    }
}

// @sace-calls compare_token
// @sace-calls kt_int_tag
// @sace-calls direct_arith
/// Binary `op` of node `e` (certified integer arithmetic is a direct Kotlin operator).
fn binary(e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    if matches!(op, BinOp::And | BinOp::Or) {
        let tok = if op == BinOp::And { "&&" } else { "||" };
        return Ok(format!("(({}) {tok} ({}))", cond(lhs, cx)?, cond(rhs, cx)?));
    }
    let (a, b) = (expr(lhs, cx)?, expr(rhs, cx)?);
    let arith = match op {
        BinOp::Add => Some(("Add", "+")),
        BinOp::Sub => Some(("Sub", "-")),
        BinOp::Mul => Some(("Mul", "*")),
        BinOp::Div => Some(("Div", "/")),
        BinOp::Rem => Some(("Rem", "%")),
        _ => None,
    };
    let denied = || unsupported(TARGET, format!("binary `{op}` on `{:?}`", lhs.ty));
    match (&lhs.ty, compare_token(op), arith) {
        (MirType::Decimal, Some(tok), _) => Ok(format!("(({a}).compareTo({b}) {tok} 0)")),
        (MirType::Decimal, None, Some((name @ ("Add" | "Sub" | "Mul"), _))) => Ok(format!("salDec{name}({a}, {b})")),
        (MirType::String, Some(tok), _) if matches!(op, BinOp::Eq | BinOp::Ne) => Ok(format!("(({a}) {tok} ({b}))")),
        (MirType::String, Some(tok), _) => Ok(format!("(salStrCmp({a}, {b}) {tok} 0)")),
        (MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool, Some(tok), _) => Ok(format!("(({a}) {tok} ({b}))")),
        (MirType::Int(w), None, Some((name, _))) => Ok(super::kotlin_proved::direct_arith(e, op, *w, (&a, &b), cx)
            .unwrap_or_else(|| format!("sal{name}{}({a}, {b})", kt_int_tag(*w)))),
        (MirType::Float32 | MirType::Float64, None, Some((name, tok))) if name != "Rem" => Ok(format!("(({a}) {tok} ({b}))")),
        _ => Err(denied()),
    }
}

/// `e` rendered as a Kotlin expression.
// @sace-calls unary
// @sace-calls binary
// @sace-calls int_lit
// @sace-calls float_lit
// @sace-calls zero
// @sace-calls bitwise
// @sace-calls cast
// @sace-calls call
// @sace-calls runtime
// @sace-calls ctor
// @sace-calls variant
// @sace-calls array_lit
// @sace-calls array_get
// @sace-calls rotate
// @sace-calls kt_pop_count
// @sace-calls render_float_math
// @sace-calls view
pub fn expr(e: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    use super::{kotlin_call as call, kotlin_p111 as p111};
    Ok(match &e.kind {
        MirExprKind::Int(n) => int_lit(&e.ty, *n)?,
        MirExprKind::Float(f) => float_lit(*f, &e.ty),
        MirExprKind::Bool(b) => b.to_string(),
        MirExprKind::Str(s) => emit_kt_str_lit(s),
        MirExprKind::DecLit(s) => format!("salDecLit(\"{s}\")"),
        MirExprKind::Zero => zero(&e.ty, cx.mir)?,
        MirExprKind::Local(n) => cx.names.local(n),
        MirExprKind::Field { base, field } => format!("{}.{}", expr(base, cx)?, kt_ident(field)),
        MirExprKind::Unary { op, operand } => unary(e, *op, operand, cx)?,
        MirExprKind::Binary { op, lhs, rhs } if op.is_bitwise() => p111::bitwise(e, *op, lhs, rhs, cx)?,
        MirExprKind::Binary { op, lhs, rhs } => binary(e, *op, lhs, rhs, cx)?,
        MirExprKind::Cast(inner) => call::cast(e, inner, cx)?,
        MirExprKind::Call { callee, args } => call::call(callee, args, cx)?,
        MirExprKind::Runtime { symbol, args, .. } => call::runtime(symbol, args, cx)?,
        MirExprKind::Record { name, fields } => call::ctor(&kt_name(name), fields, cx)?,
        MirExprKind::Variant { choice, tag, fields } => call::variant(choice, *tag, fields, cx)?,
        MirExprKind::ArrayLit(items) => p111::array_lit(items, &e.ty, cx)?,
        MirExprKind::ArrayGet { array, index } => p111::array_get(e, array, index, cx)?,
        MirExprKind::Rotate { left, value, count } => p111::rotate(e, *left, value, count, cx)?,
        MirExprKind::BitCount(kind, value) => p111::kt_pop_count(*kind, value, cx)?,
        MirExprKind::Wrapping { op, lhs, rhs } => {
            use sal_mir::mir::WrapOp;
            let MirType::Int(w) = e.ty else { return Err(unsupported(TARGET, format!("wrapping on `{:?}`", e.ty))); };
            let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
            format!("((({}).toLong() {sym} ({}).toLong())).{}()", expr(lhs, cx)?, expr(rhs, cx)?, kt_to_method(w))
        }
        MirExprKind::View { op, args } => p111::view(*op, args, cx)?,
        MirExprKind::FloatMath { op, args } => {
            let vals = args.iter().map(|a| expr(a, cx)).collect::<Result<Vec<_>, _>>()?;
            render_float_math(FloatLang::Kotlin, TARGET, *op, e.ty == MirType::Float32, &vals)?
        }
        MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => {
            return Err(unsupported(TARGET, "Own<T> boxes need the SAL heap runtime"));
        }
    })
}

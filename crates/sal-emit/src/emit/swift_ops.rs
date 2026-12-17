//! Swift 6 literals and operators over `SAL-MIR`: exact-width integer literals, checked
//! `+` / `-` / `*` / negation (`ReportingOverflow`, so a guaranteed overflow stays a runtime
//! trap instead of a compile error), `salDiv` / `salRem`, checked shifts, exact `Decimal`
//! arithmetic, UTF-8 byte-ordered `String` comparison, and checked casts.

#![forbid(unsafe_code)]

use super::swift_stmt::FnCx;
use super::{TARGET, swift_ty};
use crate::emit::EmitError;
use crate::emit::common::{escape_quoted_str, unsupported};
use sal_mir::mir::{MirExpr, MirType};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

pub(super) fn int_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::Int16 => "Int16",
        IntWidth::Int32 => "Int32",
        IntWidth::Int64 => "Int64",
        IntWidth::Int128 => "Int128",
        IntWidth::UInt8 => "UInt8",
        IntWidth::UInt16 => "UInt16",
        IntWidth::UInt32 => "UInt32",
        IntWidth::UInt64 => "UInt64",
        IntWidth::UInt128 => "UInt128",
    }
}

/// `Int8(5)`, `Int64.min` (a negative literal of the minimum would overflow when negated).
// @sace-calls int_name
fn width_lit(w: IntWidth, n: i128) -> String {
    let min = match w {
        IntWidth::Int64 => Some(i128::from(i64::MIN)),
        IntWidth::Int32 => Some(i128::from(i32::MIN)),
        IntWidth::Int16 => Some(i128::from(i16::MIN)),
        IntWidth::Int8 => Some(i128::from(i8::MIN)),
        _ => None,
    };
    if min == Some(n) { format!("{}.min", int_name(w)) } else { format!("{}({n})", int_name(w)) }
}

/// An integer literal of type `ty`.
// @sace-calls width_lit
pub(super) fn int_lit(ty: &MirType, n: i128) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) if w.in_range(n) => width_lit(*w, n),
        MirType::Float32 => format!("Float({n})"),
        MirType::Float64 => format!("Double({n})"),
        MirType::Decimal => format!("salDecLit(\"{n}\")"),
        MirType::Bool => (n != 0).to_string(),
        other => return Err(unsupported(TARGET, format!("integer literal `{n}` of type `{other:?}`"))),
    })
}

/// A float literal of type `ty` (shortest round-trip text; a `Float32` value is exact in it).
pub(super) fn float_lit(ty: &MirType, v: f64) -> String {
    let ty = if *ty == MirType::Float32 { "Float" } else { "Double" };
    if v.is_nan() {
        format!("{ty}.nan")
    } else if v.is_infinite() {
        format!("{}{ty}.infinity", if v < 0.0 { "-" } else { "" })
    } else {
        format!("{ty}({v:?})")
    }
}

/// A Swift string literal (`\0` and other control characters escaped).
// @sace-calls escape_quoted_str
pub(super) fn str_lit(s: &str) -> String {
    escape_quoted_str(s, |out, c| match c {
        '\0' => {
            out.push_str("\\0");
            true
        }
        c if c.is_control() => {
            let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            true
        }
        _ => false,
    })
}

/// `operation` (a `...ReportingOverflow` call) unwrapped, trapping on overflow.
// @sace-calls int_name
fn checked(w: IntWidth, operation: &str) -> String {
    let ty = int_name(w);
    format!("({{ (checked: (partialValue: {ty}, overflow: Bool)) in precondition(!checked.overflow, \"SAL integer overflow\"); return checked.partialValue }})({operation})")
}

fn op_token(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        // Monomorphization desugars `implies`; an invalid token can never compile silently.
        BinOp::Implies => "implies",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
    }
}

impl FnCx<'_> {
    // @sace-calls expr
    // @sace-calls checked
    // @sace-calls int_name
    // @sace-calls unchecked_neg
    /// Operator `op` of node `e` on `operand` (a certified negation wraps, see `swift_proofs`).
    pub(super) fn unary(&self, e: &MirExpr, op: UnaryOp, operand: &MirExpr) -> Result<String, EmitError> {
        let x = self.expr(operand)?;
        if op == UnaryOp::Neg
            && let Some(raw) = self.unchecked_neg(e, &operand.ty, &x)
        {
            return Ok(raw);
        }
        Ok(match (op, &operand.ty) {
            (UnaryOp::Not, MirType::Bool) => format!("!({x})"),
            (UnaryOp::Not, _) => format!("(({x}) == 0)"),
            (UnaryOp::BitNot, _) => format!("(~({x}))"),
            (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => checked(*w, &format!("({x}).multipliedReportingOverflow(by: -1)")),
            (UnaryOp::Neg, MirType::Int(w)) => checked(*w, &format!("{}(0).subtractingReportingOverflow({x})", int_name(*w))),
            (UnaryOp::Neg, MirType::Decimal) => format!("salCheckDec(-({x}))"),
            (UnaryOp::Neg, _) => format!("-({x})"),
        })
    }

    /// Checked integer / exact `Decimal` arithmetic, checked shifts, UTF-8 `String` order,
    /// `SalEq` aggregate equality, and native operators for the rest. Every check of node `e`
    /// certified prints its unchecked form instead (see `swift_proofs`).
    // @sace-calls cond
    // @sace-calls expr
    // @sace-calls op_token
    // @sace-calls checked
    // @sace-calls unchecked_binary
    pub(super) fn binary(&self, e: &MirExpr, op: BinOp, l: &MirExpr, r: &MirExpr) -> Result<String, EmitError> {
        let tok = op_token(op);
        if matches!(op, BinOp::And | BinOp::Or) {
            return Ok(format!("(({}) {tok} ({}))", self.cond(l)?, self.cond(r)?));
        }
        let (a, b) = (self.expr(l)?, self.expr(r)?);
        if let Some(raw) = self.unchecked_binary(e, op, &l.ty, (&a, &b)) {
            return Ok(raw);
        }
        let flag = |x: &str| format!("(({x}) ? 1 : 0)");
        Ok(match (&l.ty, op) {
            (MirType::Int(w), BinOp::Add) => checked(*w, &format!("({a}).addingReportingOverflow({b})")),
            (MirType::Int(w), BinOp::Sub) => checked(*w, &format!("({a}).subtractingReportingOverflow({b})")),
            (MirType::Int(w), BinOp::Mul) => checked(*w, &format!("({a}).multipliedReportingOverflow(by: {b})")),
            (MirType::Int(_), BinOp::Div) => format!("salDiv({a}, {b})"),
            (MirType::Int(_), BinOp::Rem) => format!("salRem({a}, {b})"),
            (_, BinOp::Shl) => format!("salShl({a}, {b})"),
            (_, BinOp::Shr) => format!("salShr({a}, {b})"),
            (MirType::Decimal, BinOp::Add) => format!("salDecAdd({a}, {b})"),
            (MirType::Decimal, BinOp::Sub) => format!("salDecSub({a}, {b})"),
            (MirType::Decimal, BinOp::Mul) => format!("salDecMul({a}, {b})"),
            (MirType::String, BinOp::Eq) => format!("(({a}).utf8.elementsEqual(({b}).utf8))"),
            (MirType::String, BinOp::Ne) => format!("(!({a}).utf8.elementsEqual(({b}).utf8))"),
            (MirType::String, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) => format!("(salStrCmp({a}, {b}) {tok} 0)"),
            (MirType::Bool, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) => format!("({} {tok} {})", flag(&a), flag(&b)),
            (ty, BinOp::Eq) if ty.is_aggregate() => format!("(({a}).salEq({b}))"),
            (ty, BinOp::Ne) if ty.is_aggregate() => format!("(!({a}).salEq({b}))"),
            _ => format!("(({a}) {tok} ({b}))"),
        })
    }

    /// Checked conversion of `inner` into the type of cast node `e` (out-of-range integers, NaN
    /// and out-of-range floats, and non-finite / overflowing `Decimal`s all trap; a certified
    /// narrowing integer cast truncates, see `swift_proofs`).
    // @sace-calls expr
    // @sace-calls swift_ty
    // @sace-calls unchecked_cast
    pub(super) fn cast(&self, e: &MirExpr, inner: &MirExpr) -> Result<String, EmitError> {
        let dst = &e.ty;
        let (x, d) = (self.expr(inner)?, swift_ty(dst)?);
        if let Some(raw) = self.unchecked_cast(e, &inner.ty, (dst, &d), &x) {
            return Ok(raw);
        }
        let float = |t: &MirType| matches!(t, MirType::Float32 | MirType::Float64);
        Ok(match (&inner.ty, dst) {
            (src, _) if src == dst => x,
            (MirType::Int(_), MirType::Int(_)) => format!("{d}(exactly: ({x}))!"),
            (MirType::Decimal, MirType::Int(_)) => format!("salDecToInt(({x}), {d}.self)"),
            (MirType::Int(_), MirType::Decimal) => format!("salCheckDec(Decimal(({x})))"),
            (MirType::Decimal, t) if float(t) => format!("{d}(truncating: NSDecimalNumber(decimal: ({x})))"),
            (s, MirType::Decimal) if float(s) => format!("salFloatToDec(Double(({x})))"),
            (s, t) if (float(s) || matches!(s, MirType::Int(_))) && (float(t) || matches!(t, MirType::Int(_))) => format!("{d}(({x}))"),
            (MirType::Bool, MirType::Int(_)) => format!("(({x}) ? {d}(1) : {d}(0))"),
            (MirType::Int(_), MirType::Bool) => format!("(({x}) != 0)"),
            (s, t) => return Err(unsupported(TARGET, format!("cast from `{s:?}` to `{t:?}`"))),
        })
    }
}

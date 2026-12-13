//! Kotlin calls, constructors, checked casts and the runtime builtins Kotlin implements
//! natively: UTF-8 `String` length / byte access / equality (byte-wise, through
//! `toByteArray(Charsets.UTF_8)`) and exact `Decimal` arithmetic over `BigDecimal`.

#![forbid(unsafe_code)]

use super::kotlin_expr::{expr, format_kt_int, kt_to_method, owned, place};
use super::kotlin_stmt::FnCx;
use super::{TARGET, kt_ident, kt_name};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirType};
use sal_core::numeric::IntWidth;

/// Checked integer conversion of the rendered `inner` from `sw` to `dw`.
// @sace-calls kt_to_method
// @sace-calls format_kt_int
pub fn emit_kt_int_cast(inner: &str, sw: IntWidth, dw: IntWidth) -> String {
    if sw == dw {
        return inner.to_string();
    }
    let to_m = kt_to_method(dw);
    if IntWidth::can_widen(sw, dw) {
        return format!("({inner}).{to_m}()");
    }
    match (sw.is_signed(), dw.is_signed()) {
        (true, true) => format!(
            "salCheckSigned(({inner}).toLong(), {}, {}L).{to_m}()",
            format_kt_int(IntWidth::Int64, dw.min_val()),
            dw.max_val()
        ),
        (true, false) if dw == IntWidth::UInt64 => format!("salSignedToU64(({inner}).toLong())"),
        (false, true) if sw == IntWidth::UInt64 => format!("salU64ToSigned(({inner}), {}L).{to_m}()", dw.max_val()),
        (false, true) => format!("salCheckSigned(({inner}).toLong(), 0L, {}L).{to_m}()", dw.max_val()),
        (false, false) if sw == IntWidth::UInt64 => format!("salU64ToUnsigned(({inner}), {}uL).{to_m}()", dw.max_val()),
        (_, false) => format!("salCheckUnsigned(({inner}).toLong(), {}L).{to_m}()", dw.max_val()),
    }
}

/// Checked float -> integer conversion (NaN, infinities and out-of-range values throw).
fn float_to_int(inner: &str, dw: IntWidth) -> String {
    if dw == IntWidth::UInt64 {
        return format!("salFloatToU64(({inner}).toDouble())");
    }
    let (lo, lo_inc, hi) = match dw {
        IntWidth::Int8 => ("-129.0", false, "128.0"),
        IntWidth::Int16 => ("-32769.0", false, "32768.0"),
        IntWidth::Int32 => ("-2147483649.0", false, "2147483648.0"),
        IntWidth::Int64 => ("-9223372036854775808.0", true, "9223372036854775808.0"),
        IntWidth::UInt8 => ("-1.0", false, "256.0"),
        IntWidth::UInt16 => ("-1.0", false, "65536.0"),
        IntWidth::UInt32 | IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => ("-1.0", false, "4294967296.0"),
    };
    format!("salFloatToSigned(({inner}).toDouble(), {lo}, {lo_inc}, {hi}).{}()", kt_to_method(dw))
}

/// `Cast(inner)` into `dst`, checked exactly like the native backends.
// @sace-calls emit_kt_int_cast
// @sace-calls float_to_int
pub fn cast(inner: &MirExpr, dst: &MirType, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let x = expr(inner, cx)?;
    let src = &inner.ty;
    if src == dst {
        return Ok(x);
    }
    let float = |t: &MirType| matches!(t, MirType::Float32 | MirType::Float64);
    Ok(match (src, dst) {
        (MirType::Int(sw), MirType::Int(dw)) => emit_kt_int_cast(&x, *sw, *dw),
        (s, MirType::Int(dw)) if float(s) => float_to_int(&x, *dw),
        (MirType::Decimal, MirType::Int(IntWidth::UInt64)) => format!("salDecToU64({x})"),
        (MirType::Decimal, MirType::Int(dw)) => format!(
            "salDecToSigned(({x}), {}, {}L).{}()",
            format_kt_int(IntWidth::Int64, dw.min_val()),
            dw.max_val(),
            kt_to_method(*dw)
        ),
        (MirType::Int(IntWidth::UInt64), MirType::Decimal) => format!("salCheckDec(BigDecimal(({x}).toString()))"),
        (MirType::Int(_), MirType::Decimal) => format!("salCheckDec(BigDecimal.valueOf(({x}).toLong()))"),
        (s, MirType::Decimal) if float(s) => format!("salFloatToDec(({x}).toDouble())"),
        (MirType::Int(_) | MirType::Decimal | MirType::Float64, MirType::Float32) => format!("({x}).toFloat()"),
        (MirType::Int(_) | MirType::Decimal | MirType::Float32, MirType::Float64) => format!("({x}).toDouble()"),
        (MirType::Bool, MirType::Int(w)) => format!("(if ({x}) {} else {})", format_kt_int(*w, 1), format_kt_int(*w, 0)),
        (MirType::Int(w), MirType::Bool) => format!("(({x}) != {})", format_kt_int(*w, 0)),
        _ => return Err(unsupported(TARGET, format!("cast from `{src:?}` to `{dst:?}`"))),
    })
}

/// A user function or extern call: by-value arguments are owned copies, `edit` places are
/// passed as the shared JVM reference.
// @sace-calls owned
// @sace-calls place
pub fn call(callee: &str, args: &[MirArg], cx: &FnCx<'_>) -> Result<String, EmitError> {
    let mut parts = Vec::with_capacity(args.len());
    for arg in args {
        parts.push(match arg {
            MirArg::Value(v) => owned(v, cx)?,
            MirArg::Place(p) => place(p, cx),
        });
    }
    Ok(format!("{}({})", kt_name(callee), parts.join(", ")))
}

/// `qual(field = value, ...)` with every field an owned value (named, in evaluation order).
// @sace-calls owned
pub fn ctor(qual: &str, fields: &[(String, MirExpr)], cx: &FnCx<'_>) -> Result<String, EmitError> {
    let mut parts = Vec::with_capacity(fields.len());
    for (name, value) in fields {
        parts.push(format!("{} = {}", kt_ident(name), owned(value, cx)?));
    }
    Ok(format!("{qual}({})", parts.join(", ")))
}

/// The variant of `choice` tagged `tag`: a `data object` or a payload `data class` instance.
// @sace-calls ctor
pub fn variant(choice: &str, tag: i64, fields: &[(String, MirExpr)], cx: &FnCx<'_>) -> Result<String, EmitError> {
    let v = cx.mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == tag));
    let v = v.ok_or_else(|| unsupported(TARGET, format!("unknown variant #{tag} of `{choice}`")))?;
    let qual = format!("{}.{}", kt_name(choice), kt_name(&v.name));
    if fields.is_empty() { Ok(qual) } else { ctor(&qual, fields, cx) }
}

/// A `sal_rt_*` builtin Kotlin implements natively (anything else was rejected by the pre-gate).
pub fn runtime(symbol: &str, args: &[MirExpr], cx: &FnCx<'_>) -> Result<String, EmitError> {
    let ops = args.iter().map(|a| expr(a, cx)).collect::<Result<Vec<String>, EmitError>>()?;
    Ok(match (symbol, ops.as_slice()) {
        ("sal_rt_str_len", [s]) => format!("({s}).toByteArray(Charsets.UTF_8).size.toLong()"),
        ("sal_rt_str_byte_at", [s, i]) => {
            format!("(salSliceGet(({s}).toByteArray(Charsets.UTF_8).asList(), ({i}).toLong()).toLong() and 0xFFL)")
        }
        ("sal_rt_str_eq", [a, b]) => format!("(({a}) == ({b}))"),
        ("sal_rt_str_concat", [a, b]) => format!("(({a}) + ({b}))"),
        ("sal_rt_dec_from_int", [v]) => format!("salCheckDec(BigDecimal.valueOf({v}))"),
        ("sal_rt_dec_from_scaled", [m, s]) => format!("salDecFromScaled({m}, {s})"),
        ("sal_rt_dec_add", [a, b]) => format!("salDecAdd({a}, {b})"),
        ("sal_rt_dec_sub", [a, b]) => format!("salDecSub({a}, {b})"),
        ("sal_rt_dec_mul", [a, b]) => format!("salDecMul({a}, {b})"),
        ("sal_rt_dec_eq", [a, b]) => format!("(({a}).compareTo({b}) == 0)"),
        ("sal_rt_dec_lt", [a, b]) => format!("(({a}).compareTo({b}) < 0)"),
        ("sal_rt_dec_mantissa", [v]) => format!("salDecMantissa({v})"),
        ("sal_rt_dec_scale", [v]) => format!("salDecScale({v})"),
        _ => return Err(unsupported(TARGET, format!("runtime builtin `{symbol}` with {} operand(s)", args.len()))),
    })
}

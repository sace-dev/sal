//! `SAL-MIR` expressions as ES2022: checked `BigInt` integer arithmetic, casts, bitwise / shift
//! / rotate helpers, exact Decimal128, value-semantic aggregates, bounds-checked arrays and
//! `Slice<T>` views, UTF-8 text builtins, and calls (with field-path `edit` aliasing checks).
//! A node whose every check is certified (`--proofs`) prints guard-free via `js_proofs`.

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::super::mir_common::{check_mir_aliasing, is_hash_fn};
use super::super::p112_views::render_view;
use super::super::float_math::{FloatLang, render_float_math};
use super::is_composite;
use super::js_proofs::{JsCx, js_proved_expr};
use super::js_runtime::{TARGET, dec_lit, float_lit, int_bounds_args, int_lit, js_global, js_ident, js_local, js_tag, str_lit};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType, ViewOp};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;

/// `true` if `e` reads storage owned elsewhere (copying it into an owning position must clone).
fn is_borrowed(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => true,
        MirExprKind::View { op, .. } => *op == ViewOp::SliceGet,
        _ => false,
    }
}

/// `e` for an owning position (`let`, assignment, `return`, constructor field, array element):
/// a borrowed record / choice / array is deep-copied, so MVS value semantics hold in JS.
// @sace-calls expr
// @sace-calls is_composite
// @sace-calls is_borrowed
pub(super) fn owned(e: &MirExpr, m: &JsCx<'_>) -> Result<String, EmitError> {
    let js = expr(e, m)?;
    Ok(if is_composite(&e.ty) && is_borrowed(e) { format!("salClone({js})") } else { js })
}

/// `local.a.b` for an assignable place.
// @sace-calls js_local
// @sace-calls js_ident
pub(super) fn place(p: &MirPlace) -> String {
    p.fields.iter().fold(js_local(&p.local), |acc, f| format!("{acc}.{}", js_ident(f)))
}

/// The element count of a fixed-size array type.
pub(super) fn array_len(ty: &MirType) -> Result<usize, EmitError> {
    match ty {
        MirType::Array(_, len) => Ok(*len),
        other => Err(unsupported(TARGET, format!("array operation on `{other:?}`"))),
    }
}

/// The source name of variant `tag` of `choice`.
fn variant_name<'a>(m: &'a JsCx<'_>, choice: &str, tag: i64) -> Result<&'a str, EmitError> {
    let variant = m.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == tag));
    variant.map(|v| v.name.as_str()).ok_or_else(|| unsupported(TARGET, format!("unknown variant #{tag} of `{choice}`")))
}

/// `({ tag: "V", a: .., b: .. })` (owning field values, written in evaluation order).
// @sace-calls owned
// @sace-calls js_tag
// @sace-calls js_ident
fn object(tag: Option<&str>, fields: &[(String, MirExpr)], m: &JsCx<'_>) -> Result<String, EmitError> {
    let mut parts: Vec<String> = tag.map(|t| format!("tag: {}", js_tag(t))).into_iter().collect();
    for (name, value) in fields {
        parts.push(format!("{}: {}", js_ident(name), owned(value, m)?));
    }
    Ok(format!("({{ {} }})", parts.join(", ")))
}

/// The all-zero value of `ty` (a choice's tag-0 variant with zeroed payload).
// @sace-calls js_tag
// @sace-calls js_ident
pub(super) fn zero(ty: &MirType, m: &JsCx<'_>) -> Result<String, EmitError> {
    let fields = |fs: &[sal_mir::mir::MirField]| -> Result<Vec<String>, EmitError> {
        fs.iter().map(|f| Ok(format!("{}: {}", js_ident(&f.name), zero(&f.ty, m)?))).collect()
    };
    Ok(match ty {
        MirType::Int(_) => "0n".into(),
        MirType::Float32 | MirType::Float64 => "0".into(),
        MirType::Bool => "false".into(),
        MirType::Decimal => "({ m: 0n, s: 0 })".into(),
        MirType::String => "\"\"".into(),
        MirType::Unit => "undefined".into(),
        MirType::Record(n) => match m.records.get(n) {
            Some(r) => format!("({{ {} }})", fields(&r.fields)?.join(", ")),
            None => return Err(unsupported(TARGET, format!("unknown record `{n}`"))),
        },
        MirType::Choice(n) => {
            let c = m.choices.get(n).ok_or_else(|| unsupported(TARGET, format!("unknown choice `{n}`")))?;
            let v = c.variants.iter().find(|v| v.tag == 0).or_else(|| c.variants.first());
            let v = v.ok_or_else(|| unsupported(TARGET, format!("empty choice `{n}`")))?;
            let tag = [format!("tag: {}", js_tag(&v.name))];
            format!("({{ {} }})", tag.into_iter().chain(fields(&v.fields)?).collect::<Vec<_>>().join(", "))
        }
        MirType::Array(elem, len) => format!("Array.from({{ length: {len} }}, () => {})", zero(elem, m)?),
        MirType::Slice(_) => "salTagSlice({ b: [], o: 0, n: 0 })".into(),
        other => return Err(unsupported(TARGET, format!("zero value of `{other:?}`"))),
    })
}

// @sace-calls int_bounds_args
fn unary(op: UnaryOp, ty: &MirType, v: &str) -> Result<String, EmitError> {
    Ok(match (op, ty) {
        (UnaryOp::Not, _) => format!("(!{v})"),
        (UnaryOp::Neg, MirType::Int(w)) => format!("salNeg({v}, {})", int_bounds_args(*w)),
        (UnaryOp::Neg, MirType::Decimal) => format!("salDecNeg({v})"),
        (UnaryOp::Neg, MirType::Float32) => format!("Math.fround(-({v}))"),
        (UnaryOp::Neg, MirType::Float64) => format!("(-({v}))"),
        (UnaryOp::BitNot, MirType::Int(w)) if w.is_signed() => format!("(~{v})"),
        (UnaryOp::BitNot, MirType::Int(w)) => format!("BigInt.asUintN({}, ~{v})", w.bit_width()),
        _ => return Err(unsupported(TARGET, format!("unary `{op:?}` on `{ty:?}`"))),
    })
}

/// `op` over rendered operands (`operand`: the left operand's type, `ty`: the result type).
// @sace-calls int_bounds_args
// @sace-calls is_composite
fn binary(op: BinOp, operand: &MirType, ty: &MirType, (l, r): (&str, &str)) -> Result<String, EmitError> {
    let arith = |name: &str| match ty {
        MirType::Int(w) => Ok(format!("sal{name}({l}, {r}, {})", int_bounds_args(*w))),
        MirType::Decimal if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) => Ok(format!("salDec{name}({l}, {r})")),
        MirType::Float32 => Ok(format!("Math.fround(({l}) {op} ({r}))")),
        MirType::Float64 => Ok(format!("(({l}) {op} ({r}))")),
        _ => Err(unsupported(TARGET, format!("operator `{op}` on `{ty:?}`"))),
    };
    let (bits, signed) = ty.int_width().map_or((64, true), |w| (w.bit_width(), w.is_signed()));
    let cmp = match op {
        BinOp::Add => return arith("Add"),
        BinOp::Sub => return arith("Sub"),
        BinOp::Mul => return arith("Mul"),
        BinOp::Div => return arith("Div"),
        BinOp::Rem => return arith("Rem"),
        BinOp::And | BinOp::Or if *operand == MirType::Bool => return Ok(format!("({l} {} {r})", if op == BinOp::And { "&&" } else { "||" })),
        BinOp::And | BinOp::Or => return Ok(format!("(!!({l}) {} !!({r}))", if op == BinOp::And { "&&" } else { "||" })),
        BinOp::Implies => return Err(unsupported(TARGET, "operator `implies` (monomorphization desugars it)")),
        BinOp::BitAnd => return Ok(format!("({l} & {r})")),
        BinOp::BitOr => return Ok(format!("({l} | {r})")),
        BinOp::BitXor => return Ok(format!("({l} ^ {r})")),
        BinOp::Shl => return Ok(format!("salShl({l}, {r}, {bits}, {signed})")),
        BinOp::Shr => return Ok(format!("salShr({l}, {r}, {bits})")),
        BinOp::Eq => "===",
        BinOp::Ne => "!==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
    };
    Ok(match operand {
        MirType::Decimal => format!("(salDecCmp({l}, {r}) {cmp} 0)"),
        t if is_composite(t) && op == BinOp::Eq => format!("salEq({l}, {r})"),
        t if is_composite(t) && op == BinOp::Ne => format!("(!salEq({l}, {r}))"),
        MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool => format!("({l} {cmp} {r})"),
        MirType::String if matches!(op, BinOp::Eq | BinOp::Ne) => format!("({l} {cmp} {r})"),
        MirType::String => format!("(salStrCmp({l}, {r}) {cmp} 0)"),
        other => return Err(unsupported(TARGET, format!("comparison `{op}` on `{other:?}`"))),
    })
}

/// Checked conversion of rendered `v` from `src` into `dst`.
// @sace-calls int_bounds_args
fn cast(src: &MirType, dst: &MirType, v: &str) -> Result<String, EmitError> {
    use MirType::{Bool, Decimal, Float32, Float64, Int};
    Ok(match (src, dst) {
        (Int(s), Int(d)) if s == d || IntWidth::can_widen(*s, *d) => v.to_string(),
        (Int(_), Int(d)) => format!("salCastInt({v}, {})", int_bounds_args(*d)),
        (Float32 | Float64, Int(d)) => format!("salFloatToInt({v}, {})", int_bounds_args(*d)),
        (Int(_), Float32) => format!("Math.fround(Number({v}))"),
        (Int(_), Float64) => format!("Number({v})"),
        (Float64, Float32) => format!("Math.fround({v})"),
        (Float32 | Float64, Float64) | (Float32, Float32) => v.to_string(),
        (Int(_), Decimal) => format!("salDecFromInt({v})"),
        (Float32 | Float64, Decimal) => format!("salDecFromFloat({v})"),
        (Decimal, Int(d)) => format!("salDecToInt({v}, {})", int_bounds_args(*d)),
        (Decimal, Float32) => format!("Math.fround(salDecToFloat({v}))"),
        (Decimal, Float64) => format!("salDecToFloat({v})"),
        (Bool, Int(_)) => format!("({v} ? 1n : 0n)"),
        (Int(_), Bool) => format!("({v} !== 0n)"),
        _ => return Err(unsupported(TARGET, format!("cast from `{src:?}` to `{dst:?}`"))),
    })
}

/// A user function (by its mangled name), a structural-hash helper, or a host extern (looked up
/// by its native symbol among `globalThis`'s own properties at call time, with composite values
/// cloned so the host never aliases SAL storage); `edit` places are passed by reference.
// @sace-calls check_mir_aliasing
// @sace-calls is_hash_fn
// @sace-calls place
// @sace-calls expr
// @sace-calls owned
// @sace-calls str_lit
// @sace-calls js_global
// @sace-calls extern_symbol
fn call(callee: &str, args: &[MirArg], m: &JsCx<'_>) -> Result<String, EmitError> {
    let modes: Vec<ParamMode> = match (m.function(callee), m.extern_fn(callee)) {
        (Some(f), _) => f.params.iter().map(|p| p.mode).collect(),
        (None, Some(e)) => e.params.iter().map(|p| p.mode).collect(),
        (None, None) => return Err(unsupported(TARGET, format!("call to `{callee}`"))),
    };
    check_mir_aliasing(args, &modes, TARGET)?;
    let host = !is_hash_fn(callee) && m.function(callee).is_none();
    let rendered: Result<Vec<String>, EmitError> = args.iter().map(|a| match a {
        MirArg::Value(v) if host => owned(v, m),
        MirArg::Value(v) => expr(v, m),
        MirArg::Place(p) => Ok(place(p)),
    }).collect();
    let head = if is_hash_fn(callee) {
        callee.to_string()
    } else if host {
        format!("salExtern({})", str_lit(sal_mir::mir::extern_symbol(callee)))
    } else {
        js_global(callee)
    };
    Ok(format!("{head}({})", rendered?.join(", ")))
}

/// The UTF-8 text and exact Decimal128 builtins and `Slice<T>` views over rendered operands
/// (`{ b, o, n }` views from `p112_views`, tagged by `salTagSlice` so `salEq` compares their
/// elements; byte access is bounds checked through `salSliceGet`).
fn builtin(name: &str, ops: &[String]) -> Option<String> {
    Some(match (name, ops) {
        ("sal_rt_str_eq", [a, b]) => format!("(({a}) === ({b}))"),
        ("sal_rt_str_len", [s]) => format!("BigInt(salUtf8({s}).length)"),
        ("sal_rt_str_byte_at", [s, i]) => format!("BigInt(salSliceGet(salSlice(salUtf8({s})), {i}))"),
        ("sal_rt_dec_from_int", [v]) => format!("salDecFromInt({v})"),
        ("sal_rt_dec_from_scaled", [mant, scale]) => format!("salDecFromScaled({mant}, {scale})"),
        ("sal_rt_dec_add", [a, b]) => format!("salDecAdd({a}, {b})"),
        ("sal_rt_dec_sub", [a, b]) => format!("salDecSub({a}, {b})"),
        ("sal_rt_dec_mul", [a, b]) => format!("salDecMul({a}, {b})"),
        ("sal_rt_dec_eq", [a, b]) => format!("(salDecCmp({a}, {b}) === 0)"),
        ("sal_rt_dec_lt", [a, b]) => format!("(salDecCmp({a}, {b}) < 0)"),
        ("sal_rt_dec_mantissa", [v]) => format!("salDecMantissa({v})"),
        ("sal_rt_dec_scale", [v]) => format!("BigInt(({v}).s)"),

        _ => return None,
    })
}

/// Renders every expression of `args`, left to right.
// @sace-calls expr
fn exprs(args: &[MirExpr], m: &JsCx<'_>) -> Result<Vec<String>, EmitError> {
    args.iter().map(|a| expr(a, m)).collect()
}

// @sace-calls float_lit
// @sace-calls int_lit
// @sace-calls str_lit
// @sace-calls dec_lit
// @sace-calls zero
// @sace-calls js_local
// @sace-calls js_ident
// @sace-calls unary
// @sace-calls binary
// @sace-calls cast
// @sace-calls call
// @sace-calls builtin
// @sace-calls exprs
// @sace-calls object
// @sace-calls variant_name
// @sace-calls owned
// @sace-calls array_len
// @sace-calls render_float_math
// @sace-calls js_proved_expr
pub(super) fn expr(e: &MirExpr, m: &JsCx<'_>) -> Result<String, EmitError> {
    if let Some(js) = js_proved_expr(e, m)? {
        return Ok(js);
    }
    Ok(match &e.kind {
        MirExprKind::Int(n) => match e.ty {
            MirType::Int(_) => int_lit(*n),
            MirType::Float32 | MirType::Float64 => format!("({n})"),
            _ => return Err(unsupported(TARGET, format!("integer literal of type `{:?}`", e.ty))),
        },
        MirExprKind::Float(f) => float_lit(*f, e.ty == MirType::Float32),
        MirExprKind::Bool(b) => b.to_string(),
        MirExprKind::Str(s) => str_lit(s),
        MirExprKind::DecLit(text) => dec_lit(text)?,
        MirExprKind::Zero => zero(&e.ty, m)?,
        MirExprKind::Local(name) => js_local(name),
        MirExprKind::Field { base, field } => format!("{}.{}", expr(base, m)?, js_ident(field)),
        MirExprKind::Unary { op, operand } => unary(*op, &e.ty, &expr(operand, m)?)?,
        MirExprKind::Binary { op, lhs, rhs } => binary(*op, &lhs.ty, &e.ty, (&expr(lhs, m)?, &expr(rhs, m)?))?,
        MirExprKind::Cast(inner) => cast(&inner.ty, &e.ty, &expr(inner, m)?)?,
        MirExprKind::Call { callee, args } => call(callee, args, m)?,
        MirExprKind::Runtime { symbol, args, .. } => builtin(symbol, &exprs(args, m)?).ok_or_else(|| unsupported(TARGET, format!("runtime builtin `{symbol}`")))?,
        MirExprKind::View { op, args } => render_view(TARGET, *op, &exprs(args, m)?, "", 0).ok_or_else(|| unsupported(TARGET, format!("view operation `{op:?}`")))?,
        MirExprKind::FloatMath { op, args } => render_float_math(FloatLang::Js, TARGET, *op, e.ty == MirType::Float32, &exprs(args, m)?)?,
        MirExprKind::Record { fields, .. } => object(None, fields, m)?,
        MirExprKind::Variant { choice, tag, fields } => object(Some(variant_name(m, choice, *tag)?), fields, m)?,
        MirExprKind::ArrayLit(values) => {
            let values: Result<Vec<String>, EmitError> = values.iter().map(|v| owned(v, m)).collect();
            format!("[{}]", values?.join(", "))
        }
        MirExprKind::ArrayGet { array, index } => format!("{}[salIndex({}, {})]", expr(array, m)?, expr(index, m)?, array_len(&array.ty)?),
        MirExprKind::Rotate { left, value, count } => {
            let w = e.ty.int_width().ok_or_else(|| unsupported(TARGET, format!("rotate on `{:?}`", e.ty)))?;
            format!("salRot({}, {}, {}, {}, {left})", expr(value, m)?, expr(count, m)?, w.bit_width(), w.is_signed())
        }
        MirExprKind::Wrapping { op, lhs, rhs } => {
            use sal_mir::mir::WrapOp;
            let w = e.ty.int_width().ok_or_else(|| unsupported(TARGET, format!("wrapping on `{:?}`", e.ty)))?;
            let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
            let wrap = if w.is_signed() { "asIntN" } else { "asUintN" };
            format!("BigInt.{wrap}({}, ({}) {sym} ({}))", w.bit_width(), expr(lhs, m)?, expr(rhs, m)?)
        }
        MirExprKind::BitCount(kind, value) => {
            use sal_mir::mir::BitCount;
            let w = value.ty.int_width().ok_or_else(|| unsupported(TARGET, format!("bit count on `{:?}`", value.ty)))?;
            let v = expr(value, m)?;
            match kind {
                BitCount::Ones => format!("salPopCount({v}, {})", w.bit_width()),
                _ => format!("salCountZeros({v}, {}, {})", w.bit_width(), *kind == BitCount::Leading),
            }
        }
        MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => return Err(unsupported(TARGET, "Own<T> boxes")),
    })
}

//! `SAL-MIR` expressions as Rust 2024: checked integer arithmetic through the registered
//! `sal_*` helpers, exact `SalDecimal` operations, UTF-8 `String` builtins, bounds-checked
//! arrays and `&[T]` views. Non-`Copy` values are cloned on every read, so a source value is
//! never moved; `edit` parameters are `&mut T` and `read` records are `&T`.

use super::rust_ops::{TARGET, rs_cast, rs_decimal_lit, rs_float_lit, rs_ident, rs_int_lit, rs_item_name, rs_local};
use super::rust_call::{rs_array_get, rs_call};
use super::rust_runtime::{RsUses, rs_int_info, rs_shift_helper, rs_use_views};
use super::super::p112_views::{render_view, view_type};
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirType, ViewOp};
use sal_core::ast::{BinOp, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

/// Printer state: the module, the helpers used so far, and the current function's locals.
pub struct RsCx<'m> {
    pub mir: &'m MirModule,
    pub uses: RsUses,
    /// Reference parameters of the current function (`true`: `&mut T`, `false`: `&T`).
    pub refs: BTreeMap<String, bool>,
    /// Locals the current function assigns or lends as `edit` (declared `mut`).
    pub mutated: BTreeSet<String>,
    /// Slice locals mutated in place (`sliceSet` or passed as `edit Slice<T>`).
    pub slice_edited: BTreeSet<String>,
    /// Active `&mut [T]` slice bindings (`edit buf: Slice<T>` params or `slice_edited` locals).
    pub mut_slices: BTreeSet<String>,
    /// `__sal_h<n>` operand snapshots taken so far in the current function.
    pub temps: usize,
}

/// The Rust type of `ty` (`unit` aliases are already resolved by `SAL-MIR`).
// @sace-calls rs_item_name
// @sace-calls rs_int_info
// @sace-calls view_type
pub fn rs_ty(ty: &MirType, uses: &mut RsUses) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) => rs_int_info(*w).0.to_string(),
        MirType::Float32 => "f32".to_string(),
        MirType::Float64 => "f64".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Unit => "()".to_string(),
        MirType::String => "String".to_string(),
        MirType::Bytes => "Vec<u8>".to_string(),
        MirType::Decimal => {
            uses.uses_decimal = true;
            "SalDecimal".to_string()
        }
        MirType::Record(n) | MirType::Choice(n) => rs_item_name(n),
        MirType::Array(_, 0) => return Err(unsupported(TARGET, "zero-length Array")),
        MirType::Array(elem, n) => format!("[{}; {n}]", rs_ty(elem, uses)?),
        MirType::Slice(elem) => view_type(TARGET, &rs_ty(elem, uses)?),
        MirType::StrSlice | MirType::Handle | MirType::Container(..) | MirType::Own(_) => {
            return Err(unsupported(TARGET, format!("type `{ty:?}`")));
        }
    })
}

/// `true` for values that are not `Copy` in Rust and are therefore cloned when read.
pub fn needs_clone(ty: &MirType) -> bool {
    match ty {
        MirType::String | MirType::Bytes | MirType::Record(_) | MirType::Choice(_) => true,
        MirType::Array(elem, _) => needs_clone(elem),
        _ => false,
    }
}

/// `x`, `x.a.b` as `(local, fields)` when `e` reads a local path.
pub fn local_path(e: &MirExpr) -> Option<(&str, Vec<&str>)> {
    match &e.kind {
        MirExprKind::Local(l) => Some((l.as_str(), Vec::new())),
        MirExprKind::Field { base, field } => local_path(base).map(|(l, mut fs)| {
            fs.push(field.as_str());
            (l, fs)
        }),
        _ => None,
    }
}

/// A local path as a Rust place: a bare reference parameter is dereferenced (`(*x)`), its
/// fields auto-deref (`x.a`).
// @sace-calls rs_local
// @sace-calls rs_ident
pub fn place_path<S: AsRef<str>>(cx: &RsCx<'_>, local: &str, fields: &[S]) -> String {
    let root = rs_local(local);
    if fields.is_empty() && cx.refs.contains_key(local) {
        return format!("(*{root})");
    }
    if fields.is_empty() && cx.mut_slices.contains(local) {
        return format!("(&*{root})");
    }
    fields.iter().fold(root, |acc, f| format!("{acc}.{}", rs_ident(f.as_ref())))
}

/// `e` borrowed in place when it is a local path (no clone), else as a value.
// @sace-calls local_path
// @sace-calls place_path
pub fn rs_operand(cx: &mut RsCx<'_>, e: &MirExpr) -> Result<String, EmitError> {
    match local_path(e) {
        Some((local, fields)) => Ok(place_path(cx, local, &fields)),
        None => rs_expr(cx, e),
    }
}

/// `true` when `text` is one balanced parenthesized group (conservatively `false` around
/// string literals, whose parentheses do not nest).
pub fn is_grouped(text: &str) -> bool {
    let Some(inner) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else { return false };
    let mut depth = 0_i32;
    !text.contains('"')
        && inner.chars().all(|c| {
            depth += match c {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            depth >= 0
        })
}

fn cloned(text: &str) -> String {
    if text.starts_with('(') { format!("{text}.clone()") } else { format!("({text}).clone()") }
}

/// The Rust text of `e` (calls and element reads go through `rust_call`).
// @sace-calls rs_float_lit
// @sace-calls rs_decimal_lit
// @sace-calls rs_cast
// @sace-calls rs_int_lit
// @sace-calls rs_zero
// @sace-calls rs_call
// @sace-calls rs_runtime
// @sace-calls rs_view
// @sace-calls rs_aggregate
// @sace-calls rs_unary
// @sace-calls rs_binary
// @sace-calls rs_array_get
// @sace-calls rs_shift_helper
pub fn rs_expr(cx: &mut RsCx<'_>, e: &MirExpr) -> Result<String, EmitError> {
    match &e.kind {
        MirExprKind::Int(n) => match &e.ty {
            MirType::Int(w) => rs_int_lit(*n, *w),
            MirType::Bool => Ok((*n != 0).to_string()),
            other => Err(unsupported(TARGET, format!("integer literal of type `{other:?}`"))),
        },
        MirExprKind::Float(v) => Ok(rs_float_lit(*v, e.ty == MirType::Float32)),
        MirExprKind::Bool(b) => Ok(b.to_string()),
        MirExprKind::Str(s) => Ok(format!("{s:?}.to_string()")),
        MirExprKind::DecLit(text) => rs_decimal_lit(text, &mut cx.uses),
        MirExprKind::Zero => rs_zero(cx, &e.ty, 0),
        MirExprKind::Local(_) | MirExprKind::Field { .. } => {
            let text = match &e.kind {
                MirExprKind::Field { base, field } if local_path(base).is_none() => format!("({}).{}", rs_expr(cx, base)?, rs_ident(field)),
                _ => rs_operand(cx, e)?,
            };
            Ok(if needs_clone(&e.ty) { cloned(&text) } else { text })
        }
        MirExprKind::Unary { op, operand } => rs_unary(cx, *op, operand),
        MirExprKind::Binary { op, lhs, rhs } => rs_binary(cx, *op, lhs, rhs),
        MirExprKind::Cast(inner) => {
            let text = rs_expr(cx, inner)?;
            rs_cast(&inner.ty, &e.ty, &text, &mut cx.uses)
        }
        MirExprKind::Call { callee, args } => rs_call(cx, callee, args),
        MirExprKind::Runtime { symbol, args, .. } => rs_runtime(cx, symbol, args),
        MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_) => rs_aggregate(cx, e),
        MirExprKind::ArrayGet { array, index } => rs_array_get(cx, array, index, &e.ty),
        MirExprKind::Rotate { left, value, count } => {
            let (MirType::Int(w), MirType::Int(cw)) = (&value.ty, &count.ty) else {
                return Err(unsupported(TARGET, "non-integer rotate"));
            };
            let helper = rs_shift_helper(&mut cx.uses, if *left { "rotl" } else { "rotr" }, *w, *cw);
            Ok(format!("{helper}({}, {})", rs_expr(cx, value)?, rs_expr(cx, count)?))
        }
        MirExprKind::Wrapping { op, lhs, rhs } => {
            use sal_mir::mir::WrapOp;
            let method = match op { WrapOp::Add => "wrapping_add", WrapOp::Sub => "wrapping_sub", WrapOp::Mul => "wrapping_mul" };
            Ok(format!("({}).{method}({})", rs_expr(cx, lhs)?, rs_expr(cx, rhs)?))
        }
        MirExprKind::BitCount(kind, value) => {
            use sal_mir::mir::BitCount;
            let method = match kind {
                BitCount::Ones => "count_ones",
                BitCount::Leading => "leading_zeros",
                BitCount::Trailing => "trailing_zeros",
            };
            Ok(format!("i64::from(({}).{method}())", rs_expr(cx, value)?))
        }
        MirExprKind::View { op, args } => rs_view(cx, *op, args),
        MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => Err(unsupported(TARGET, "Own<T> boxes")),
    }
}

// @sace-calls rs_int_info
// @sace-calls is_grouped
fn rs_unary(cx: &mut RsCx<'_>, op: UnaryOp, operand: &MirExpr) -> Result<String, EmitError> {
    let x = rs_expr(cx, operand)?;
    Ok(match (op, &operand.ty) {
        (UnaryOp::Not, _) if is_grouped(&x) => format!("!{x}"),
        (UnaryOp::Not, _) => format!("!({x})"),
        (UnaryOp::BitNot, _) => format!("(!{x})"),
        (UnaryOp::Neg, MirType::Int(w)) => {
            cx.uses.arith_widths.insert(*w);
            let t = rs_int_info(*w).0;
            if w.is_signed() { format!("sal_neg_{t}({x})") } else { format!("sal_sub_{t}(0_{t}, {x})") }
        }
        (UnaryOp::Neg, MirType::Decimal) => {
            cx.uses.uses_decimal = true;
            format!("({x}).neg()")
        }
        (UnaryOp::Neg, _) => format!("-({x})"),
    })
}

// @sace-calls rs_shift_helper
// @sace-calls rs_int_info
fn rs_binary(cx: &mut RsCx<'_>, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
    let compare = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
    let (l, r) = if compare { (rs_operand(cx, lhs)?, rs_operand(cx, rhs)?) } else { (rs_expr(cx, lhs)?, rs_expr(cx, rhs)?) };
    let tag = match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::Div => "div",
        BinOp::Rem => "rem",
        _ => "",
    };
    Ok(match (op, &lhs.ty, &rhs.ty) {
        (BinOp::And, ..) => format!("({l} && {r})"),
        (BinOp::Or, ..) => format!("({l} || {r})"),
        (BinOp::Shl | BinOp::Shr, MirType::Int(w), MirType::Int(cw)) => {
            format!("{}({l}, {r})", rs_shift_helper(&mut cx.uses, if op == BinOp::Shl { "shl" } else { "shr" }, *w, *cw))
        }
        (BinOp::BitAnd, ..) => format!("({l} & {r})"),
        (BinOp::BitOr, ..) => format!("({l} | {r})"),
        (BinOp::BitXor, ..) => format!("({l} ^ {r})"),
        (_, MirType::Int(w), _) if !tag.is_empty() => {
            cx.uses.arith_widths.insert(*w);
            format!("sal_{tag}_{}({l}, {r})", rs_int_info(*w).0)
        }
        (BinOp::Add | BinOp::Sub | BinOp::Mul, MirType::Decimal, _) => {
            cx.uses.uses_decimal = true;
            format!("({l}).{tag}({r})")
        }
        (BinOp::Div | BinOp::Rem, MirType::Decimal, _) => return Err(unsupported(TARGET, format!("Decimal `{op}`"))),
        (BinOp::Shl | BinOp::Shr, ..) => return Err(unsupported(TARGET, "non-integer shift")),
        _ => format!("({l} {op} {r})"),
    })
}

/// The UTF-8 `String` and exact `Decimal` runtime builtins (any other `sal_rt_*` fails closed).
// @sace-calls rs_use_views
fn rs_runtime(cx: &mut RsCx<'_>, symbol: &str, args: &[MirExpr]) -> Result<String, EmitError> {
    let ops = args.iter().map(|a| rs_operand(cx, a)).collect::<Result<Vec<String>, EmitError>>()?;
    cx.uses.uses_decimal |= symbol.starts_with("sal_rt_dec_");
    Ok(match (symbol, ops.as_slice()) {
        ("sal_rt_str_eq", [a, b]) => format!("(({a}) == ({b}))"),
        ("sal_rt_str_len", [s]) => format!("(({s}).len() as i64)"),
        ("sal_rt_str_byte_at", [s, i]) => {
            rs_use_views(&mut cx.uses);
            format!("i64::from(sal_slice_get(({s}).as_bytes(), ({i}) as i64))")
        }
        ("sal_rt_dec_from_int", [v]) => format!("SalDecimal::from_int({v})"),
        ("sal_rt_dec_from_scaled", [m, s]) => format!("SalDecimal::from_scaled({m}, {s})"),
        ("sal_rt_dec_add", [a, b]) => format!("({a}).add({b})"),
        ("sal_rt_dec_sub", [a, b]) => format!("({a}).sub({b})"),
        ("sal_rt_dec_mul", [a, b]) => format!("({a}).mul({b})"),
        ("sal_rt_dec_eq", [a, b]) => format!("({a} == {b})"),
        ("sal_rt_dec_lt", [a, b]) => format!("({a} < {b})"),
        ("sal_rt_dec_mantissa", [d]) => format!("({d}).mantissa_i64()"),
        ("sal_rt_dec_scale", [d]) => format!("({d}).scale_i64()"),
        _ => return Err(unsupported(TARGET, format!("runtime builtin `{symbol}`"))),
    })
}

/// `Slice<T>` views as `&[T]` through the shared `render_view` spellings.
// @sace-calls rs_use_views
// @sace-calls render_view
// @sace-calls render_view
fn rs_view(cx: &mut RsCx<'_>, op: ViewOp, args: &[MirExpr]) -> Result<String, EmitError> {
    let callee = match op {
        ViewOp::AsSlice => "asSlice",
        ViewOp::SubSlice => "subSlice",
        ViewOp::SliceGet => "sliceGet",
        ViewOp::SliceLength => "sliceLength",
        _ => return Err(unsupported(TARGET, "StrSlice views")),
    };
    if op == ViewOp::AsSlice && args.first().and_then(local_path).is_none() {
        return Err(unsupported(TARGET, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"));
    }
    rs_use_views(&mut cx.uses);
    let ops = args.iter().map(|a| rs_operand(cx, a)).collect::<Result<Vec<String>, EmitError>>()?;
    render_view(TARGET, callee, &ops, "", 0).ok_or_else(|| unsupported(TARGET, format!("`{callee}` with {} operand(s)", ops.len())))
}

/// Record / variant constructors and array literals.
// @sace-calls rs_item_name
// @sace-calls rs_ident
fn rs_aggregate(cx: &mut RsCx<'_>, e: &MirExpr) -> Result<String, EmitError> {
    let mir = cx.mir;
    let fields_of = |cx: &mut RsCx<'_>, fields: &[(String, MirExpr)]| -> Result<String, EmitError> {
        let parts = fields.iter().map(|(f, v)| Ok(format!("{}: {}", rs_ident(f), rs_expr(cx, v)?)));
        Ok(parts.collect::<Result<Vec<String>, EmitError>>()?.join(", "))
    };
    match &e.kind {
        MirExprKind::Record { name, fields } => Ok(format!("{} {{ {} }}", rs_item_name(name), fields_of(cx, fields)?)),
        MirExprKind::Variant { choice, tag, fields } => {
            let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
            let name = variant.map(|v| rs_item_name(&v.name)).ok_or_else(|| unsupported(TARGET, format!("unknown variant of `{choice}`")))?;
            let head = format!("{}::{name}", rs_item_name(choice));
            if variant.is_some_and(|v| v.fields.is_empty()) {
                return Ok(head);
            }
            Ok(format!("{head} {{ {} }}", fields_of(cx, fields)?))
        }
        MirExprKind::ArrayLit(items) => {
            let parts = items.iter().map(|v| rs_expr(cx, v)).collect::<Result<Vec<String>, EmitError>>()?;
            Ok(format!("[{}]", parts.join(", ")))
        }
        _ => Err(unsupported(TARGET, "aggregate")),
    }
}

/// The all-zero value of `ty` (`SAL-MIR` `Zero`: fallthrough results and branch joins).
// @sace-calls rs_item_name
// @sace-calls rs_ident
// @sace-calls rs_int_lit
fn rs_zero(cx: &mut RsCx<'_>, ty: &MirType, depth: usize) -> Result<String, EmitError> {
    if depth > 64 {
        return Err(unsupported(TARGET, format!("cyclic type `{ty:?}`")));
    }
    let mir = cx.mir;
    let fields = |cx: &mut RsCx<'_>, fs: &[sal_mir::mir::MirField]| -> Result<String, EmitError> {
        let parts = fs.iter().map(|f| Ok(format!("{}: {}", rs_ident(&f.name), rs_zero(cx, &f.ty, depth + 1)?)));
        Ok(parts.collect::<Result<Vec<String>, EmitError>>()?.join(", "))
    };
    Ok(match ty {
        MirType::Int(w) => rs_int_lit(0, *w)?,
        MirType::Float32 => "0.0_f32".to_string(),
        MirType::Float64 => "0.0_f64".to_string(),
        MirType::Bool => "false".to_string(),
        MirType::Unit => "()".to_string(),
        MirType::String => "String::new()".to_string(),
        MirType::Bytes => "Vec::new()".to_string(),
        MirType::Decimal => rs_decimal_lit("0", &mut cx.uses)?,
        MirType::Slice(_) => "&[]".to_string(),
        MirType::Array(elem, n) => format!("std::array::from_fn::<_, {n}, _>(|_| {})", rs_zero(cx, elem, depth + 1)?),
        MirType::Record(name) => {
            let rec = mir.records.get(name).ok_or_else(|| unsupported(TARGET, format!("unknown record `{name}`")))?;
            format!("{} {{ {} }}", rs_item_name(name), fields(cx, &rec.fields)?)
        }
        MirType::Choice(name) => {
            let first = mir.choices.get(name).and_then(|c| c.variants.iter().min_by_key(|v| v.tag));
            let v = first.ok_or_else(|| unsupported(TARGET, format!("empty choice `{name}`")))?;
            let head = format!("{}::{}", rs_item_name(name), rs_item_name(&v.name));
            if v.fields.is_empty() { head } else { format!("{head} {{ {} }}", fields(cx, &v.fields)?) }
        }
        other => return Err(unsupported(TARGET, format!("type `{other:?}`"))),
    })
}

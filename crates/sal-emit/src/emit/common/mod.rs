use super::EmitError;
use super::p111_walk::Node;
use super::p112::walk_fn;
use sal_core::ast::{CallArg, Expr, Item, Module, ParamMode};
use sal_core::numeric::{Decimal128, IntWidth, float_to_int_bounds_f32, float_to_int_bounds_f64};

pub fn unsupported(target: &'static str, construct: impl Into<String>) -> EmitError {
    EmitError::Unsupported {
        target,
        construct: construct.into(),
    }
}

pub fn parse_decimal_lit(
    raw: &str,
    neg: bool,
    target: &'static str,
) -> Result<Decimal128, EmitError> {
    let text = if neg {
        format!("-{raw}")
    } else {
        raw.to_string()
    };
    Decimal128::parse_str(&text)
        .map_err(|_| unsupported(target, format!("invalid Decimal literal `{text}`")))
}

/// Field-path MVS aliasing between the arguments of one call (mirrors `sal-core`'s checker):
/// two places conflict iff one segment path is a prefix of the other and at least one is
/// `edit` / `take`; `take` always moves the whole root variable.
pub fn check_call_aliasing(args: &[CallArg], target: &'static str) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, ParamMode)> = Vec::with_capacity(args.len());
    for arg in args {
        let Some(mut path) = arg.expr.place_path() else { continue };
        if arg.mode == ParamMode::Take {
            path.truncate(1);
        }
        let clash = seen.iter().any(|(prev, mode)| {
            prev.iter().zip(&path).all(|(a, b)| a == b)
                && (*mode != ParamMode::Read || arg.mode != ParamMode::Read)
        });
        if clash {
            return Err(unsupported(target, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, arg.mode));
    }
    Ok(())
}

/// Fails closed on AST-level MVS-aliased call arguments across every function of `module`.
// @sace-calls walk_fn
// @sace-calls check_call_aliasing
pub(crate) fn check_module_ast_aliasing(module: &Module, target: &'static str) -> Result<(), EmitError> {
    let mut found = Ok(());
    for item in &module.items {
        let Item::Fn(f) = item else { continue };
        walk_fn(f, &mut |node| {
            if let (Ok(()), Node::Expr(Expr::Call { args, .. })) = (&found, node) {
                found = check_call_aliasing(args, target);
            }
        });
    }
    found
}

/// Unsigned counterpart of the same bit width (`Int8 -> UInt8`, etc.).
#[must_use]
pub(crate) const fn unsigned_width(w: IntWidth) -> IntWidth {
    match w {
        IntWidth::Int8 | IntWidth::UInt8 => IntWidth::UInt8,
        IntWidth::Int16 | IntWidth::UInt16 => IntWidth::UInt16,
        IntWidth::Int32 | IntWidth::UInt32 => IntWidth::UInt32,
        IntWidth::Int64 | IntWidth::UInt64 => IntWidth::UInt64,
        IntWidth::Int128 | IntWidth::UInt128 => IntWidth::UInt128,
    }
}

/// Exact IEEE-754 float-to-integer range `(lo_inclusive, lo, hi, promote_hi_f64)` derived from
/// [`sal_core::numeric::float_to_int_bounds_f32`] / [`float_to_int_bounds_f64`].
#[must_use]
pub(crate) fn float_int_bounds_lit(is_f32: bool, dst: IntWidth) -> (bool, String, String, bool) {
    if is_f32 {
        let b = float_to_int_bounds_f32(dst);
        if b.hi.is_infinite() {
            let b64 = float_to_int_bounds_f64(dst);
            (b.lo_inclusive, format!("{:?}", b.lo), format!("{:?}", b64.hi), true)
        } else {
            (b.lo_inclusive, format!("{:?}", b.lo), format!("{:?}", b.hi), false)
        }
    } else {
        let b = float_to_int_bounds_f64(dst);
        (b.lo_inclusive, format!("{:?}", b.lo), format!("{:?}", b.hi), false)
    }
}

pub fn escape_quoted_str(s: &str, mut extra: impl FnMut(&mut String, char) -> bool) -> String {
    const ESC: [(char, &str); 5] = [('\\', "\\\\"), ('"', "\\\""), ('\n', "\\n"), ('\r', "\\r"), ('\t', "\\t")];
    let mut out = String::from('"');
    for ch in s.chars() {
        if let Some((_, e)) = ESC.iter().find(|(k, _)| *k == ch) {
            out.push_str(e);
        } else if !extra(&mut out, ch) {
            out.push(ch);
        }
    }
    out.push('"');
    out
}

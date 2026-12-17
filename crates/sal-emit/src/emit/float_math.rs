//! Source spelling of `SAL-MIR` float intrinsics ([`MirExprKind::FloatMath`]) for the C11,
//! Rust, Swift, Kotlin, JS and WGSL emitters (ST lowers through its own helper functions).
//! Every spelling is a native, allocation-free library call or builtin; `gpuSample*` texture
//! reads exist only on WGSL, and `Float64` never reaches WGSL (its gate rejects 64-bit scalars).

use super::EmitError;
use super::common::unsupported;
use super::mir_common::{MirNode, walk_module};
use sal_mir::mir::{FloatOp, MirExprKind, MirModule};

/// Which source language spells the call.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FloatLang {
    C,
    Rust,
    Swift,
    Kotlin,
    Js,
    Wgsl,
    Glsl,
}

/// The common `Math.` / `kotlin.math.` / WGSL builtin name (`log` is the natural logarithm).
const fn plain_name(op: FloatOp) -> &'static str {
    match op {
        FloatOp::Abs => "abs",
        FloatOp::Min => "min",
        FloatOp::Max => "max",
        other => other.libm(),
    }
}

/// Rust `f32::` / `f64::` method name.
const fn rust_name(op: FloatOp) -> &'static str {
    match op {
        FloatOp::Ln => "ln",
        FloatOp::Pow => "powf",
        other => plain_name(other),
    }
}

/// `op(args)` on `Float32` (`narrow`) or `Float64` operands, already rendered in evaluation order.
///
/// # Errors
/// [`EmitError::Unsupported`] for a texture sample off WGSL, `Float64` on WGSL, or a wrong arity.
// @sace-calls plain_name
// @sace-calls rust_name
// @sace-calls swift_call
// @sace-calls kotlin_call
// @sace-calls wgsl_call
// @sace-calls glsl_call
pub(crate) fn render_float_math(lang: FloatLang, target: &'static str, op: FloatOp, narrow: bool, args: &[String]) -> Result<String, EmitError> {
    if args.len() != op.arity() {
        return Err(unsupported(target, format!("float intrinsic {op:?} with {} operand(s)", args.len())));
    }
    if op.is_gpu_sample() && !matches!(lang, FloatLang::Wgsl | FloatLang::Glsl) {
        return Err(unsupported(target, "`gpuSample*` texture reads (GPU targets only)"));
    }
    let joined = args.join(", ");
    Ok(match lang {
        FloatLang::C => format!("{}{}({joined})", op.libm(), if narrow { "f" } else { "" }),
        FloatLang::Rust => format!("{}::{}({joined})", if narrow { "f32" } else { "f64" }, rust_name(op)),
        FloatLang::Js if narrow => format!("Math.fround(Math.{}({joined}))", plain_name(op)),
        FloatLang::Js => format!("Math.{}({joined})", plain_name(op)),
        FloatLang::Swift => swift_call(op, args),
        FloatLang::Kotlin => kotlin_call(op, narrow, args),
        FloatLang::Wgsl | FloatLang::Glsl if !narrow => return Err(unsupported(target, "`Float64` float intrinsics")),
        FloatLang::Wgsl => wgsl_call(op, args),
        FloatLang::Glsl => glsl_call(op, args),
    })
}

/// Swift standard-library methods for the exact ops, Foundation (Darwin / Glibc) for the rest.
fn swift_call(op: FloatOp, args: &[String]) -> String {
    let a = args.first().map_or("", String::as_str);
    match op {
        FloatOp::Sqrt => format!("({a}).squareRoot()"),
        FloatOp::Floor => format!("({a}).rounded(.down)"),
        FloatOp::Ceil => format!("({a}).rounded(.up)"),
        FloatOp::Trunc => format!("({a}).rounded(.towardZero)"),
        FloatOp::Min | FloatOp::Max => format!("Swift.{}({})", plain_name(op), args.join(", ")),
        _ => format!("{}({})", plain_name(op), args.join(", ")),
    }
}

/// `kotlin.math` functions (`truncate`, `ln`); `pow` through `java.lang.Math` on `Double`.
fn kotlin_call(op: FloatOp, narrow: bool, args: &[String]) -> String {
    let joined = args.join(", ");
    match op {
        FloatOp::Pow if narrow => format!("Math.pow(({}).toDouble(), ({}).toDouble()).toFloat()", args[0], args[1]),
        FloatOp::Pow => format!("Math.pow({joined})"),
        FloatOp::Trunc => format!("kotlin.math.truncate({joined})"),
        FloatOp::Ln => format!("kotlin.math.ln({joined})"),
        _ => format!("kotlin.math.{}({joined})", plain_name(op)),
    }
}

/// WGSL builtins; a texture sample reads mip level 0 of `sal_tex` through `sal_samp`, which is
/// valid in compute and fragment stages and in non-uniform control flow.
fn wgsl_call(op: FloatOp, args: &[String]) -> String {
    match op.channel() {
        Some(ch) => format!("textureSampleLevel(sal_tex, sal_samp, vec2<f32>({}), 0.0).{ch}", args.join(", ")),
        None => format!("{}({})", plain_name(op), args.join(", ")),
    }
}

/// GLSL ES 3.00 builtins (`atan(y, x)` is the two-argument arctangent); a texture sample reads
/// mip level 0 of `sal_tex` with `textureLod`, valid in every stage and in non-uniform control
/// flow.
fn glsl_call(op: FloatOp, args: &[String]) -> String {
    let joined = args.join(", ");
    match (op.channel(), op) {
        (Some(ch), _) => format!("textureLod(sal_tex, vec2({joined}), 0.0).{ch}"),
        (None, FloatOp::Atan2) => format!("atan({joined})"),
        (None, _) => format!("{}({joined})", plain_name(op)),
    }
}

/// `mir` calls a float intrinsic matching `pred` anywhere.
// @sace-calls walk_module
pub(crate) fn mir_uses_float_math(mir: &MirModule, pred: impl Fn(FloatOp) -> bool) -> bool {
    let mut found = false;
    walk_module(mir, &mut |node| {
        if let MirNode::Expr(e) = node
            && let MirExprKind::FloatMath { op, .. } = &e.kind
        {
            found |= pred(*op);
        }
    });
    found
}

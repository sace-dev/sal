//! Type-checks the pure float intrinsics of [`crate::builtins::float_math`]: `f32Sqrt(x)`,
//! `f64Pow(a, b)`, `gpuSampleR(u, v)`, ... take `read` operands of exactly their width's float
//! type (an untyped literal adopts it) and return that type.

use super::FnChecker;
use super::builtins::check_read_intrinsic_args;
use crate::ast::{CallArg, Span, TypeExpr};
use crate::builtins::float_math::float_math;

/// `None` when `callee` is not a float intrinsic; otherwise its checked result type.
pub(super) fn check_float_math_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
) -> Option<Option<TypeExpr>> {
    let spec = float_math(callee)?;
    // @sace-calls check_read_intrinsic_args
    if !check_read_intrinsic_args(checker, callee, args, spec.op.arity(), span) {
        return Some(None);
    }
    let want = TypeExpr::named(spec.ty());
    let mut ok = true;
    for arg in args {
        let Some(ty) = checker.check_expr_expected(&arg.expr, Some(&want)) else {
            ok = false;
            continue;
        };
        let same = checker.table.types_equal(checker.table.peel_type_aliases(&ty), &want);
        if !same {
            checker.push(arg.span, format!("`{callee}` expects `{want}` operands, got `{ty}`"), None);
            ok = false;
        }
    }
    Some(ok.then_some(want))
}

#[cfg(test)]
mod tests {
    use crate::checker::targets::{TargetId, analyze_module_targets};
    use crate::{check_module, parse_module};

    fn errors(src: &str) -> Result<Vec<String>, String> {
        let module = parse_module(src).map_err(|e| e.to_string())?;
        Ok(check_module(&module).err().map(|e| e.diagnostics.into_iter().map(|d| d.message).collect()).unwrap_or_default())
    }

    fn func(ty: &str, body: &str) -> String {
        format!("function f(x: {ty}, y: {ty}) returns {ty}\n  effects none\ndo\n  return {body}\nend\n")
    }

    #[test]
    fn float_math_operands_take_their_width_and_literals_adopt_it() -> Result<(), String> {
        assert!(errors(&func("Float32", "f32Pow(f32Max(x, 0.5), 2.0) + f32Sin(y) + f32Atan2(y, x)"))?.is_empty());
        assert!(errors(&func("Float64", "f64Sqrt(f64Abs(x)) + f64Floor(y) + f64Ln(2.0)"))?.is_empty());
        Ok(())
    }

    #[test]
    fn float_math_rejects_width_mismatch_and_wrong_arity() -> Result<(), String> {
        let mixed = errors(&func("Float64", "(f32Sqrt(x) as Float64) + y"))?;
        assert!(mixed.iter().any(|m| m.contains("f32Sqrt")), "{mixed:?}");
        let arity = errors(&func("Float32", "f32Min(x)"))?;
        assert!(!arity.is_empty(), "f32Min with one operand must fail");
        let ints = errors("function g(n: Int) returns Float64\n  effects none\ndo\n  return f64Exp(n)\nend\n")?;
        assert!(!ints.is_empty(), "Int operand must fail");
        Ok(())
    }

    #[test]
    fn texture_samples_are_wgsl_only() -> Result<(), String> {
        let module = parse_module(&func("Float32", "gpuSampleR(x, y) + f32Cos(x)")).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let report = analyze_module_targets(&module);
        let f = report.functions.get("f").ok_or("missing report for f")?;
        for gpu in [TargetId::Wgsl, TargetId::Spirv, TargetId::Msl, TargetId::Hlsl] {
            assert!(f.is_compatible(gpu), "{gpu:?} must accept gpuSampleR");
        }
        for target in TargetId::ALL.into_iter().filter(|t| !matches!(t, TargetId::Wgsl | TargetId::Spirv | TargetId::Msl | TargetId::Hlsl)) {
            assert!(!f.is_compatible(target), "{target:?} must reject gpuSampleR");
        }
        Ok(())
    }
}

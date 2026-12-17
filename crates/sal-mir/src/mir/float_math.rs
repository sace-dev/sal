//! Lowers the pure float intrinsics of `sal_core::builtins::float_math` (`f32Sqrt(x)`,
//! `f64Pow(a, b)`, `gpuSampleR(u, v)`, ...) to [`MirExprKind::FloatMath`]. Operands are
//! evaluated once, left to right; an earlier operand is spilled before a later one's preamble.

use super::lower::FnLower;
use super::{MirError, MirExpr, MirExprKind, MirType};
use sal_core::ast::CallArg;
use sal_core::builtins::float_math::float_math;

impl FnLower<'_, '_> {
    // @sace-calls spill_exprs
    // @sace-calls lower_expr
    // @sace-calls err
    /// `None` when `callee` is not a float intrinsic.
    pub(super) fn lower_float_math(&mut self, callee: &str, args: &[CallArg]) -> Result<Option<MirExpr>, MirError> {
        let Some(spec) = float_math(callee) else { return Ok(None) };
        let ty = if spec.wide { MirType::Float64 } else { MirType::Float32 };
        if args.len() != spec.op.arity() {
            return self.err(format!("`{callee}` expects {} argument(s), got {}", spec.op.arity(), args.len()));
        }
        let mut vals: Vec<MirExpr> = Vec::with_capacity(args.len());
        for arg in args {
            let mark = self.pre.len();
            let v = self.lower_expr(&arg.expr, Some(&ty))?;
            if v.ty != ty {
                return self.err(format!("`{callee}` expects {ty:?} operands, got {:?}", v.ty));
            }
            self.spill_exprs(mark, vals.iter_mut());
            vals.push(v);
        }
        Ok(Some(MirExpr::new(ty, MirExprKind::FloatMath { op: spec.op, args: vals })))
    }
}

/// Lowering and verification of `FloatMath` nodes.
#[cfg(test)]
mod tests {
    use crate::mir::{FloatOp, MirExprKind, MirStmt, MirType, lower_module_to_mir, verify_mir};
    use sal_core::{check_module, parse_module};

    #[test]
    fn float_math_lowers_to_a_typed_node_with_typed_literals() -> Result<(), String> {
        let src = "function f(x: Float64) returns Float64\n  effects none\ndo\n  return f64Pow(x, 2.0)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        verify_mir(&mir).map_err(|e| e.to_string())?;
        let f = mir.functions.iter().find(|f| f.name == "f").ok_or("missing f")?;
        let Some(MirStmt::Return(Some(ret))) = f.body.last() else { return Err(format!("{:?}", f.body)) };
        let MirExprKind::FloatMath { op, args } = &ret.kind else { return Err(format!("{ret:?}")) };
        assert_eq!((*op, &ret.ty), (FloatOp::Pow, &MirType::Float64));
        assert!(args.iter().all(|a| a.ty == MirType::Float64), "{args:?}");
        assert!(matches!(args[1].kind, MirExprKind::Float(v) if (v - 2.0).abs() < f64::EPSILON), "{args:?}");
        Ok(())
    }

    #[test]
    fn verify_rejects_malformed_float_math() -> Result<(), String> {
        let src = "function f(x: Float32) returns Float32\n  effects none\ndo\n  return f32Atan2(x, 1.0)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let mut mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let f = mir.functions.iter_mut().find(|f| f.name == "f").ok_or("missing f")?;
        let Some(MirStmt::Return(Some(ret))) = f.body.last_mut() else { return Err("expected a return".to_string()) };
        let MirExprKind::FloatMath { args, .. } = &mut ret.kind else { return Err(format!("{ret:?}")) };
        args.pop();
        let err = verify_mir(&mir).err().ok_or("one-operand atan2 must not verify")?;
        assert!(err.to_string().contains("Atan2"), "{err}");
        Ok(())
    }

    #[test]
    fn texture_samples_lower_to_float32_nodes() -> Result<(), String> {
        let src = "function s(u: Float32, v: Float32) returns Float32\n  effects none\ndo\n  return gpuSampleA(u, v)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        verify_mir(&mir).map_err(|e| e.to_string())?;
        let s = mir.functions.iter().find(|f| f.name == "s").ok_or("missing s")?;
        let Some(MirStmt::Return(Some(ret))) = s.body.last() else { return Err(format!("{:?}", s.body)) };
        assert!(matches!(&ret.kind, MirExprKind::FloatMath { op: FloatOp::SampleA, args } if args.len() == 2), "{ret:?}");
        assert_eq!(ret.ty, MirType::Float32);
        Ok(())
    }
}

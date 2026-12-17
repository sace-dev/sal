//! `SAL-MIR` float intrinsics in LLVM IR. Tier 1 maps to the `llvm.sqrt` / `llvm.fabs` /
//! `llvm.floor` / `llvm.ceil` / `llvm.trunc` intrinsics and the NaN-propagating
//! `llvm.minimum` / `llvm.maximum` (the semantics of Cranelift `fmin` / `fmax` and WebAssembly
//! `f32.min` / `f32.max`). Tier 2 transcendentals call the C `libm` functions
//! (`declare float @sinf(float)`, `declare double @atan2(double, double)`, ...), resolved by the
//! `-lm` link of the AOT driver.

use super::func::FnEmitter;
use super::{LlvmError, global, llvm_ty};
use sal_mir::mir::{FloatOp, MirExpr, MirType};

impl FnEmitter<'_> {
    // @sace-calls scalar
    // @sace-calls declare
    // @sace-calls assign
    // @sace-calls global
    /// `op(args)` over `float` / `double` operands, evaluated left to right.
    pub(super) fn ll_float_math(&mut self, op: FloatOp, args: &[MirExpr], ty: &MirType) -> Result<String, LlvmError> {
        let (suffix, ext) = match ty {
            MirType::Float32 => ("f32", "f"),
            MirType::Float64 => ("f64", ""),
            other => return self.err(format!("float intrinsic {op:?} on {other:?}")),
        };
        if op.is_gpu_sample() || args.len() != op.arity() {
            return self.err(format!("float intrinsic {op:?} does not lower on the native CPU target"));
        }
        let ft = llvm_ty(ty);
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            let v = self.scalar(a)?;
            vals.push(format!("{ft} {v}"));
        }
        let intrinsic = match op {
            FloatOp::Sqrt => Some("sqrt"),
            FloatOp::Abs => Some("fabs"),
            FloatOp::Floor => Some("floor"),
            FloatOp::Ceil => Some("ceil"),
            FloatOp::Trunc => Some("trunc"),
            FloatOp::Min => Some("minimum"),
            FloatOp::Max => Some("maximum"),
            _ => None,
        };
        let symbol = match intrinsic {
            Some(stem) => format!("llvm.{stem}.{suffix}"),
            None => format!("{}{ext}", op.libm()),
        };
        self.st.declare(&symbol, ft, &vec![ft; vals.len()].join(", "));
        Ok(self.assign(&format!("call {ft} {}({})", global(&symbol), vals.join(", "))))
    }
}

#[cfg(test)]
mod tests {
    use crate::llvm::emit_module_llvm_ir;
    use sal_core::{check_module, parse_module};

    #[test]
    fn exact_ops_use_intrinsics_and_transcendentals_call_libm() -> Result<(), String> {
        let src = "function f(x: Float32, y: Float64) returns Float64\n  effects none\ndo\n  \
                   return (f32Sin(f32Sqrt(x)) as Float64) + f64Min(y, 1.0) + f64Atan2(y, 2.0)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let ir = emit_module_llvm_ir(&module, Some(&["f"])).map_err(|e| e.to_string())?;
        for needle in ["@\"llvm.sqrt.f32\"(", "@\"llvm.minimum.f64\"(", "@\"sinf\"(float", "@\"atan2\"(double"] {
            assert!(ir.contains(needle), "missing `{needle}` in:\n{ir}");
        }
        Ok(())
    }

    #[test]
    fn rounding_ops_and_pow_on_float32() -> Result<(), String> {
        let src = "function g(x: Float32) returns Float32\n  effects none\ndo\n  \
                   return f32Floor(x) + f32Ceil(x) + f32Trunc(x) + f32Pow(x, 0.5)\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        check_module(&module).map_err(|e| e.to_string())?;
        let ir = emit_module_llvm_ir(&module, Some(&["g"])).map_err(|e| e.to_string())?;
        for needle in ["@\"llvm.floor.f32\"(", "@\"llvm.ceil.f32\"(", "@\"llvm.trunc.f32\"(", "@\"powf\"(float"] {
            assert!(ir.contains(needle), "missing `{needle}` in:\n{ir}");
        }
        Ok(())
    }
}

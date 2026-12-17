//! `SAL-MIR` float intrinsics in Cranelift IR. Tier 1 (`sqrt`, `abs`, `floor`, `ceil`, `trunc`,
//! `min`, `max`) are single exactly rounded Cranelift instructions (`fmin` / `fmax` propagate
//! NaN like WebAssembly). Tier 2 transcendentals call the C `libm` symbols (`sinf`, `atan2`,
//! `pow`, ...): an AOT object imports them from the platform `libm` (`-lm`), and the JIT
//! resolves them to the [`libm_jit_symbols`] shims, which call the same platform functions
//! through Rust's `f32` / `f64` methods.

use super::JitError;
use super::lower::FnLowerer;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module as ClifModule;
use sal_mir::mir::{FloatOp, MirExpr, MirType};

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls scalar
    // @sace-calls lower_err
    /// `op(args)` over `Float32` / `Float64` operands, evaluated left to right.
    pub fn jit_float_math(&mut self, op: FloatOp, args: &[MirExpr], ty: &MirType) -> Result<Value, JitError> {
        let (fty, suffix) = match ty {
            MirType::Float32 => (types::F32, "f"),
            MirType::Float64 => (types::F64, ""),
            other => return self.err(format!("float intrinsic {op:?} on {other:?}")),
        };
        if op.is_gpu_sample() || args.len() != op.arity() {
            return self.err(format!("float intrinsic {op:?} does not lower on the native CPU target"));
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.scalar(a)?);
        }
        let (x, y) = (vals[0], vals.get(1).copied());
        let ins = self.b.ins();
        Ok(match (op, y) {
            (FloatOp::Sqrt, _) => ins.sqrt(x),
            (FloatOp::Abs, _) => ins.fabs(x),
            (FloatOp::Floor, _) => ins.floor(x),
            (FloatOp::Ceil, _) => ins.ceil(x),
            (FloatOp::Trunc, _) => ins.trunc(x),
            (FloatOp::Min, Some(y)) => ins.fmin(x, y),
            (FloatOp::Max, Some(y)) => ins.fmax(x, y),
            _ => {
                let symbol = format!("{}{suffix}", op.libm());
                let params = vec![fty; vals.len()];
                let id = self.cache.import(self.module, &symbol, &params, fty).map_err(|m| self.lower_err(m))?;
                let fref = self.module.declare_func_in_func(id, self.b.func);
                let call = self.b.ins().call(fref, &vals);
                match self.b.inst_results(call).first() {
                    Some(v) => *v,
                    None => return self.err(format!("`{symbol}` returned no value")),
                }
            }
        })
    }
}

extern "C" fn sal_sinf(x: f32) -> f32 {
    x.sin()
}

extern "C" fn sal_cosf(x: f32) -> f32 {
    x.cos()
}

extern "C" fn sal_tanf(x: f32) -> f32 {
    x.tan()
}

extern "C" fn sal_expf(x: f32) -> f32 {
    x.exp()
}

extern "C" fn sal_logf(x: f32) -> f32 {
    x.ln()
}

extern "C" fn sal_atan2f(y: f32, x: f32) -> f32 {
    y.atan2(x)
}

extern "C" fn sal_powf(x: f32, y: f32) -> f32 {
    x.powf(y)
}

extern "C" fn sal_sin(x: f64) -> f64 {
    x.sin()
}

extern "C" fn sal_cos(x: f64) -> f64 {
    x.cos()
}

extern "C" fn sal_tan(x: f64) -> f64 {
    x.tan()
}

extern "C" fn sal_exp(x: f64) -> f64 {
    x.exp()
}

extern "C" fn sal_log(x: f64) -> f64 {
    x.ln()
}

extern "C" fn sal_atan2(y: f64, x: f64) -> f64 {
    y.atan2(x)
}

extern "C" fn sal_pow(x: f64, y: f64) -> f64 {
    x.powf(y)
}

/// `(libm symbol, shim)` for every Tier 2 transcendental, registered in the `JITBuilder` so JIT
/// code never depends on `dlsym` finding the platform `libm`.
#[must_use]
pub(crate) fn libm_jit_symbols() -> [(&'static str, *const u8); 14] {
    [
        ("sinf", sal_sinf as *const u8),
        ("cosf", sal_cosf as *const u8),
        ("tanf", sal_tanf as *const u8),
        ("expf", sal_expf as *const u8),
        ("logf", sal_logf as *const u8),
        ("atan2f", sal_atan2f as *const u8),
        ("powf", sal_powf as *const u8),
        ("sin", sal_sin as *const u8),
        ("cos", sal_cos as *const u8),
        ("tan", sal_tan as *const u8),
        ("exp", sal_exp as *const u8),
        ("log", sal_log as *const u8),
        ("atan2", sal_atan2 as *const u8),
        ("pow", sal_pow as *const u8),
    ]
}

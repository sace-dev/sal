//! `SAL-MIR` float intrinsics in WebAssembly 1.0 with zero imports. Tier 1 is one exactly
//! rounded instruction each (`f32.sqrt`, `f64.abs`, `f32.floor`, `f64.ceil`, `f32.trunc`,
//! `f64.min`, `f32.max`). Tier 2 transcendentals call lazily emitted internal `f64` helpers
//! (fdlibm-style range reduction plus minimax polynomials, see [`kernels`]); a `Float32`
//! operand is promoted to `f64` and the result demoted, so one kernel serves both widths.
//! Nothing is emitted unless a body calls a Tier 2 operation, so modules without them are
//! byte-identical to before.

mod kernels;

use super::WasmError;
use super::encode::{FuncType, RawFuncBody, ValType, intern_func_type};
use super::lower::WasmEmitter;
use super::numeric::WasmScalar;
use sal_mir::mir::{FloatOp, MirExpr};
use std::collections::BTreeSet;

/// `(x: f64, quadrant_offset: i32) -> f64`: `sin` at offset 0, `cos` at offset 1.
pub(super) const SINCOS: &str = "__sal_fm_sincos";

/// `(x: f64) -> f64`.
pub(super) const TAN: &str = "__sal_fm_tan";

/// `(x: f64) -> f64`.
pub(super) const EXP: &str = "__sal_fm_exp";

/// `(x: f64) -> f64` natural logarithm.
pub(super) const LN: &str = "__sal_fm_ln";

/// `(y: f64, x: f64) -> f64`.
pub(super) const ATAN2: &str = "__sal_fm_atan2";

/// `(x: f64, y: f64) -> f64`.
pub(super) const POW: &str = "__sal_fm_pow";

const F32_PROMOTE: u8 = 0xBB;
const F32_DEMOTE: u8 = 0xB6;

/// The single Tier 1 instruction of `op` at the given width.
const fn exact_opcode(op: FloatOp, narrow: bool) -> Option<u8> {
    let (f32_op, f64_op) = match op {
        FloatOp::Abs => (0x8B, 0x99),
        FloatOp::Ceil => (0x8D, 0x9B),
        FloatOp::Floor => (0x8E, 0x9C),
        FloatOp::Trunc => (0x8F, 0x9D),
        FloatOp::Sqrt => (0x91, 0x9F),
        FloatOp::Min => (0x96, 0xA4),
        FloatOp::Max => (0x97, 0xA5),
        _ => return None,
    };
    Some(if narrow { f32_op } else { f64_op })
}

impl WasmEmitter<'_> {
    // @sace-calls emit_scalar
    // @sace-calls exact_opcode
    // @sace-calls fail
    /// Pushes `op(args)` (operands left to right) and returns its scalar class.
    pub fn emit_float_math(&mut self, op: FloatOp, args: &[MirExpr], scalar: WasmScalar) -> Result<WasmScalar, WasmError> {
        let narrow = match scalar {
            WasmScalar::F32 => true,
            WasmScalar::F64 => false,
            _ => return self.fail(format!("float intrinsic {op:?} on a non-float value")),
        };
        if op.is_gpu_sample() || args.len() != op.arity() {
            return self.fail(format!("float intrinsic {op:?} does not lower on WebAssembly (GPU texture reads are WGSL-only)"));
        }
        let exact = exact_opcode(op, narrow);
        for a in args {
            self.emit_scalar(a)?;
            if exact.is_none() && narrow {
                self.code.op(F32_PROMOTE);
            }
        }
        if let Some(opcode) = exact {
            self.code.op(opcode);
            return Ok(scalar);
        }
        match op {
            FloatOp::Sin | FloatOp::Cos => {
                self.code.i32_const(i32::from(op == FloatOp::Cos));
                self.code.call_internal(SINCOS);
            }
            FloatOp::Tan => self.code.call_internal(TAN),
            FloatOp::Exp => self.code.call_internal(EXP),
            FloatOp::Ln => self.code.call_internal(LN),
            FloatOp::Atan2 => self.code.call_internal(ATAN2),
            _ => self.code.call_internal(POW),
        }
        if narrow {
            self.code.op(F32_DEMOTE);
        }
        Ok(scalar)
    }
}

// @sace-calls sincos
// @sace-calls tan
// @sace-calls exp
// @sace-calls ln
// @sace-calls atan2
// @sace-calls pow
/// The Tier 2 helpers `used` calls (plus the kernels they call themselves), as
/// `(name, type_idx, body)` in a fixed order; empty when no body calls one.
/// A lazily linked helper: name, parameter types, body builder.
type HelperRow = (&'static str, &'static [ValType], fn() -> RawFuncBody);

pub(super) fn float_math_helpers(used: &BTreeSet<&'static str>, types: &mut Vec<FuncType>) -> Vec<(&'static str, u32, RawFuncBody)> {
    use ValType::{F64, I32};
    let mut need: BTreeSet<&str> = used.iter().copied().filter(|n| [SINCOS, TAN, EXP, LN, ATAN2, POW].contains(n)).collect();
    if need.contains(TAN) {
        need.insert(SINCOS);
    }
    if need.contains(POW) {
        need.extend([EXP, LN]);
    }
    let table: [HelperRow; 6] = [
        (SINCOS, &[F64, I32], kernels::sincos),
        (TAN, &[F64], kernels::tan),
        (EXP, &[F64], kernels::exp),
        (LN, &[F64], kernels::ln),
        (ATAN2, &[F64, F64], kernels::atan2),
        (POW, &[F64, F64], kernels::pow),
    ];
    let mut out = Vec::new();
    for (name, params, build) in table {
        if need.contains(name) {
            let ty = intern_func_type(types, FuncType { params: params.to_vec(), results: vec![F64] });
            out.push((name, ty, build()));
        }
    }
    out
}

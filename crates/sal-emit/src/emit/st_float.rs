//! IEC 61131-3 Structured Text lowering of `SAL-MIR` float intrinsics: the standard `SQRT`,
//! `ABS`, `MIN`, `MAX`, `SIN`, `COS`, `TAN`, `EXP`, `LN` and `EXPT` functions, plus
//! `SAL_FLOOR_<T>` / `SAL_CEIL_<T>` / `SAL_TRUNC_<T>` / `SAL_ATAN2_<T>` helpers (the standard has
//! no floor, ceil, real-valued trunc or two-argument arctangent). The rounding helpers return
//! `a` itself once `|a|` reaches 2^23 (`REAL`) / 2^52 (`LREAL`), where every value is integral,
//! so the `LINT` round trip in between never overflows; NaN and infinities pass through.

use super::st_checked::TARGET;
use super::st_expr::StFn;
use super::st_p111::st_p111_function;
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{FloatOp, MirExpr, MirType};

/// Name and source of the helper `FUNCTION` for `op` over `real` (`REAL` / `LREAL`).
// @sace-calls st_p111_function
fn st_float_helper(op: FloatOp, real: &str) -> (String, String) {
    let (big, pi) = if real == "REAL" { ("8388608.0", "3.14159265") } else { ("4503599627370496.0", "3.141592653589793") };
    let stem = match op {
        FloatOp::Floor => "FLOOR",
        FloatOp::Ceil => "CEIL",
        FloatOp::Atan2 => "ATAN2",
        _ => "TRUNC",
    };
    let name = format!("SAL_{stem}_{real}");
    if op == FloatOp::Atan2 {
        let body = format!(
            "    IF x > 0.0 THEN\n        {name} := ATAN(y / x);\n    ELSIF x < 0.0 AND y >= 0.0 THEN\n        {name} := ATAN(y / x) + {pi};\n\
             \x20   ELSIF x < 0.0 THEN\n        {name} := ATAN(y / x) - {pi};\n    ELSIF y > 0.0 THEN\n        {name} := {pi} / 2.0;\n\
             \x20   ELSIF y < 0.0 THEN\n        {name} := -{pi} / 2.0;\n    ELSE\n        {name} := y;\n    END_IF;\n"
        );
        let text = st_p111_function(&name, real, &[("y", real), ("x", real)], &body);
        return (name, text);
    }
    let adjust = match op {
        FloatOp::Floor => format!("    IF {name} > a THEN {name} := {name} - 1.0; END_IF;\n"),
        FloatOp::Ceil => format!("    IF {name} < a THEN {name} := {name} + 1.0; END_IF;\n"),
        _ => format!("    IF a > 0.0 AND {name} > a THEN {name} := {name} - 1.0; END_IF;\n    IF a < 0.0 AND {name} < a THEN {name} := {name} + 1.0; END_IF;\n"),
    };
    let body = format!(
        "    IF NOT (ABS(a) < {big}) OR a = 0.0 THEN\n        {name} := a;\n        RETURN;\n    END_IF;\n    {name} := LINT_TO_{real}({real}_TO_LINT(a));\n{adjust}"
    );
    let text = st_p111_function(&name, real, &[("a", real)], &body);
    (name, text)
}

impl StFn<'_> {
    /// `op(args)` over `REAL` / `LREAL` operands, captured left to right.
    // @sace-calls operands
    // @sace-calls st_float_helper
    // @sace-calls st_p111_call
    pub fn st_float_math(&mut self, out: &mut String, ind: usize, op: FloatOp, args: &[MirExpr], ty: &MirType) -> Result<String, EmitError> {
        let real = match ty {
            MirType::Float32 => "REAL",
            MirType::Float64 => "LREAL",
            other => return Err(unsupported(TARGET, format!("float intrinsic on `{other:?}`"))),
        };
        if op.is_gpu_sample() {
            return Err(unsupported(TARGET, "`gpuSample*` texture reads (GPU targets only)"));
        }
        let values = self.operands(out, ind, &args.iter().collect::<Vec<_>>())?;
        let joined = values.join(", ");
        let standard = match op {
            FloatOp::Sqrt => "SQRT",
            FloatOp::Abs => "ABS",
            FloatOp::Min => "MIN",
            FloatOp::Max => "MAX",
            FloatOp::Sin => "SIN",
            FloatOp::Cos => "COS",
            FloatOp::Tan => "TAN",
            FloatOp::Exp => "EXP",
            FloatOp::Ln => "LN",
            FloatOp::Pow => "EXPT",
            _ => return Ok(self.st_p111_call(out, ind, st_float_helper(op, real), &joined, real)),
        };
        Ok(format!("{standard}({joined})"))
    }
}

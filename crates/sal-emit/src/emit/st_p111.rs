//! Phase 1.1.1 Structured Text lowering over `SAL-MIR`: `AND` / `OR` / `XOR` / `NOT` and checked
//! `SHL` / `SHR` / `ROL` / `ROR` (on the same-width ANY_BIT type, so results are exact two's
//! complement), and bounds-checked array reads / writes. Checks are `FUNCTION`s that raise
//! `SAL_FAULT` (shift / rotate count 1, bounds 5).

#![forbid(unsafe_code)]

use super::st_checked::{ST_FAULT_ARGS, ST_FAULT_GUARD, TARGET, st_int_width};
use super::st_expr::StFn;
use super::st_proofs::st_pure_function;
use sal_mir::fir::SiteKind;
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirType, WrapOp};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// The ANY_BIT type with the same width as `w`.
const fn st_bits_of(w: IntWidth) -> &'static str {
    match w.bit_width() {
        8 => "BYTE",
        16 => "WORD",
        32 => "DWORD",
        _ => "LWORD",
    }
}

/// `FUNCTION name : ret` with `inputs`, the shared fault `VAR_IN_OUT`s and `body` lines.
pub(super) fn st_p111_function(name: &str, ret: &str, inputs: &[(&str, &str)], body: &str) -> String {
    let mut text = format!("FUNCTION {name} : {ret}\nVAR_INPUT\n");
    for (input, ty) in inputs {
        let _ = writeln!(text, "    {input} : {ty};");
    }
    let _ = write!(
        text,
        "END_VAR\nVAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR\n    {ST_FAULT_GUARD}\n{body}END_FUNCTION\n\n"
    );
    text
}

/// Fault-raising `IF` that returns `zero` from `name` when `cond` holds.
fn st_p111_fail(name: &str, cond: &str, code: u8, zero: &str) -> String {
    format!(
        "    IF {cond} THEN\n        SAL_FAULT := TRUE;\n        SAL_FAULT_CODE := {code};\n        {name} := {zero};\n        RETURN;\n    END_IF;\n"
    )
}

/// `T_TO_B(x)` / `B_TO_T(x)` between an integer type and its ANY_BIT twin.
// @sace-calls st_bits_of
// @sace-calls st_int_width
fn st_to_bits(w: IntWidth, value: &str) -> String {
    format!("{}_TO_{}({value})", st_int_width(w), st_bits_of(w))
}

// @sace-calls st_bits_of
// @sace-calls st_int_width
fn st_from_bits(w: IntWidth, value: &str) -> String {
    format!("{}_TO_{}({value})", st_bits_of(w), st_int_width(w))
}

/// `wrappingAdd` / `wrappingSub` / `wrappingMul` (two's complement, modulo `2^bits`). Up to 32
/// bits the unsigned residue is computed in `ULINT` and reduced with `MOD 2^bits` (operands are
/// below `2^32`, and `-` adds `2^bits` first, so nothing overflows): a PLC that evaluates narrow
/// arithmetic at register width (MatIEC's C promotes `USINT + USINT` to `int`) still sees the
/// wrapped value. Signed operands go through their ANY_BIT / unsigned twins; 64-bit wraps in `ULINT`.
// @sace-calls st_bits_of
// @sace-calls st_to_bits
// @sace-calls st_from_bits
// @sace-calls st_int_width
pub fn st_wrapping(op: WrapOp, w: IntWidth, l: &str, r: &str) -> Result<String, EmitError> {
    let u = match w.bit_width() {
        8 => IntWidth::UInt8,
        16 => IntWidth::UInt16,
        32 => IntWidth::UInt32,
        64 => IntWidth::UInt64,
        _ => return Err(unsupported(TARGET, "128-bit wrapping arithmetic")),
    };
    let ut = st_int_width(u);
    let unsigned = |v: &str| if w.is_signed() { format!("{}_TO_{ut}({})", st_bits_of(w), st_to_bits(w, v)) } else { v.to_string() };
    let (a, b) = (unsigned(l), unsigned(r));
    let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
    let wrapped = if u == IntWidth::UInt64 {
        format!("({a} {sym} {b})")
    } else {
        let modulus = 1u64 << u.bit_width();
        let (a, b) = (format!("{ut}_TO_ULINT({a})"), format!("{ut}_TO_ULINT({b})"));
        let sum = if op == WrapOp::Sub { format!("{a} + {modulus} - {b}") } else { format!("{a} {sym} {b}") };
        format!("ULINT_TO_{ut}(({sum}) MOD {modulus})")
    };
    Ok(if w.is_signed() { st_from_bits(w, &format!("{ut}_TO_{}({wrapped})", st_bits_of(w))) } else { wrapped })
}

/// Source of the checked `op` (`SHL` / `SHR` / `ROL` / `ROR`) helper for a `w` value shifted
/// by a `cw` count: the count must satisfy `0 <= n < bits`; signed `SHR` is arithmetic. With
/// `checked` unset (a certified count), the fault-free `_NC` twin without the range test.
// @sace-calls st_p111_function
// @sace-calls st_p111_fail
// @sace-calls st_to_bits
// @sace-calls st_from_bits
// @sace-calls st_pure_function
fn st_shift_helper(op: &str, w: IntWidth, cw: IntWidth, checked: bool) -> (String, String) {
    let (ty, cty, bits) = (st_int_width(w), st_int_width(cw), w.bit_width());
    let name = format!("SAL_{op}_{ty}_{cty}{}", if checked { "" } else { "_NC" });
    let range = if cw.is_signed() { format!("n < 0 OR n >= {bits}") } else { format!("n >= {bits}") };
    let mut body = if checked { st_p111_fail(&name, &range, 1, "0") } else { String::new() };
    let shifted = |v: &str| st_from_bits(w, &format!("{op}({}, n)", st_to_bits(w, v)));
    match op {
        "SHR" if w.is_signed() => {
            let neg = st_from_bits(w, &format!("NOT SHR(NOT {}, n)", st_to_bits(w, "a")));
            let _ = writeln!(body, "    IF a < 0 THEN\n        {name} := {neg};\n    ELSE\n        {name} := {};\n    END_IF;", shifted("a"));
        }
        "ROL" | "ROR" => {
            let _ = writeln!(body, "    IF n = 0 THEN\n        {name} := a;\n    ELSE\n        {name} := {};\n    END_IF;", shifted("a"));
        }
        _ => {
            let _ = writeln!(body, "    {name} := {};", shifted("a"));
        }
    }
    let inputs = [("a", ty), ("n", cty)];
    let text = if checked { st_p111_function(&name, ty, &inputs, &body) } else { st_pure_function(&name, ty, &inputs, &body) };
    (name, text)
}

/// Scan from the far end so the last set bit visited determines the zero count.
// @sace-calls st_p111_function
// @sace-calls st_to_bits
// @sace-calls st_bits_of
// @sace-calls st_int_width
fn st_popcount_helper(op: sal_mir::mir::BitCount, w: IntWidth) -> (String, String) {
    use sal_mir::mir::BitCount;
    let (ty, bits) = (st_int_width(w), st_bits_of(w));
    let width = w.bit_width();
    let (stem, init) = match op {
        BitCount::Ones => ("POPCNT", 0),
        BitCount::Leading => ("CLZ", width),
        BitCount::Trailing => ("CTZ", width),
    };
    let name = format!("SAL_{stem}_{ty}");
    let mut body = format!("    {name} := {init};\n");
    for n in (0..width).rev() {
        let k = if op == BitCount::Leading { width - 1 - n } else { n };
        let next = if op == BitCount::Ones { format!("{name} + 1") } else { n.to_string() };
        let _ = writeln!(body, "    IF (SHR({}, {k}) AND {bits}#1) <> {bits}#0 THEN {name} := {next}; END_IF;", st_to_bits(w, "a"));
    }
    let text = st_p111_function(&name, "LINT", &[("a", ty)], &body);
    (name, text)
}

/// Source of `SAL_IDX_<T>(i, n)`: `i` as a `DINT` slot, faulting (code 5) outside `0..n`.
// @sace-calls st_p111_function
// @sace-calls st_p111_fail
fn st_index_helper(w: IntWidth) -> (String, String) {
    // `n` is a LINT so any array length fits, whatever the index width.
    let ty = st_int_width(w);
    let name = format!("SAL_IDX_{ty}");
    let wide = if ty == "LINT" { "i".to_string() } else { format!("{ty}_TO_LINT(i)") };
    let range = match ty {
        "ULINT" => "i >= LINT_TO_ULINT(n)".to_string(),
        _ if w.is_signed() => format!("i < 0 OR {wide} >= n"),
        _ => format!("{wide} >= n"),
    };
    let convert = if ty == "DINT" { "i".to_string() } else { format!("{ty}_TO_DINT(i)") };
    let body = format!("{}    {name} := {convert};\n", st_p111_fail(&name, &range, 5, "0"));
    let text = st_p111_function(&name, "DINT", &[("i", ty), ("n", "LINT")], &body);
    (name, text)
}

/// Integer width of `ty`, or an unsupported error naming `what`.
fn st_require_int(ty: &MirType, what: &str) -> Result<IntWidth, EmitError> {
    match ty {
        MirType::Int(w) => Ok(*w),
        other => Err(unsupported(TARGET, format!("{what} on `{other:?}`"))),
    }
}

impl StFn<'_> {
    /// Calls helper `name` (registering its `text`) with `args`, guarding on `SAL_FAULT`.
    // @sace-calls call
    pub(super) fn st_p111_call(&mut self, out: &mut String, ind: usize, (name, text): (String, String), args: &str, ret: &str) -> String {
        self.trk.p111.insert(text);
        self.call(out, ind, &name, &format!("{args}, {ST_FAULT_ARGS}"), ret)
    }

    /// `& | ^` through the ANY_BIT twin; `<< >>` (node `e`) through the checked shift helpers,
    /// or, with a certified count, a plain `SHL` / unsigned `SHR` (signed `SHR`: the `_NC` twin).
    // @sace-calls st_require_int
    // @sace-calls st_shift_helper
    // @sace-calls st_p111_call
    // @sace-calls st_to_bits
    // @sace-calls st_from_bits
    // @sace-calls operands
    // @sace-calls elide
    // @sace-calls st_pure_call
    pub fn bitwise(&mut self, out: &mut String, ind: usize, e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
        let w = st_require_int(&lhs.ty, "bitwise operator")?;
        let cw = st_require_int(&rhs.ty, "shift count")?;
        let values = self.operands(out, ind, &[lhs, rhs])?;
        let [l, r] = <[String; 2]>::try_from(values).map_err(|_| unsupported(TARGET, "bitwise operands"))?;
        let word = match op {
            BinOp::BitAnd => "AND",
            BinOp::BitOr => "OR",
            BinOp::BitXor => "XOR",
            BinOp::Shl | BinOp::Shr => {
                let stem = if op == BinOp::Shl { "SHL" } else { "SHR" };
                let args = format!("{l}, {r}");
                if !self.elide(e, &[SiteKind::ShiftCount]) {
                    return Ok(self.st_p111_call(out, ind, st_shift_helper(stem, w, cw, true), &args, st_int_width(w)));
                }
                if op == BinOp::Shr && w.is_signed() {
                    return Ok(self.st_pure_call(st_shift_helper(stem, w, cw, false), &args));
                }
                return Ok(st_from_bits(w, &format!("{stem}({}, {r})", st_to_bits(w, &l))));
            }
            _ => return Err(unsupported(TARGET, format!("operator `{op}`"))),
        };
        Ok(st_from_bits(w, &format!("{} {word} {}", st_to_bits(w, &l), st_to_bits(w, &r))))
    }

    /// `~x` as `NOT` on the ANY_BIT twin.
    // @sace-calls st_require_int
    // @sace-calls st_to_bits
    // @sace-calls st_from_bits
    // @sace-calls expr
    pub fn bit_not(&mut self, out: &mut String, ind: usize, inner: &MirExpr) -> Result<String, EmitError> {
        let w = st_require_int(&inner.ty, "bitwise `~`")?;
        let value = self.expr(out, ind, inner)?;
        Ok(st_from_bits(w, &format!("NOT {}", st_to_bits(w, &value))))
    }

    /// `rotateLeft` / `rotateRight` (node `e`) through the checked `ROL` / `ROR` helpers, or
    /// their fault-free `_NC` twins for a certified count.
    // @sace-calls st_require_int
    // @sace-calls st_shift_helper
    // @sace-calls st_p111_call
    // @sace-calls operands
    // @sace-calls elide
    // @sace-calls st_pure_call
    pub fn rotate(&mut self, out: &mut String, ind: usize, e: &MirExpr, left: bool, value: &MirExpr, count: &MirExpr) -> Result<String, EmitError> {
        let w = st_require_int(&value.ty, if left { "rotateLeft" } else { "rotateRight" })?;
        let cw = st_require_int(&count.ty, "rotate count")?;
        let values = self.operands(out, ind, &[value, count])?;
        let stem = if left { "ROL" } else { "ROR" };
        if self.elide(e, &[SiteKind::RotateCount]) {
            return Ok(self.st_pure_call(st_shift_helper(stem, w, cw, false), &values.join(", ")));
        }
        Ok(self.st_p111_call(out, ind, st_shift_helper(stem, w, cw, true), &values.join(", "), st_int_width(w)))
    }

    /// Use a width-specific bit-count helper.
    // @sace-calls st_require_int
    // @sace-calls st_popcount_helper
    // @sace-calls st_p111_call
    // @sace-calls operands
    pub fn st_pop_count(&mut self, out: &mut String, ind: usize, op: sal_mir::mir::BitCount, value: &MirExpr) -> Result<String, EmitError> {
        let w = st_require_int(&value.ty, "bit count")?;
        let values = self.operands(out, ind, &[value])?;
        Ok(self.st_p111_call(out, ind, st_popcount_helper(op, w), &values.join(", "), "LINT"))
    }

    /// The `DINT` slot for `index` into an array of `size`: a constant in-range literal stays
    /// as is, a certified (`proved`) index converts directly, anything else goes through
    /// `SAL_IDX_<T>` (fault code 5).
    // @sace-calls st_require_int
    // @sace-calls st_index_helper
    // @sace-calls st_p111_call
    fn slot(&mut self, out: &mut String, ind: usize, raw: String, index: &MirExpr, size: usize, proved: bool) -> Result<String, EmitError> {
        let w = st_require_int(&index.ty, "array index")?;
        match index.kind {
            MirExprKind::Int(i) if usize::try_from(i).is_ok_and(|i| i < size) => Ok(raw),
            _ if proved && w == IntWidth::Int32 => Ok(raw),
            _ if proved => Ok(format!("{}_TO_DINT({raw})", st_int_width(w))),
            _ => Ok(self.st_p111_call(out, ind, st_index_helper(w), &format!("{raw}, {size}"), "DINT")),
        }
    }

    /// `array[index]` (node `e`; an array the index's setup could change is captured first).
    // @sace-calls slot
    // @sace-calls operands
    // @sace-calls elide
    pub fn array_get(&mut self, out: &mut String, ind: usize, e: &MirExpr, array: &MirExpr, index: &MirExpr) -> Result<String, EmitError> {
        let MirType::Array(_, size) = array.ty else { return Err(unsupported(TARGET, "array access on non-Array")) };
        let values = self.operands(out, ind, &[array, index])?;
        let [base, raw] = <[String; 2]>::try_from(values).map_err(|_| unsupported(TARGET, "array operands"))?;
        let proved = self.elide(e, &[SiteKind::ArrayBounds]);
        let slot = self.slot(out, ind, raw, index, size, proved)?;
        Ok(format!("{base}[{slot}]"))
    }

        // @sace-calls slot
    // @sace-calls place
    // @sace-calls expr
    // @sace-calls temp
    // @sace-calls init_into
    pub fn array_set(&mut self, out: &mut String, ind: usize, proved: bool, place: &MirPlace, index: &MirExpr, value: &MirExpr) -> Result<(), EmitError> {
        let MirType::Array(_, size) = place.ty else { return Err(unsupported(TARGET, "arraySet on non-Array")) };
        let base = self.place(place)?;
        let raw = self.expr(out, ind, index)?;
        let mut slot = self.slot(out, ind, raw, index, size, proved)?;
        if proved && !matches!(index.kind, MirExprKind::Int(_)) {
            let temp = self.temp("DINT");
            let _ = writeln!(out, "{}{temp} := {slot};", " ".repeat(ind));
            slot = temp;
        }
        let dst = format!("{base}[{slot}]");
        self.init_into(out, ind, &dst, value)
    }
}

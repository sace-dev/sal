//! Structured Text identifiers, `SAL-MIR` type mapping, and the checked-arithmetic helper
//! `FUNCTION`s (overflow 1, division by zero 2, cast 3) raising `SAL_FAULT` / `SAL_FAULT_CODE`.

#![forbid(unsafe_code)]

use super::super::{EmitError, unsupported};
use sal_mir::mir::MirType;
use sal_core::numeric::IntWidth;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub const TARGET: &str = "st";
pub(super) const ST_FAULT_ARGS: &str = "SAL_FAULT, SAL_FAULT_CODE";
pub(super) const ST_FAULT_GUARD: &str = "IF SAL_FAULT THEN RETURN; END_IF;";

const ST_FAULT_PARAMS: &str =
    "VAR_IN_OUT\n    SAL_FAULT : BOOL;\n    SAL_FAULT_CODE : DINT;\nEND_VAR";

pub fn st_ident(name: &str) -> String {
    const ST_RESERVED: &[&str] = &[
        "ABS", "ABSTRACT", "ACOS", "ACTION", "ADD", "AND", "ANY", "ANY_BIT", "ANY_DATE",
        "ANY_DERIVED", "ANY_ELEMENTARY", "ANY_INT", "ANY_MAGNITUDE", "ANY_NUM", "ANY_REAL",
        "ANY_STRING", "ARRAY", "ASIN", "AT", "ATAN", "AUTO", "BOOL", "BY", "BYTE", "CASE", "CHAR",
        "CLASS", "CONCAT", "CONFIGURATION", "CONSTANT", "CONTINUE", "COS", "CTD", "CTU", "CTUD",
        "DATE", "DATE_AND_TIME", "DELETE", "DINT", "DIV", "DO", "DT", "DWORD", "ELSE", "ELSIF",
        "EN", "END_ACTION", "END_CASE", "END_CLASS", "END_CONFIGURATION", "END_FOR",
        "END_FUNCTION", "END_FUNCTION_BLOCK", "END_IF", "END_INTERFACE", "END_METHOD",
        "END_NAMESPACE", "END_PROGRAM", "END_REPEAT", "END_RESOURCE", "END_STEP", "END_STRUCT",
        "END_TRANSITION", "END_TYPE", "END_VAR", "END_WHILE", "ENO", "EQ", "EXIT", "EXP", "EXPT",
        "EXTENDS", "FALSE", "FINAL", "FIND", "FOR", "FROM", "FUNCTION", "FUNCTION_BLOCK",
        "F_EDGE", "F_TRIG", "GE", "GT", "IF", "IMPLEMENTS", "INITIAL_STEP", "INSERT", "INT",
        "INTERFACE", "INTERNAL", "INTERVAL", "LDATE", "LDATE_AND_TIME", "LDT", "LE", "LEFT",
        "LEN", "LIMIT", "LINT", "LN", "LOG", "LREAL", "LT", "LTIME", "LTIME_OF_DAY", "LTOD",
        "LWORD", "MAX", "METHOD", "MID", "MIN", "MOD", "MOVE", "MUL", "MUX", "NAMESPACE", "NE",
        "NON_RETAIN", "NOT", "NULL", "OF", "ON", "OR", "OVERRIDE", "PRIORITY", "PRIVATE",
        "PROGRAM", "PROTECTED", "PUBLIC", "READ_ONLY", "READ_WRITE", "REAL", "REF", "REF_TO",
        "REPEAT", "REPLACE", "RESOURCE", "RETAIN", "RETURN", "RIGHT", "ROL", "ROR", "RS",
        "R_EDGE", "R_TRIG", "SEL", "SHL", "SHR", "SIN", "SINGLE", "SINT", "SQRT", "SR", "STEP",
        "STRING", "STRUCT", "SUB", "SUPER", "TAN", "TASK", "THEN", "THIS", "TIME", "TIME_OF_DAY",
        "TO", "TOD", "TOF", "TON", "TP", "TRANSITION", "TRUE", "TRUNC", "TYPE", "UDINT", "UINT",
        "ULINT", "UNTIL", "USING", "USINT", "VAR", "VAR_ACCESS", "VAR_CONFIG", "VAR_EXTERNAL",
        "VAR_GLOBAL", "VAR_INPUT", "VAR_IN_OUT", "VAR_OUTPUT", "VAR_TEMP", "WCHAR", "WHILE",
        "WITH", "WORD", "WSTRING", "XOR",
    ];
    let upper = name.to_ascii_uppercase();
    if ST_RESERVED.contains(&upper.as_str()) {
        format!("sal_{name}")
    } else {
        name.to_string()
    }
}

// @sace-calls st_ident
pub fn st_register_unique(
    seen: &mut BTreeSet<String>,
    raw: &str,
    kind: &str,
) -> Result<String, EmitError> {
    let escaped = st_ident(raw);
    if !seen.insert(escaped.to_ascii_uppercase()) {
        return Err(unsupported(
            TARGET,
            format!("case-insensitive ST identifier collision on {kind} `{raw}`"),
        ));
    }
    Ok(escaped)
}

/// `true` for the emitter's own names (`SAL_FAULT*`, `SAL_RES`, `SAL_TEMP_*`, `SAL_OLD_*`, and
/// the named array types `SAL_ARR_*`).
pub fn st_reserved(name: &str) -> bool {
    let upper = name.to_ascii_uppercase();
    matches!(upper.as_str(), "SAL_FAULT" | "SAL_FAULT_CODE" | "SAL_RES")
        || ["SAL_TEMP_", "SAL_OLD_", "SAL_ARR_"].iter().any(|p| upper.starts_with(p))
}

/// A valid ST identifier for a mangled / synthetic `SAL-MIR` name: every run of characters
/// outside `[A-Za-z0-9]` becomes one `_` (IEC forbids `__`), with no leading / trailing `_`.
pub fn st_sanitize(raw: &str) -> String {
    let mut text = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            text.push(ch);
        } else if !text.is_empty() && !text.ends_with('_') {
            text.push('_');
        }
    }
    let text = text.trim_end_matches('_');
    if text.is_empty() || text.starts_with(|c: char| c.is_ascii_digit()) {
        format!("sal_{text}")
    } else {
        text.to_string()
    }
}

/// Module-wide ST names: `SAL-MIR` record / choice name -> `TYPE`, function name -> `FUNCTION`.
pub struct StGlobals {
    pub types: BTreeMap<String, String>,
    pub fns: BTreeMap<String, String>,
    /// Choice name -> variant tag -> enumerator.
    pub variants: BTreeMap<String, BTreeMap<i64, String>>,
    /// Upper-cased module-scope names (`TYPE`s, enumerators, `FUNCTION`s) no variable may take.
    pub taken: BTreeSet<String>,
    /// Named `ARRAY` types: every name declared so far, and the declarations not yet written.
    pub arrays: Cell<(BTreeSet<String>, String)>,
}

impl StGlobals {
    pub fn type_name(&self, name: &str) -> Result<&str, EmitError> {
        self.types.get(name).map(String::as_str).ok_or_else(|| unsupported(TARGET, format!("type `{name}`")))
    }

    pub fn fn_name(&self, name: &str) -> Result<&str, EmitError> {
        self.fns.get(name).map(String::as_str).ok_or_else(|| unsupported(TARGET, format!("call to `{name}`")))
    }
}

/// The ST type of a `SAL-MIR` value type (`Unit` is not a value type; see [`st_return_type`]).
// @sace-calls type_name
// @sace-calls array_type
// @sace-calls st_int_width
pub fn st_type(ty: &MirType, g: &StGlobals) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) => st_int_width(*w).to_string(),
        MirType::Float32 => "REAL".to_string(),
        MirType::Float64 => "LREAL".to_string(),
        MirType::Bool => "BOOL".to_string(),
        MirType::Record(n) | MirType::Choice(n) => g.type_name(n)?.to_string(),
        MirType::Array(_, 0) => return Err(unsupported(TARGET, "zero-length Array")),
        MirType::Array(elem, size) => g.array_type(&st_type(elem, g)?, *size),
        MirType::Unit => return Err(unsupported(TARGET, "Unit value type")),
        other => return Err(unsupported(TARGET, format!("type `{other:?}`"))),
    })
}

/// `Unit` functions return a dummy `BOOL` (every ST `FUNCTION` has a result).
// @sace-calls st_type
pub fn st_return_type(ty: &MirType, g: &StGlobals) -> Result<String, EmitError> {
    if *ty == MirType::Unit { Ok("BOOL".to_string()) } else { st_type(ty, g) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum StHelper {
    Add(IntWidth),
    Sub(IntWidth),
    Mul(IntWidth),
    Div(IntWidth),
    Mod(IntWidth),
    Neg(IntWidth),
    IntCast(IntWidth, IntWidth),
    FloatToInt { is_f32: bool, dst: IntWidth },
}

pub struct StModuleTracker {
    pub helpers: BTreeSet<StHelper>,
    /// Phase 1.1.1 helper `FUNCTION` sources (shift / rotate / index).
    pub p111: BTreeSet<String>,
}

pub fn st_int_width(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "SINT",
        IntWidth::Int16 => "INT",
        IntWidth::Int32 => "DINT",
        IntWidth::Int64 => "LINT",
        IntWidth::UInt8 => "USINT",
        IntWidth::UInt16 => "UINT",
        IntWidth::UInt32 => "UDINT",
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => "ULINT",
    }
}

pub fn st_min_lit(w: IntWidth) -> String {
    if w == IntWidth::Int64 {
        "(-9223372036854775807 - 1)".to_string()
    } else {
        w.min_val().to_string()
    }
}

pub fn st_helper_name(h: StHelper) -> String {
    match h {
        StHelper::Add(w) => format!("SAL_ADD_{}", st_int_width(w)),
        StHelper::Sub(w) => format!("SAL_SUB_{}", st_int_width(w)),
        StHelper::Mul(w) => format!("SAL_MUL_{}", st_int_width(w)),
        StHelper::Div(w) => format!("SAL_DIV_{}", st_int_width(w)),
        StHelper::Mod(w) => format!("SAL_MOD_{}", st_int_width(w)),
        StHelper::Neg(w) => format!("SAL_NEG_{}", st_int_width(w)),
        StHelper::IntCast(s, d) => format!("SAL_CAST_{}_TO_{}", st_int_width(s), st_int_width(d)),
        StHelper::FloatToInt { is_f32, dst } => {
            format!(
                "SAL_{}_TO_{}",
                if is_f32 { "REAL" } else { "LREAL" },
                st_int_width(dst)
            )
        }
    }
}

fn emit_fault_ret(out: &mut String, fn_name: &str, code: u8, indent: usize) {
    let pad = " ".repeat(indent);
    let _ = writeln!(
        out,
        "{pad}SAL_FAULT := TRUE;\n{pad}SAL_FAULT_CODE := {code};\n{pad}{fn_name} := 0;\n{pad}RETURN;"
    );
}

fn emit_add_sub_helper(out: &mut String, w: IntWidth, is_add: bool) {
    let ty = st_int_width(w);
    let name = if is_add {
        format!("SAL_ADD_{ty}")
    } else {
        format!("SAL_SUB_{ty}")
    };
    let min_l = st_min_lit(w);
    let max_l = w.max_val();
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    if w.is_signed() {
        let (upper, lower, bound_op) = if is_add {
            (">", "<", "-")
        } else {
            ("<", ">", "+")
        };
        for (sign, cmp, bound) in [(upper, ">", max_l.to_string()), (lower, "<", min_l)] {
            let _ = writeln!(
                out,
                "    IF b {sign} 0 THEN\n        IF a {cmp} ({bound} {bound_op} b) THEN"
            );
            emit_fault_ret(out, &name, 1, 12);
            out.push_str("        END_IF;\n    END_IF;\n");
        }
        let op = if is_add { "+" } else { "-" };
        let _ = writeln!(out, "    {name} := a {op} b;\nEND_FUNCTION\n");
        return;
    } else if is_add {
        let _ = writeln!(out, "    IF a > ({max_l} - b) THEN");
    } else {
        let _ = writeln!(out, "    IF a < b THEN");
    }
    emit_fault_ret(out, &name, 1, 8);
    let op = if is_add { "+" } else { "-" };
    let _ = writeln!(out, "    END_IF;\n    {name} := a {op} b;\nEND_FUNCTION\n");
}

fn emit_mul_helper(out: &mut String, w: IntWidth) {
    let ty = st_int_width(w);
    let name = format!("SAL_MUL_{ty}");
    let min_l = st_min_lit(w);
    let max_l = w.max_val();
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    if w.is_signed() {
        let _ = writeln!(
            out,
            "    IF (a = 0) OR (b = 0) THEN\n        {name} := 0;\n        RETURN;\n    END_IF;"
        );
        let _ = writeln!(
            out,
            "    IF ((a = {min_l}) AND (b = -1)) OR ((b = {min_l}) AND (a = -1)) THEN"
        );
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;");
        for (sign, bound) in [
            ("(a > 0) AND (b > 0)", format!("a > ({max_l} / b)")),
            ("(a > 0) AND (b < 0)", format!("b < ({min_l} / a)")),
            ("(a < 0) AND (b > 0)", format!("a < ({min_l} / b)")),
            ("(a < 0) AND (b < 0)", format!("a < ({max_l} / b)")),
        ] {
            let _ = writeln!(out, "    IF {sign} THEN\n        IF {bound} THEN");
            emit_fault_ret(out, &name, 1, 12);
            out.push_str("        END_IF;\n    END_IF;\n");
        }
    } else {
        let _ = writeln!(out, "    IF b <> 0 THEN\n        IF a > ({max_l} / b) THEN");
        emit_fault_ret(out, &name, 1, 12);
        out.push_str("        END_IF;\n    END_IF;\n");
    }
    let _ = writeln!(out, "    {name} := a * b;\nEND_FUNCTION\n");
}

fn emit_div_mod_helper(out: &mut String, w: IntWidth, is_div: bool) {
    let ty = st_int_width(w);
    let name = if is_div {
        format!("SAL_DIV_{ty}")
    } else {
        format!("SAL_MOD_{ty}")
    };
    let min_l = st_min_lit(w);
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\n    b : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let _ = writeln!(out, "    IF b = 0 THEN");
    emit_fault_ret(out, &name, 2, 8);
    let _ = writeln!(out, "    END_IF;");
    if w.is_signed() {
        let _ = writeln!(out, "    IF (a = {min_l}) AND (b = -1) THEN");
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;");
    }
    let op = if is_div { "/" } else { "MOD" };
    let _ = writeln!(out, "    {name} := a {op} b;\nEND_FUNCTION\n");
}

/// `-a`: traps on `MIN` (signed) or on any non-zero value (unsigned).
fn emit_neg_helper(out: &mut String, w: IntWidth) {
    let ty = st_int_width(w);
    let name = format!("SAL_NEG_{ty}");
    let _ = writeln!(
        out,
        "FUNCTION {name} : {ty}\nVAR_INPUT\n    a : {ty};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    if w.is_signed() {
        let _ = writeln!(out, "    IF a = {} THEN", st_min_lit(w));
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;\n    {name} := -a;\nEND_FUNCTION\n");
    } else {
        let _ = writeln!(out, "    IF a <> 0 THEN");
        emit_fault_ret(out, &name, 1, 8);
        let _ = writeln!(out, "    END_IF;\n    {name} := 0;\nEND_FUNCTION\n");
    }
}

fn emit_int_cast_helper(out: &mut String, sw: IntWidth, dw: IntWidth) {
    let st = st_int_width(sw);
    let dt = st_int_width(dw);
    let name = format!("SAL_CAST_{st}_TO_{dt}");
    let _ = writeln!(
        out,
        "FUNCTION {name} : {dt}\nVAR_INPUT\n    v : {st};\nEND_VAR\n{ST_FAULT_PARAMS}\n    {ST_FAULT_GUARD}"
    );
    let cond = match (sw.is_signed(), dw.is_signed()) {
        (true, true) => format!("(v < {}) OR (v > {})", st_min_lit(dw), dw.max_val()),
        (false, _) => format!("v > {}", dw.max_val()),
        (true, false) if dw.max_val() < sw.max_val() => {
            format!("(v < 0) OR (v > {})", dw.max_val())
        }
        (true, false) => "v < 0".to_string(),
    };
    let _ = writeln!(out, "    IF {cond} THEN");
    emit_fault_ret(out, &name, 3, 8);
    let _ = writeln!(
        out,
        "    END_IF;\n    {name} := {st}_TO_{dt}(v);\nEND_FUNCTION\n"
    );
}

fn emit_float_cast_helper(out: &mut String, is_f32: bool, dst: IntWidth) {
    let src = if is_f32 { "REAL" } else { "LREAL" };
    let dt = st_int_width(dst);
    let name = format!("SAL_{src}_TO_{dt}");
    let (lo_op, lo, hi) = match dst {
        IntWidth::Int8 => (">", "-129.0", "128.0"),
        IntWidth::Int16 => (">", "-32769.0", "32768.0"),
        IntWidth::Int32 if is_f32 => (">=", "-2147483648.0", "2147483648.0"),
        IntWidth::Int32 => (">", "-2147483649.0", "2147483648.0"),
        IntWidth::Int64 => (">=", "-9223372036854775808.0", "9223372036854775808.0"),
        IntWidth::UInt8 => (">", "-1.0", "256.0"),
        IntWidth::UInt16 => (">", "-1.0", "65536.0"),
        IntWidth::UInt32 => (">", "-1.0", "4294967296.0"),
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => (">", "-1.0", "18446744073709551616.0"),
    };
    // `TRUNC` is overloaded on its result type, and an untyped one defaults to `DINT` on many
    // PLCs: assign it only to a 64-bit `LINT` / `ULINT` (the result itself, or `t`), then narrow
    // the in-range value explicitly. (MatIEC's `LREAL_TO_*` round through the runtime's
    // `iec_lib_fmod`, so they are not used.)
    let wide = if dst.is_signed() { "LINT" } else { "ULINT" };
    let vars = if dt == wide { String::new() } else { format!("\nVAR\n    t : {wide};\nEND_VAR") };
    let _ = writeln!(
        out,
        "FUNCTION {name} : {dt}\nVAR_INPUT\n    v : {src};\nEND_VAR\n{ST_FAULT_PARAMS}{vars}\n    {ST_FAULT_GUARD}"
    );
    let _ = writeln!(out, "    IF NOT ((v {lo_op} {lo}) AND (v < {hi})) THEN");
    emit_fault_ret(out, &name, 3, 8);
    let assign = if dt == wide { format!("{name} := TRUNC(v);") } else { format!("t := TRUNC(v);\n    {name} := {wide}_TO_{dt}(t);") };
    let _ = writeln!(out, "    END_IF;\n    {assign}\nEND_FUNCTION\n");
}

pub fn emit_st_checked_helpers(out: &mut String, used: &BTreeSet<StHelper>) {
    if used.is_empty() {
        return;
    }
    for &helper in used {
        match helper {
            StHelper::Add(w) => emit_add_sub_helper(out, w, true),
            StHelper::Sub(w) => emit_add_sub_helper(out, w, false),
            StHelper::Mul(w) => emit_mul_helper(out, w),
            StHelper::Div(w) => emit_div_mod_helper(out, w, true),
            StHelper::Mod(w) => emit_div_mod_helper(out, w, false),
            StHelper::Neg(w) => emit_neg_helper(out, w),
            StHelper::IntCast(s, d) => emit_int_cast_helper(out, s, d),
            StHelper::FloatToInt { is_f32, dst } => emit_float_cast_helper(out, is_f32, dst),
        }
    }
}

/// Escapes a module-scope (`FUNCTION` / `TYPE`) name that MatIEC's bundled standard library
/// (`ieclib.txt`) also declares: under `iec2c -p` a POU named after a library function block
/// (`PID`, `RAMP`) or one of its variables (`RUN`, `XIN`, `Q`, `IN1`, `MX`) aborts or crashes
/// the parse of that block, since IEC identifiers are case-insensitive.
pub fn st_global_ident(name: &str) -> String {
    const MATIEC_LIB_NAMES: &[&str] = &[
        "AUTO", "BUSY", "CD", "CDT", "CD_T", "CLAIM", "CLK", "CTD_DINT", "CTD_LINT", "CTD_UDINT",
        "CTD_ULINT", "CTUD_DINT", "CTUD_LINT", "CTUD_UDINT", "CTUD_ULINT", "CTU_DINT", "CTU_LINT",
        "CTU_UDINT", "CTU_ULINT", "CU", "CURRENT_TIME", "CU_T", "CV", "CYCLE", "DERIVATIVE",
        "DTERM", "EPS", "ERROR", "ET", "G", "HYSTERESIS", "IN", "IN0", "IN1", "IN2", "INTEGRAL",
        "ITERM", "K", "KP", "L", "LD", "M", "MN", "MX", "N", "OFFSET", "P", "PDT", "PID",
        "PREV_IN", "PT", "PV", "Q", "Q1", "QD", "QU", "Q_INTERNAL", "R", "R1", "RAMP", "RELEASE",
        "RTC", "RUN", "S", "S1", "SEMA", "SP", "START_TIME", "STATE", "T", "TD", "TR", "X0", "X1",
        "X2", "X3", "XI", "XIN", "XIN1", "XIN2", "XOUT",
    ];
    if MATIEC_LIB_NAMES.contains(&name.to_ascii_uppercase().as_str()) {
        format!("sal_{name}")
    } else {
        name.to_string()
    }
}

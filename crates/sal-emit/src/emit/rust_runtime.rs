//! Rust runtime preamble: the `sal_trap` sink, checked-arithmetic / cast / shift / index
//! helpers registered on first use, and the exact `Decimal128` (`SalDecimal`) implementation.

use sal_mir::mir::{TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST, TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Which runtime helpers the emitted module references.
#[derive(Default)]
pub struct RsUses {
    pub arith_widths: BTreeSet<IntWidth>,
    pub uses_narrow: bool,
    pub float_to_int: BTreeSet<(bool, IntWidth)>,
    pub uses_decimal: bool,
    pub uses_trap: bool,
    /// Shift / rotate / index / view helpers, emitted verbatim.
    pub helpers: BTreeSet<String>,
}

pub fn rs_int_info(w: IntWidth) -> (&'static str, bool) {
    match w {
        IntWidth::Int8 => ("i8", true),
        IntWidth::Int16 => ("i16", true),
        IntWidth::Int32 => ("i32", true),
        IntWidth::Int64 => ("i64", true),
        IntWidth::Int128 => ("i128", true),
        IntWidth::UInt8 => ("u8", false),
        IntWidth::UInt16 => ("u16", false),
        IntWidth::UInt32 => ("u32", false),
        IntWidth::UInt64 => ("u64", false),
        IntWidth::UInt128 => ("u128", false),
    }
}

/// The `sal_trap` message of a `SAL-MIR` `TrapIf` code.
pub fn rs_trap_message(code: u8) -> &'static str {
    match code {
        TRAP_OVERFLOW => "sal: integer overflow",
        TRAP_DIV_ZERO => "sal: integer division error",
        TRAP_CAST => "sal: integer cast out of range",
        TRAP_CONTRACT => "SAL contract violation",
        TRAP_BOUNDS => "sal: array index out of bounds",
        TRAP_ASSERT => "sal: assertion failed",
        _ => "sal: trap",
    }
}

/// Registers `sal_{shl,shr,rotl,rotr}_{T}_{C}`: traps unless `0 <= n < T::BITS`.
pub fn rs_shift_helper(uses: &mut RsUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    let ((t, _), (ct, _)) = (rs_int_info(w), rs_int_info(cw));
    let name = format!("sal_{op}_{t}_{ct}");
    let method = match op {
        "shl" => "wrapping_shl",
        "shr" => "wrapping_shr",
        "rotl" => "rotate_left",
        _ => "rotate_right",
    };
    uses.uses_trap = true;
    uses.helpers.insert(format!(
        "fn {name}(a: {t}, n: {ct}) -> {t} {{ match <u32 as std::convert::TryFrom<{ct}>>::try_from(n) {{ Ok(c) if c < {t}::BITS => a.{method}(c), _ => sal_trap(\"sal: shift count out of range\") }} }}\n"
    ));
    name
}

/// Registers `sal_idx_{C}`: converts an index to `usize`, trapping unless `0 <= i < n`.
pub fn rs_index_helper(uses: &mut RsUses, cw: IntWidth) -> String {
    let (ct, _) = rs_int_info(cw);
    let name = format!("sal_idx_{ct}");
    uses.uses_trap = true;
    uses.helpers.insert(format!(
        "fn {name}(i: {ct}, n: usize) -> usize {{ match <usize as std::convert::TryFrom<{ct}>>::try_from(i) {{ Ok(v) if v < n => v, _ => sal_trap(\"sal: array index out of bounds\") }} }}\n"
    ));
    name
}

/// Registers the bounds-checked `sal_slice_sub` / `sal_slice_get` view helpers.
pub fn rs_use_views(uses: &mut RsUses) {
    uses.uses_trap = true;
    uses.helpers.insert(super::super::p112_views::RUST_VIEWS.to_string());
}

fn rs_needs_trap(uses: &RsUses) -> bool {
    !uses.arith_widths.is_empty()
        || uses.uses_narrow
        || !uses.float_to_int.is_empty()
        || uses.uses_decimal
        || uses.uses_trap
}

fn emit_rs_arith_width(out: &mut String, w: IntWidth) {
    let (t, signed) = rs_int_info(w);
    let _ = writeln!(
        out,
        "fn sal_add_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_add(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_sub_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_sub(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_mul_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_mul(b) {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}\n\
         fn sal_div_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_div(b) {{ Some(v) => v, None => sal_trap(\"sal: integer division error\") }} }}\n\
         fn sal_rem_{t}(a: {t}, b: {t}) -> {t} {{ match a.checked_rem(b) {{ Some(v) => v, None => sal_trap(\"sal: integer remainder error\") }} }}"
    );
    if signed {
        let _ = writeln!(
            out,
            "fn sal_neg_{t}(a: {t}) -> {t} {{ match a.checked_neg() {{ Some(v) => v, None => sal_trap(\"sal: integer overflow\") }} }}"
        );
    }
}

fn emit_rs_float_to_int(out: &mut String, is_f32: bool, dst: IntWidth) {
    let ft = if is_f32 { "f32" } else { "f64" };
    let (dt, _) = rs_int_info(dst);
    let cond = match (is_f32, dst) {
        (false, IntWidth::Int8) => "x > -129.0 && x < 128.0",
        (false, IntWidth::Int16) => "x > -32769.0 && x < 32768.0",
        (false, IntWidth::Int32) => "x > -2147483649.0 && x < 2147483648.0",
        (_, IntWidth::Int128) => "x >= -1.7014118346046923e38 && x < 1.7014118346046923e38",
        (_, IntWidth::UInt128) => "x > -1.0 && (x as f64) < 3.402823669209385e38",
        (false, IntWidth::Int64) => "x >= -9223372036854775808.0 && x < 9223372036854775808.0",
        (false, IntWidth::UInt8) => "x > -1.0 && x < 256.0",
        (false, IntWidth::UInt16) => "x > -1.0 && x < 65536.0",
        (false, IntWidth::UInt32) => "x > -1.0 && x < 4294967296.0",
        (false, IntWidth::UInt64) => "x > -1.0 && x < 18446744073709551616.0",
        (true, IntWidth::Int8) => "x > -129.0_f32 && x < 128.0_f32",
        (true, IntWidth::Int16) => "x > -32769.0_f32 && x < 32768.0_f32",
        (true, IntWidth::Int32) => "x >= -2147483648.0_f32 && x < 2147483648.0_f32",
        (true, IntWidth::Int64) => "x >= -9223372036854775808.0_f32 && x < 9223372036854775808.0_f32",
        (true, IntWidth::UInt8) => "x > -1.0_f32 && x < 256.0_f32",
        (true, IntWidth::UInt16) => "x > -1.0_f32 && x < 65536.0_f32",
        (true, IntWidth::UInt32) => "x > -1.0_f32 && x < 4294967296.0_f32",
        (true, IntWidth::UInt64) => "x > -1.0_f32 && x < 18446744073709551616.0_f32",
    };
    let _ = writeln!(
        out,
        "fn sal_{ft}_to_{dt}(x: {ft}) -> {dt} {{ if !({cond}) {{ sal_trap(\"sal: float cast out of range\"); }} x as {dt} }}"
    );
}

/// The `SalDecimal` type and the `SalU256` wide-integer kernel of the exact `Decimal128` runtime.
const RS_DEC_U256: &str = include_str!("rt/rust_dec_u256.rs.inc");

/// The `SalDecimal` methods and its `PartialEq` / `Eq` / `PartialOrd` / `Ord` impls.
const RS_DEC_METHODS: &str = include_str!("rt/rust_dec_methods.rs.inc");

pub fn emit_rs_preamble(out: &mut String, uses: &RsUses) {
    out.push_str(
        "// Generated by SAL Stage 0 — lifetime-free Rust (MVS -> &T / &mut T / T)\n\
         #![forbid(unsafe_code)]\n\
         #![allow(non_snake_case, unused_parens, dead_code, unused_variables, unused_mut, unused_assignments, unreachable_code, unreachable_patterns, unused_comparisons, unconditional_recursion, non_camel_case_types)]\n\n",
    );
    if rs_needs_trap(uses) {
        out.push_str("fn sal_trap(msg: &'static str) -> ! { std::panic::panic_any(msg) }\n");
    }
    for &w in &uses.arith_widths {
        emit_rs_arith_width(out, w);
    }
    for helper in &uses.helpers {
        out.push_str(helper);
    }
    if uses.uses_narrow {
        out.push_str(
            "fn sal_narrow<S, D: std::convert::TryFrom<S>>(x: S) -> D { match D::try_from(x) { Ok(v) => v, Err(_) => sal_trap(\"sal: integer cast out of range\") } }\n",
        );
    }
    for &(is_f32, dst) in &uses.float_to_int {
        emit_rs_float_to_int(out, is_f32, dst);
    }
    if uses.uses_decimal {
        out.push_str(RS_DEC_U256);
        out.push_str(RS_DEC_METHODS);
    }
    if rs_needs_trap(uses) {
        out.push('\n');
    }
}

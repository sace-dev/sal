//! JavaScript (ES2022) runtime preamble and spelling helpers for the `SAL-MIR` printer. Every
//! SAL integer is an exact `BigInt` checked against its width (`salChk`), `Decimal` is an
//! exact normalized `{ m, s }` Decimal128, records / choices / arrays are plain objects and
//! arrays with value semantics (`salClone` on copy, `salAssignObj` through `edit`; `salEq`
//! compares `Slice` views tagged by `salTagSlice` element-wise), `String` order is unsigned
//! UTF-8 (`salStrCmp`), `decimalFromScaled` keeps its scale like the native runtime, and every
//! `TrapIf` code throws through `salTrap` (`RangeError`, or `Error` for contracts / asserts).

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::super::mir_common::mir_ident_mangle;
use sal_core::numeric::{Decimal128, IntWidth};
use std::fmt::Write as _;

pub(super) const TARGET: &str = "js";
const JS_INT_AND_MVS_PREAMBLE: &str = include_str!("rt/js_int_mvs.js");
const JS_DECIMAL_PREAMBLE: &str = include_str!("rt/js_decimal.js");

/// The checked-integer / MVS / trap runtime (`has_runtime`) and the Decimal128 runtime.
pub(super) fn emit_js_preamble(out: &mut String, has_runtime: bool, use_decimal: bool) {
    if has_runtime {
        out.push_str(JS_INT_AND_MVS_PREAMBLE);
        out.push('\n');
    }
    if use_decimal {
        out.push_str(JS_DECIMAL_PREAMBLE);
        out.push('\n');
    }
}

// @sace-calls is_js_reserved
/// `name` prefixed with `sal_` when it is a reserved word, a global the emitted code relies on,
/// or a dangerous property key (`sal_core::symbols::js`): every identifier, record field, choice
/// constructor and export goes through here, so an export named `then` never makes the module
/// namespace thenable and a field named `__proto__` never reaches `out[k] = v` / `Object.assign`.
pub(super) fn js_ident(name: &str) -> String {
    if sal_core::symbols::js::is_js_reserved(name) { format!("sal_{name}") } else { name.to_string() }
}

/// A `SAL-MIR` local: compiler names (`x.1`, `$t.2`) spell `.` as `$`, which no SAL identifier
/// contains, so they never collide with source names.
// @sace-calls js_ident
pub(super) fn js_local(name: &str) -> String {
    js_ident(&name.replace('.', "$"))
}

/// A function / choice name (`a::b` mangled exactly like the native linkers).
// @sace-calls mir_ident_mangle
// @sace-calls js_ident
pub(super) fn js_global(name: &str) -> String {
    js_ident(&mir_ident_mangle(name))
}

/// The `tag` string of a choice variant (`a::V` mangled like [`js_global`], so namespaced
/// variants spell the same tag in constructors, matches, and the host namespace).
// @sace-calls str_lit
// @sace-calls mir_ident_mangle
pub(super) fn js_tag(variant: &str) -> String {
    str_lit(&mir_ident_mangle(variant))
}

/// The `min, max` `BigInt` bounds of `w`.
pub(super) fn int_bounds_args(w: IntWidth) -> String {
    format!("{}n, {}n", w.min_val(), w.max_val())
}

pub(super) fn int_lit(n: i128) -> String {
    if n < 0 { format!("({n}n)") } else { format!("{n}n") }
}

/// A JS number literal (`Math.fround` keeps `Float32` values single precision).
pub(super) fn float_lit(v: f64, single: bool) -> String {
    let text = if v.is_nan() {
        "NaN".to_string()
    } else if v.is_infinite() {
        if v > 0.0 { "Infinity".to_string() } else { "(-Infinity)".to_string() }
    } else if v.is_sign_negative() {
        format!("({v:?})")
    } else {
        format!("{v:?}")
    };
    if single { format!("Math.fround({text})") } else { text }
}

/// A double-quoted JS string literal; everything outside printable ASCII is `\u{..}`-escaped.
pub(super) fn str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            ' '..='~' => out.push(ch),
            other => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(other));
            }
        }
    }
    out.push('"');
    out
}

/// An exact, normalized Decimal128 literal `({ m, s })`.
// @sace-calls unsupported
pub(super) fn dec_lit(text: &str) -> Result<String, EmitError> {
    let dec = Decimal128::parse_str(text).map_err(|e| unsupported(TARGET, format!("Decimal literal `{text}`: {e}")))?.normalize();
    Ok(format!("({{ m: {}n, s: {} }})", dec.mantissa(), dec.scale()))
}

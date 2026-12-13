//! C11 lexical layer of the `SAL-MIR` printer: keyword-safe identifiers (`a::b` functions and
//! types mangle to `sal_ns_…` exactly like the AOT objects), exact typed literals (integers,
//! shortest round-trip floats, `Decimal128`, byte-exact UTF-8 strings), the C spelling of every
//! lowerable [`MirType`] (scalar `Slice<T>` views register their typedef and bounds-checked
//! helpers), zero values, and the target's trap statement (`abort()` or the fault flag).

#![forbid(unsafe_code)]

use super::c_runtime::{CUses, c_width_type};
use super::super::mir_common::mir_ident_mangle;
use super::super::{EmitError, unsupported};
use sal_mir::mir::MirType;
use sal_core::numeric::{Decimal128, IntWidth};
use std::fmt::Write as _;

pub const TARGET: &str = "c";

pub fn c_ident(name: &str) -> String {
    match name {
        "auto" | "break" | "case" | "char" | "const" | "continue" | "default" | "do" | "double"
        | "else" | "enum" | "extern" | "float" | "for" | "goto" | "if" | "inline" | "int"
        | "long" | "register" | "restrict" | "return" | "short" | "signed" | "sizeof"
        | "static" | "struct" | "switch" | "typedef" | "union" | "unsigned" | "void"
        | "volatile" | "while" | "_Alignas" | "_Alignof" | "_Atomic" | "_Bool" | "_Complex"
        | "_Generic" | "_Imaginary" | "_Noreturn" | "_Static_assert" | "_Thread_local"
        | "bool" | "true" | "false" | "alignas" | "alignof" | "constexpr" | "nullptr"
        | "static_assert" | "thread_local" | "typeof" | "typeof_unqual" => format!("sal_{name}"),
        _ => name.to_string(),
    }
}

/// C name of a `SAL-MIR` function, record, choice, or variant (`a::b` -> `sal_ns_1a1b`).
// @sace-calls c_ident
// @sace-calls mir_ident_mangle
pub fn c_name(name: &str) -> String {
    c_ident(&mir_ident_mangle(name))
}

/// C name of a `SAL-MIR` local: source names stay as written (keyword-escaped); lowering
/// temporaries (`$sc`) and shadowing renames (`x.1`) move into the reserved `sal_l_` space.
// @sace-calls c_ident
pub fn c_local(name: &str) -> String {
    if name.contains(['$', '.']) {
        format!("sal_l_{}", name.replace('$', "").replace('.', "_"))
    } else {
        c_ident(name)
    }
}

pub fn c_int_lit_typed(n: i128, width: Option<IntWidth>) -> Result<String, EmitError> {
    if let Some(w) = width {
        if w != IntWidth::UInt128 && !w.in_range(n) {
            return Err(unsupported(TARGET, format!("integer literal `{n}` out of `{w:?}` range")));
        }
        return Ok(match (w, n) {
            (IntWidth::Int128 | IntWidth::UInt128, v) => {
                let bits = v.cast_unsigned();
                let hi = bits >> 64;
                let lo = bits & u128::from(u64::MAX);
                format!("(({})(((unsigned __int128){hi}ULL << 64) | {lo}ULL))", c_width_type(w))
            }
            (IntWidth::Int8, -128) => "INT8_MIN".to_string(),
            (IntWidth::Int16, -32_768) => "INT16_MIN".to_string(),
            (IntWidth::Int32, -2_147_483_648) => "INT32_MIN".to_string(),
            (IntWidth::Int64, -9_223_372_036_854_775_808) => "INT64_MIN".to_string(),
            (IntWidth::Int64, v) => format!("{v}LL"),
            (IntWidth::UInt64, v) => format!("{v}ULL"),
            (w, v) if w.is_signed() => format!("(({})({v}LL))", c_width_type(w)),
            (w, v) => format!("(({})({v}ULL))", c_width_type(w)),
        });
    }
    if n == i128::from(i64::MIN) {
        Ok("(-9223372036854775807LL - 1LL)".to_string())
    } else if (i128::from(i64::MIN)..=i128::from(i64::MAX)).contains(&n) {
        Ok(format!("{n}LL"))
    } else if (i128::from(i64::MAX) + 1..=i128::from(u64::MAX)).contains(&n) {
        Ok(format!("{n}ULL"))
    } else {
        Err(unsupported(TARGET, format!("integer literal `{n}` out of 64-bit range")))
    }
}

/// Shortest round-trip `double` / `float` literal (non-finite values fail closed).
#[allow(clippy::cast_possible_truncation)] // Float32 literals are stored as exact f32 values.
pub fn c_float_lit(v: f64, single: bool) -> Result<String, EmitError> {
    if !v.is_finite() {
        return Err(unsupported(TARGET, "non-finite float literal"));
    }
    Ok(if single { format!("{:?}f", v as f32) } else { format!("{v:?}") })
}

/// `sal_dec_lit(neg, hi, lo, scale)` for the exact base-10 literal `text` (e.g. `-0.30`).
#[allow(clippy::cast_possible_truncation)] // Splitting the 128-bit magnitude into two words.
pub fn c_decimal_lit(text: &str, uses: &mut CUses) -> Result<String, EmitError> {
    let dec = Decimal128::parse_str(text).map_err(|_| unsupported(TARGET, format!("invalid Decimal literal `{text}`")))?;
    uses.uses_decimal = true;
    let m = dec.mantissa();
    let mag = m.unsigned_abs();
    let (hi, lo) = ((mag >> 64) as u64, mag as u64);
    Ok(format!("sal_dec_lit({}, {hi}ULL, {lo}ULL, {})", m < 0, dec.scale()))
}

/// A C string literal holding exactly the UTF-8 bytes of `s` (octal escapes for control and
/// non-ASCII bytes, `\?` against trigraphs); an embedded NUL fails closed, since every C
/// `String` operation would stop at it.
pub fn c_str_lit(s: &str) -> Result<String, EmitError> {
    if s.contains('\0') {
        return Err(unsupported(TARGET, "String literal with an embedded NUL byte"));
    }
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' | b'\\' | b'?' => {
                out.push('\\');
                out.push(char::from(b));
            }
            0x20..=0x7e => out.push(char::from(b)),
            _ => {
                let _ = write!(out, "\\{b:03o}");
            }
        }
    }
    out.push('"');
    Ok(out)
}

/// `s` without redundant outer parentheses (`if (a == b)`, never `if ((a == b))`).
pub fn strip_outer_parens(mut s: &str) -> &str {
    while s.len() >= 2 && s.starts_with('(') && s.ends_with(')') {
        let (mut depth, mut in_str, mut escaped) = (0usize, false, false);
        for (i, b) in s.bytes().enumerate() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    in_str = false;
                }
                continue;
            }
            match b {
                b'"' => in_str = true,
                b'(' => depth += 1,
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 && i + 1 < s.len() {
                        return s;
                    }
                }
                _ => {}
            }
        }
        if depth != 0 {
            return s;
        }
        s = &s[1..s.len() - 1];
    }
    s
}

/// The trap statement for `code`: `abort();`, or (with `--fault=flag`) raise the fault flag and
/// `return{ret}` (`ret` is `""` or `" <value>"`).
pub fn trap(uses: &mut CUses, code: u8, ret: &str) -> String {
    if uses.fault_flag {
        format!("{{ sal_fault = 1; sal_fault_code = {code}; return{ret}; }}")
    } else {
        uses.uses_abort = true;
        "abort();".to_string()
    }
}

/// Native views are three words. Standalone C uses a per-element `{ const T *base; int64_t len; }` view whose
/// typedef (also needed by `--header`) and bounds-checked `_sub` / `_get` helpers are registered.
// @sace-calls c_type
// @sace-calls trap
fn c_slice_type(elem: &MirType, uses: &mut CUses) -> Result<String, EmitError> {
    if uses.native_header {
        let et = c_type(elem, uses)?;
        let view = format!("sal_slice_{}", et.replace(' ', "_"));
        uses.slice_typedefs.insert(format!("typedef struct {{ {et} *ptr; int64_t len; int64_t list; }} {view};"));
        return Ok(view);
    }
    if !matches!(elem, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool) {
        return Err(unsupported(TARGET, "Slice views over non-scalar elements"));
    }
    let et = c_type(elem, uses)?;
    let view = format!("sal_slice_{}", et.replace(' ', "_"));
    let (sub, get) = (trap(uses, 5, " s"), trap(uses, 5, &format!(" ({et})0")));
    uses.slice_typedefs.insert(format!("typedef struct {{ const {et} *base; int64_t len; }} {view};"));
    uses.p111_helpers.insert(format!(
        "static inline {view} {view}_sub({view} s, int64_t lo, int64_t hi) {{ if (lo < 0 || hi < lo || hi > s.len) {sub} s.base += lo; s.len = hi - lo; return s; }}\n\
         static inline {et} {view}_get({view} s, int64_t i) {{ if ((uint64_t)i >= (uint64_t)s.len) {get} return s.base[i]; }}"
    ));
    Ok(view)
}

/// C spelling of a by-value `SAL-MIR` type (arrays go through [`c_decl`]).
// @sace-calls c_width_type
// @sace-calls c_name
// @sace-calls c_slice_type
pub fn c_type(ty: &MirType, uses: &mut CUses) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) => c_width_type(*w).to_string(),
        MirType::Float32 => "float".to_string(),
        MirType::Float64 => "double".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Unit | MirType::String | MirType::Decimal if uses.native_header => "int64_t".to_string(),
        MirType::Unit => "void".to_string(),
        MirType::String => "const char*".to_string(),
        MirType::Decimal => {
            uses.uses_decimal = true;
            "SalDecimal".to_string()
        }
        MirType::Record(n) | MirType::Choice(n) => c_name(n),
        MirType::Slice(elem) => c_slice_type(elem, uses)?,
        MirType::Array(..) => return Err(unsupported(TARGET, "Array value type")),
        MirType::StrSlice => return Err(unsupported(TARGET, "StrSlice views")),
        MirType::Bytes => return Err(unsupported(TARGET, "Bytes")),
        other => return Err(unsupported(TARGET, format!("type `{other:?}`"))),
    })
}

/// `(element type, "[N][M]…")` of a possibly nested array type.
fn array_dims(ty: &MirType) -> Result<(&MirType, String), EmitError> {
    let (mut cur, mut dims) = (ty, String::new());
    while let MirType::Array(elem, size) = cur {
        if *size == 0 {
            return Err(unsupported(TARGET, "zero-length Array"));
        }
        let _ = write!(dims, "[{size}]");
        cur = elem;
    }
    Ok((cur, dims))
}

/// Declaration of `cname` with type `ty` (`int64_t xs[3]` for arrays).
// @sace-calls array_dims
// @sace-calls c_type
pub fn c_decl(ty: &MirType, cname: &str, uses: &mut CUses) -> Result<String, EmitError> {
    let (elem, dims) = array_dims(ty)?;
    Ok(format!("{} {cname}{dims}", c_type(elem, uses)?))
}

/// `sizeof` of `ty` spelled from the type (a decayed array parameter has pointer size).
// @sace-calls array_dims
// @sace-calls c_type
pub fn c_sizeof(ty: &MirType, uses: &mut CUses) -> Result<String, EmitError> {
    let (elem, dims) = array_dims(ty)?;
    Ok(format!("sizeof({}{dims})", c_type(elem, uses)?))
}

/// The all-zero value of a non-array, non-`Unit` type.
// @sace-calls c_type
pub fn c_zero(ty: &MirType, uses: &mut CUses) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Bool => "false".to_string(),
        MirType::Int(_) => "0".to_string(),
        MirType::Float32 => "0.0f".to_string(),
        MirType::Float64 => "0.0".to_string(),
        // An empty literal, never `NULL`: `strcmp` / `strlen` / byte reads need a real string.
        MirType::String => "\"\"".to_string(),
        other => format!("({}){{0}}", c_type(other, uses)?),
    })
}

#[cfg(test)]
mod tests {
    use super::c_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    #[test]
    fn c11_keywords_escape_and_compile_under_cc() {
        assert_eq!(c_ident("add"), "add");
        assert_eq!(c_ident("sal_res"), "sal_res");
        let kws = [
            "default", "switch", "register", "restrict", "auto", "signed", "unsigned", "volatile",
            "goto", "sizeof", "static", "const", "void", "char", "double", "float", "int", "long",
            "short", "struct", "typedef", "union", "inline", "_Bool", "_Atomic", "bool",
        ];
        for kw in kws {
            assert_eq!(c_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox\n  {kw}: Int32\nend\n\
                 choice KwChoice\n  Empty\n  Wrap({kw}: Int32)\nend\n\
                 function {kw}(edit boxIn: KwBox, x: Int32) returns Int32\n  effects none\ndo\n\
                   boxIn.{kw} = boxIn.{kw} + x\n  return boxIn.{kw}\nend\n\
                 function readParam({kw}: Int32, boxIn: KwBox) returns Int32\n  effects none\ndo\n\
                   let mut v: Int32 = {kw} + boxIn.{kw}\n  return v\nend\n\
                 function probe(x: Int32) returns Int32\n  effects none\ndo\n\
                   let mut b: KwBox = KwBox({kw}: x)\n  let c: KwChoice = Wrap({kw}: x)\n\
                   match c\n    case Wrap(v)\n      return {kw}(edit b, v) + readParam(v, b)\n    case Empty\n      return 0\n  end\nend\n\
                 function matchBind(c: KwChoice) returns Int32\n  effects none\ndo\n\
                   match c\n    case Wrap({kw})\n      return {kw}\n    case Empty\n      return 0\n  end\nend\n"
            );
            let parsed = parse_module(&src);
            assert!(parsed.is_ok(), "parse failed for `{kw}`");
            let Ok(module) = parsed else { continue };
            assert!(check_module(&module).is_ok(), "check failed for `{kw}`");
            let emitted = emit_module(&module, EmitTarget::C);
            assert!(emitted.is_ok(), "emit C failed for `{kw}`");
            let Ok(emitted) = emitted else { continue };
            if let Ok(mut child) = Command::new("cc")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-x", "c", "-", "-c", "-o", "/dev/null"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                if let Some(mut stdin) = child.stdin.take() {
                    assert!(stdin.write_all(emitted.as_bytes()).is_ok());
                }
                if let Ok(out) = child.wait_with_output() {
                    assert!(
                        out.status.success(),
                        "cc failed for `{kw}`:\n{}\n--- emitted ---\n{emitted}",
                        String::from_utf8_lossy(&out.stderr),
                    );
                }
            }
        }
    }
}

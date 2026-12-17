//! Rust 2024 spelling of `SAL-MIR` names and literals, and exact checked casts: widening
//! conversions are plain `as` / `From`, narrowing and float-to-int conversions trap.

use super::rust_runtime::{RsUses, rs_int_info};
use super::super::common::parse_decimal_lit;
use super::super::mir_common::mir_ident_mangle;
use super::super::{EmitError, unsupported};
use sal_mir::mir::MirType;
use sal_core::numeric::IntWidth;

pub const TARGET: &str = "rust";

/// Rust spelling of a SAL identifier: keywords get a `sal_` prefix, and the `__sal_` prefix of
/// emitter temporaries is reserved (`__sal_x` becomes `__sal_u__sal_x`, which no temporary uses).
pub fn rs_ident(name: &str) -> String {
    if name.starts_with("__sal_") {
        return format!("__sal_u{name}");
    }
    match name {
        "Self" => "SalSelf".to_string(),
        "as" | "async" | "await" | "break" | "const" | "continue" | "crate" | "dyn" | "else"
        | "enum" | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let"
        | "loop" | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "self"
        | "static" | "struct" | "super" | "trait" | "true" | "type" | "unsafe" | "use"
        | "where" | "while" | "abstract" | "become" | "box" | "do" | "final" | "macro"
        | "override" | "priv" | "try" | "typeof" | "unsized" | "virtual" | "yield" => {
            format!("sal_{name}")
        }
        _ => name.to_string(),
    }
}

/// Integer literal of width `w` (`MIN` values are spelled as constants, negatives in parens).
// @sace-calls rs_int_info
pub fn rs_int_lit(n: i128, w: IntWidth) -> Result<String, EmitError> {
    if w == IntWidth::UInt128 {
        return Ok(format!("{}_u128", n.cast_unsigned()));
    }
    if !w.in_range(n) {
        return Err(unsupported(TARGET, format!("integer literal `{n}` out of `{w:?}` range")));
    }
    let (rt, _) = rs_int_info(w);
    Ok(match (w, n) {
        (IntWidth::Int8, -128) => "i8::MIN".to_string(),
        (IntWidth::Int16, -32_768) => "i16::MIN".to_string(),
        (IntWidth::Int32, -2_147_483_648) => "i32::MIN".to_string(),
        (IntWidth::Int64, -9_223_372_036_854_775_808) => "i64::MIN".to_string(),
        (_, v) if v < 0 => format!("({v}_{rt})"),
        (_, v) => format!("{v}_{rt}"),
    })
}

/// Rust identifier of a `SAL-MIR` local: a source name keeps its [`rs_ident`] spelling, a
/// shadowing copy `x.1` becomes `__sal_vx_1` and a lowering temporary `$t.2` becomes
/// `__sal_dt_2` (`rs_ident` reserves `__sal_`, so neither ever meets a user name).
// @sace-calls rs_ident
pub fn rs_local(name: &str) -> String {
    if let Some(rest) = name.strip_prefix('$') {
        return format!("__sal_d{}", rest.replace('.', "_"));
    }
    match name.split_once('.') {
        Some((base, n)) => format!("__sal_v{base}_{n}"),
        None => rs_ident(name),
    }
}

/// Rust name of a record, choice, or function (`a::b::f` is mangled like the native linkers;
/// the `--proofs` clone `f$proved` is `__sal_proved_f`, a name `rs_ident` reserves).
// @sace-calls mir_ident_mangle
// @sace-calls rs_ident
pub fn rs_item_name(name: &str) -> String {
    if let Some(base) = name.strip_suffix("$proved") {
        return format!("__sal_proved_{}", rs_item_name(base));
    }
    rs_ident(&mir_ident_mangle(name))
}

/// Float literal of `ty` (`f32` values are exact in the `f64` that `SAL-MIR` stores).
#[allow(clippy::cast_possible_truncation)]
pub fn rs_float_lit(v: f64, f32_ty: bool) -> String {
    let t = if f32_ty { "f32" } else { "f64" };
    if v.is_nan() {
        return format!("{t}::NAN");
    }
    if v.is_infinite() {
        return format!("{t}::{}", if v > 0.0 { "INFINITY" } else { "NEG_INFINITY" });
    }
    let text = if f32_ty { format!("{:?}", v as f32) } else { format!("{v:?}") };
    if text.starts_with('-') { format!("({text}_{t})") } else { format!("{text}_{t}") }
}

/// Exact `Decimal128` literal (`-1.25` included) as a `SalDecimal` value.
// @sace-calls parse_decimal_lit
pub fn rs_decimal_lit(text: &str, uses: &mut RsUses) -> Result<String, EmitError> {
    let dec = parse_decimal_lit(text, false, TARGET)?;
    uses.uses_decimal = true;
    Ok(format!("SalDecimal {{ mantissa: {}_i128, scale: {}_u8 }}", dec.mantissa(), dec.scale()))
}

/// `true` when every `s` value fits `d` (a plain `as` conversion is then exact).
fn int_widens(s: IntWidth, d: IntWidth) -> bool {
    match (s.is_signed(), d.is_signed()) {
        (true, true) | (false, false) => d.bit_width() >= s.bit_width(),
        (false, true) => d.bit_width() > s.bit_width(),
        (true, false) => false,
    }
}

// @sace-calls rs_int_info
/// `Decimal` -> integer: truncate toward zero, trapping outside the destination range.
fn rs_dec_to_int(inner: &str, dw: IntWidth, uses: &mut RsUses) -> String {
    let (dt, signed) = rs_int_info(dw);
    match (dw, signed) {
        (IntWidth::Int64, _) => format!("({inner}).to_i64()"),
        (IntWidth::UInt64, _) => format!("({inner}).to_u64()"),
        (_, true) => {
            uses.uses_narrow = true;
            format!("sal_narrow::<i64, {dt}>(({inner}).to_i64())")
        }
        (_, false) => {
            uses.uses_narrow = true;
            format!("sal_narrow::<u64, {dt}>(({inner}).to_u64())")
        }
    }
}

/// Checked conversion of the rendered `inner` from `src` to `dst` (`SAL-MIR` `Cast`).
// @sace-calls int_widens
// @sace-calls rs_int_info
// @sace-calls rs_dec_to_int
pub fn rs_cast(src: &MirType, dst: &MirType, inner: &str, uses: &mut RsUses) -> Result<String, EmitError> {
    let float = |t: &MirType| if *t == MirType::Float32 { "f32" } else { "f64" };
    let dec = matches!((src, dst), (MirType::Decimal, _) | (_, MirType::Decimal));
    uses.uses_decimal |= dec && src != dst;
    Ok(match (src, dst) {
        _ if src == dst => inner.to_string(),
        (MirType::Int(s), MirType::Int(d)) if int_widens(*s, *d) => format!("(({inner}) as {})", rs_int_info(*d).0),
        (MirType::Int(_), MirType::Int(d)) => {
            uses.uses_narrow = true;
            format!("sal_narrow::<_, {}>({inner})", rs_int_info(*d).0)
        }
        (MirType::Int(_), MirType::Float32 | MirType::Float64) | (MirType::Float32 | MirType::Float64, MirType::Float32 | MirType::Float64) => {
            format!("(({inner}) as {})", float(dst))
        }
        (MirType::Float32 | MirType::Float64, MirType::Int(d)) => {
            uses.float_to_int.insert((*src == MirType::Float32, *d));
            format!("sal_{}_to_{}({inner})", float(src), rs_int_info(*d).0)
        }
        (MirType::Bool, MirType::Int(d)) => format!("{}::from({inner})", rs_int_info(*d).0),
        (MirType::Int(_), MirType::Bool) => format!("(({inner}) != 0)"),
        (MirType::Int(w), MirType::Decimal) if w.is_signed() => format!("SalDecimal::from_int(({inner}) as i64)"),
        (MirType::Int(_), MirType::Decimal) => format!("SalDecimal::from_u64(({inner}) as u64)"),
        (MirType::Float32 | MirType::Float64, MirType::Decimal) => format!("SalDecimal::from_f64(({inner}) as f64)"),
        (MirType::Decimal, MirType::Int(d)) => rs_dec_to_int(inner, *d, uses),
        (MirType::Decimal, MirType::Float64) => format!("({inner}).to_f64()"),
        (MirType::Decimal, MirType::Float32) => format!("(({inner}).to_f64() as f32)"),
        _ => return Err(unsupported(TARGET, format!("cast from `{src:?}` to `{dst:?}`"))),
    })
}

#[cfg(test)]
mod tests {
    use super::rs_ident;
    use crate::{EmitTarget, emit_module};
    use sal_core::{check_module, parse_module};
    use std::io::Write as _;
    use std::process::{Command, Stdio};

    #[test]
    fn rust_2024_keywords_escape_and_compile_under_rustc() {
        assert_eq!(rs_ident("add"), "add");
        assert_eq!(rs_ident("sal_res"), "sal_res");
        assert_eq!(rs_ident("Self"), "SalSelf");
        for kw in ["as", "break", "continue", "do", "else", "extern", "false", "for", "if", "let", "match", "mut", "return", "true", "try", "type", "while"] {
            assert_eq!(rs_ident(kw), format!("sal_{kw}"));
        }
        let kws = [
            "static", "const", "self", "impl", "trait", "pub", "ref", "move", "loop", "yield",
            "typeof", "in", "super", "crate", "async", "await", "dyn", "enum", "fn", "gen",
            "mod", "struct", "unsafe", "use", "where", "abstract", "become", "box", "final",
            "macro", "override", "priv", "unsized", "virtual",
        ];
        let mut combined = String::from("record Self\n  self: Int32\n  super: Int32\n  crate: Int32\nend\n");
        for (i, kw) in kws.iter().enumerate() {
            assert_eq!(rs_ident(kw), format!("sal_{kw}"));
            let src = format!(
                "record KwBox{i}\n  {kw}: Int32\nend\n\
                 choice KwChoice{i}\n  Empty{i}\n  Wrap{i}({kw}: Int32)\nend\n\
                 function fn_{i}(edit {kw}: KwBox{i}, x: Int32) returns Int32\n  effects none\ndo\n\
                   {kw}.{kw} = {kw}.{kw} + x\n  return {kw}.{kw}\nend\n\
                 function probe_{i}({kw}: Int32) returns Int32\n  effects none\ndo\n\
                   var b: KwBox{i} = KwBox{i}({kw}: {kw})\n\
                   let c: KwChoice{i} = Wrap{i}({kw}: {kw})\n\
                   match c\n    case Wrap{i}({kw})\n      return fn_{i}(edit b, {kw})\n    case Empty{i}\n      return 0\n  end\nend\n"
            );
            combined.push_str(&src);
        }
        combined.push_str(
            "function static(x: Self) returns Int32\n  effects none\ndo\n  return x.self + x.super + x.crate\nend\n\
             function callSelf(x: Int32) returns Int32\n  effects none\ndo\n  return static(Self(self: x, super: x, crate: x))\nend\n"
        );
        let parsed = parse_module(&combined);
        assert!(parsed.is_ok(), "parse failed: {parsed:?}");
        let Ok(module) = parsed else { return };
        assert!(check_module(&module).is_ok(), "check failed");
        let emitted = emit_module(&module, EmitTarget::Rust);
        assert!(emitted.is_ok(), "emit Rust failed");
        let Ok(emitted) = emitted else { return };
        let rmeta = std::env::temp_dir().join(format!("sal_rs_kw_{}.rmeta", std::process::id()));
        if let Ok(mut child) = Command::new("rustc")
            .args(["--crate-type", "lib", "--edition", "2024", "-D", "warnings", "--crate-name", "sal_kw_test", "--emit=metadata", "-"])
            .arg("-o")
            .arg(&rmeta)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
        {
            if let Some(mut stdin) = child.stdin.take() {
                assert!(stdin.write_all(emitted.as_bytes()).is_ok());
            }
            if let Ok(out) = child.wait_with_output() {
                let _ = std::fs::remove_file(&rmeta);
                assert!(
                    out.status.success(),
                    "rustc failed:\n{}\n--- emitted ---\n{emitted}",
                    String::from_utf8_lossy(&out.stderr),
                );
            }
        }
    }
}

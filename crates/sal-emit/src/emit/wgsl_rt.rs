//! WGSL runtime helpers: checked 32-bit integer arithmetic (division-free 16-bit split
//! `sal_mul_*`, `sal_rem_i32` as `a - (a / b) * b`), fast-math-safe `sal_div_f32`, checked
//! casts, shift / rotate counts, and array index checks. A failed check sets `sal_fault`,
//! which the host reports as a trap.

use crate::emit::{EmitError, unsupported};
use super::TARGET;
use sal_mir::mir::MirType;
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WgslScalar {
    I32,
    U32,
    F32,
}

/// The WGSL 32-bit scalar of `ty` (`None` for `Bool`, aggregates and other widths).
pub(super) const fn wgsl_scalar(ty: &MirType) -> Option<WgslScalar> {
    match ty {
        MirType::Int(IntWidth::Int32) => Some(WgslScalar::I32),
        MirType::Int(IntWidth::UInt32) => Some(WgslScalar::U32),
        MirType::Float32 => Some(WgslScalar::F32),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WgslHelper {
    AddI32,
    SubI32,
    MulI32,
    DivI32,
    RemI32,
    NegI32,
    AddU32,
    SubU32,
    MulU32,
    DivU32,
    RemU32,
    DivF32,
    I32ToU32,
    U32ToI32,
    F32ToI32,
    F32ToU32,
    CountI32,
    CountU32,
    IndexI32,
    IndexU32,
    RotlI32,
    RotrI32,
    RotlU32,
    RotrU32,
}

pub(super) const fn wgsl_helper_name(h: WgslHelper) -> &'static str {
    match h {
        WgslHelper::AddI32 => "sal_add_i32",
        WgslHelper::SubI32 => "sal_sub_i32",
        WgslHelper::MulI32 => "sal_mul_i32",
        WgslHelper::DivI32 => "sal_div_i32",
        WgslHelper::RemI32 => "sal_rem_i32",
        WgslHelper::NegI32 => "sal_neg_i32",
        WgslHelper::AddU32 => "sal_add_u32",
        WgslHelper::SubU32 => "sal_sub_u32",
        WgslHelper::MulU32 => "sal_mul_u32",
        WgslHelper::DivU32 => "sal_div_u32",
        WgslHelper::RemU32 => "sal_rem_u32",
        WgslHelper::DivF32 => "sal_div_f32",
        WgslHelper::I32ToU32 => "sal_i32_to_u32",
        WgslHelper::U32ToI32 => "sal_u32_to_i32",
        WgslHelper::F32ToI32 => "sal_f32_to_i32",
        WgslHelper::F32ToU32 => "sal_f32_to_u32",
        WgslHelper::CountI32 => "sal_count_i32",
        WgslHelper::CountU32 => "sal_count_u32",
        WgslHelper::IndexI32 => "sal_index_i32",
        WgslHelper::IndexU32 => "sal_index_u32",
        WgslHelper::RotlI32 => "sal_rotl_i32",
        WgslHelper::RotrI32 => "sal_rotr_i32",
        WgslHelper::RotlU32 => "sal_rotl_u32",
        WgslHelper::RotrU32 => "sal_rotr_u32",
    }
}

/// `true` for every helper that may set `sal_fault` (all but `sal_div_f32` and the rotates).
pub(super) const fn wgsl_helper_faults(h: WgslHelper) -> bool {
    !matches!(h, WgslHelper::DivF32 | WgslHelper::RotlI32 | WgslHelper::RotrI32 | WgslHelper::RotlU32 | WgslHelper::RotrU32)
}

/// Checked helper for arithmetic `op` on `scalar` (`None`: a plain WGSL operator).
pub(super) const fn wgsl_bin_helper(scalar: WgslScalar, op: BinOp) -> Option<WgslHelper> {
    match (scalar, op) {
        (WgslScalar::I32, BinOp::Add) => Some(WgslHelper::AddI32),
        (WgslScalar::I32, BinOp::Sub) => Some(WgslHelper::SubI32),
        (WgslScalar::I32, BinOp::Mul) => Some(WgslHelper::MulI32),
        (WgslScalar::I32, BinOp::Div) => Some(WgslHelper::DivI32),
        (WgslScalar::I32, BinOp::Rem) => Some(WgslHelper::RemI32),
        (WgslScalar::U32, BinOp::Add) => Some(WgslHelper::AddU32),
        (WgslScalar::U32, BinOp::Sub) => Some(WgslHelper::SubU32),
        (WgslScalar::U32, BinOp::Mul) => Some(WgslHelper::MulU32),
        (WgslScalar::U32, BinOp::Div) => Some(WgslHelper::DivU32),
        (WgslScalar::U32, BinOp::Rem) => Some(WgslHelper::RemU32),
        (WgslScalar::F32, BinOp::Div) => Some(WgslHelper::DivF32),
        _ => None,
    }
}

/// Checked conversion helper between two 32-bit scalars (`None`: a plain `T(x)` conversion).
pub(super) const fn wgsl_cast_helper(src: WgslScalar, dst: WgslScalar) -> Option<WgslHelper> {
    match (src, dst) {
        (WgslScalar::I32, WgslScalar::U32) => Some(WgslHelper::I32ToU32),
        (WgslScalar::U32, WgslScalar::I32) => Some(WgslHelper::U32ToI32),
        (WgslScalar::F32, WgslScalar::I32) => Some(WgslHelper::F32ToI32),
        (WgslScalar::F32, WgslScalar::U32) => Some(WgslHelper::F32ToU32),
        _ => None,
    }
}

/// The arithmetic helpers (`sal_add_i32` .. `sal_div_f32`) in `WgslHelper` order: one
/// `fn sal_*(..) { .. }` block each, closed by the block's only column-0 `}`.
const WGSL_ARITH: &str = include_str!("rt/wgsl_arith.wgsl");

/// The cast, shift / rotate count, index and rotate helpers, laid out like [`WGSL_ARITH`].
/// Counts are checked first, so the rotates see `0 <= n < 32`.
const WGSL_CONV: &str = include_str!("rt/wgsl_conv.wgsl");

/// The `fn {name}(` block of the first of `sources` defining it, re-joined with `\n` line ends
/// plus a trailing blank line. Lines come from [`str::lines`] (so `\r\n` sources and a missing
/// final newline extract identically), the block starts at a line beginning with `fn {name}(`
/// and ends at the first line that is exactly `}`: an indented `}` or one inside a comment
/// never cuts it short. `None` if no source defines `name` or its block never closes.
fn extract_wgsl_block(sources: &[&str], name: &str) -> Option<String> {
    let head = format!("fn {name}(");
    sources.iter().find_map(|src| {
        let mut lines = src.lines().skip_while(|line| !line.starts_with(&head));
        let mut block = format!("{}\n", lines.next()?);
        for line in lines {
            block.push_str(line);
            block.push('\n');
            if line == "}" {
                block.push('\n');
                return Some(block);
            }
        }
        None
    })
}

/// The WGSL source of `helper`: its `fn` block in [`WGSL_ARITH`] / [`WGSL_CONV`] plus a blank
/// line.
// @sace-calls wgsl_helper_name
// @sace-calls extract_wgsl_block
fn wgsl_helper_body(helper: WgslHelper) -> Option<String> {
    extract_wgsl_block(&[WGSL_ARITH, WGSL_CONV], wgsl_helper_name(helper))
}

/// Writes `var<private> sal_fault` (when `needs_fault` or any faulting helper is used) and
/// every helper in `used`. `sal_div_f32` and the rotates never fault.
///
/// # Errors
/// [`EmitError::Unsupported`] when a used helper is missing from the embedded WGSL runtime.
// @sace-calls write_wgsl_helpers
// @sace-calls wgsl_helper_body
pub(super) fn emit_wgsl_helpers(out: &mut String, used: &BTreeSet<WgslHelper>, needs_fault: bool) -> Result<(), EmitError> {
    write_wgsl_helpers(out, used, needs_fault, wgsl_helper_body)
}

// @sace-calls wgsl_helper_name
// @sace-calls wgsl_helper_faults
/// [`emit_wgsl_helpers`] over `body_of`: a used helper without a body fails closed instead of
/// being skipped (which would emit WGSL calling an undefined function).
fn write_wgsl_helpers(
    out: &mut String,
    used: &BTreeSet<WgslHelper>,
    needs_fault: bool,
    body_of: fn(WgslHelper) -> Option<String>,
) -> Result<(), EmitError> {
    if needs_fault || used.iter().any(|&h| wgsl_helper_faults(h)) {
        out.push_str("var<private> sal_fault: u32 = 0u;\n\n");
    }
    for &helper in used {
        let name = wgsl_helper_name(helper);
        let body = body_of(helper).ok_or_else(|| unsupported(TARGET, format!("runtime helper `{name}` is missing from the embedded WGSL runtime")))?;
        out.push_str(&body);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        WGSL_ARITH, WGSL_CONV, WgslHelper, emit_wgsl_helpers, extract_wgsl_block, wgsl_helper_body, wgsl_helper_name,
        write_wgsl_helpers,
    };
    use std::collections::BTreeSet;

    const ALL: [WgslHelper; 24] = [
        WgslHelper::AddI32, WgslHelper::SubI32, WgslHelper::MulI32, WgslHelper::DivI32, WgslHelper::RemI32,
        WgslHelper::NegI32, WgslHelper::AddU32, WgslHelper::SubU32, WgslHelper::MulU32, WgslHelper::DivU32,
        WgslHelper::RemU32, WgslHelper::DivF32, WgslHelper::I32ToU32, WgslHelper::U32ToI32, WgslHelper::F32ToI32,
        WgslHelper::F32ToU32, WgslHelper::CountI32, WgslHelper::CountU32, WgslHelper::IndexI32, WgslHelper::IndexU32,
        WgslHelper::RotlI32, WgslHelper::RotrI32, WgslHelper::RotlU32, WgslHelper::RotrU32,
    ];

    /// Each helper resolves to exactly its own `fn` block, and the blocks tile both blobs.
    #[test]
    fn wgsl_helper_sections_tile_the_blob() {
        let mut all = String::new();
        for h in ALL {
            let body = wgsl_helper_body(h).unwrap_or_default();
            assert!(body.starts_with(&format!("fn {}(", wgsl_helper_name(h))), "{h:?}");
            assert!(body.ends_with("\n}\n\n") && !body.contains("\nfn "), "{h:?}");
            all.push_str(&body);
        }
        assert_eq!(all, format!("{WGSL_ARITH}\n{WGSL_CONV}\n"));
    }

    // @sace-calls extract_wgsl_block
    // @sace-calls write_wgsl_helpers
    // @sace-calls emit_wgsl_helpers
    /// Neon P1-3: CRLF sources (and a missing final newline) extract the same `\n` blocks, only
    /// a column-0 `}` line closes a block, and a missing helper fails closed.
    #[test]
    fn wgsl_helper_extraction_is_line_based_and_fails_closed() {
        let crlf = [WGSL_ARITH.replace('\n', "\r\n"), WGSL_CONV.replace('\n', "\r\n")];
        let crlf_srcs = [crlf[0].as_str(), crlf[1].as_str()];
        for h in ALL {
            let lf = wgsl_helper_body(h);
            assert!(lf.as_ref().is_some_and(|b| !b.contains('\r')), "{h:?}");
            assert_eq!(extract_wgsl_block(&crlf_srcs, wgsl_helper_name(h)), lf, "{h:?}");
        }
        let src = "fn sal_x(a: i32) -> i32 {\r\n  // }\r\n  if a < 0 {\r\n  }\r\n  return a;\r\n}";
        let want = "fn sal_x(a: i32) -> i32 {\n  // }\n  if a < 0 {\n  }\n  return a;\n}\n\n";
        assert_eq!(extract_wgsl_block(&[src], "sal_x").as_deref(), Some(want));
        assert_eq!(extract_wgsl_block(&[src], "sal_missing"), None);
        assert_eq!(extract_wgsl_block(&["fn sal_x() {\n  return;\n"], "sal_x"), None);
        let mut out = String::new();
        assert!(write_wgsl_helpers(&mut out, &BTreeSet::from([WgslHelper::AddI32]), false, |_| None).is_err());
        assert!(emit_wgsl_helpers(&mut String::new(), &BTreeSet::from(ALL), true).is_ok());
    }
}

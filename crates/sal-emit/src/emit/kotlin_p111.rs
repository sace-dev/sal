//! Phase 1.1.1 / 1.1.2 Kotlin lowering. Bitwise operators run on the `Long` widening of the
//! operand (sign-extended for signed types, zero-extended for unsigned ones) and truncate back
//! with `toByte()` / `toUInt()` / ..., which is exact two's complement for every width; shift
//! and rotate counts trap outside `0..bits`. Arrays are `Array<T>` with bounds-checked indices
//! (`salIdx`), and `Slice<T>` views are the `List<T>` view of `Array.asList()` / `subList`.

#![forbid(unsafe_code)]

use super::kotlin_expr::{expr, kt_to_method, owned};
use super::kotlin_stmt::FnCx;
use super::{TARGET, kt_type};
use crate::emit::mir_common::mir_place_path;
use crate::emit::p112_views::render_view;
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirExpr, MirType, ViewOp};
use sal_core::ast::BinOp;

/// The `(element, length)` of an array type.
pub fn array_parts(ty: &MirType) -> Result<(&MirType, usize), EmitError> {
    match ty {
        MirType::Array(elem, len) => Ok((elem, *len)),
        other => Err(unsupported(TARGET, format!("array operation on `{other:?}`"))),
    }
}

/// `&` `|` `^` `<<` `>>` of node `e` on its integer type (a certified shift count is unchecked).
// @sace-calls kt_to_method
// @sace-calls direct_shift
pub fn bitwise(e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let MirType::Int(w) = &e.ty else {
        return Err(unsupported(TARGET, format!("bitwise `{op}` on `{:?}`", e.ty)));
    };
    let (a, b, bits) = (expr(lhs, cx)?, expr(rhs, cx)?, w.bit_width());
    if let Some(direct) = super::kotlin_proved::direct_shift(e, op, *w, (&a, &b), cx) {
        return Ok(direct);
    }
    let wide = match op {
        BinOp::BitAnd => format!("(({a}).toLong() and ({b}).toLong())"),
        BinOp::BitOr => format!("(({a}).toLong() or ({b}).toLong())"),
        BinOp::BitXor => format!("(({a}).toLong() xor ({b}).toLong())"),
        BinOp::Shl => format!("salShl(({a}).toLong(), ({b}).toLong(), {bits})"),
        BinOp::Shr => format!("salShr(({a}).toLong(), ({b}).toLong(), {bits}, {})", w.is_signed()),
        _ => return Err(unsupported(TARGET, format!("bitwise `{op}`"))),
    };
    Ok(format!("{wide}.{}()", kt_to_method(*w)))
}

/// Kotlin widens narrow operands: strip sign extension and discount padding.
pub fn kt_pop_count(op: sal_mir::mir::BitCount, value: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    use sal_mir::mir::BitCount;
    let MirType::Int(w) = value.ty else {
        return Err(unsupported(TARGET, format!("bit count of `{:?}`", value.ty)));
    };
    let v = expr(value, cx)?;
    let bits = w.bit_width();
    let u = if bits == 64 { format!("({v}).toLong()") } else { format!("(({v}).toLong() and 0x{:X}L)", (1_u64 << bits) - 1) };
    Ok(match op {
        BitCount::Ones => format!("{u}.countOneBits().toLong()"),
        BitCount::Leading => format!("({u}.countLeadingZeroBits() - {}).toLong()", 64 - bits),
        BitCount::Trailing => format!("{u}.countTrailingZeroBits().coerceAtMost({bits}).toLong()"),
    })
}

/// `rotateLeft` / `rotateRight` of node `e` (the count traps outside `0..bits` unless certified).
// @sace-calls direct_rotate
pub fn rotate(e: &MirExpr, left: bool, value: &MirExpr, count: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let MirType::Int(w) = value.ty else {
        return Err(unsupported(TARGET, format!("rotate of `{:?}`", value.ty)));
    };
    let (v, n) = (expr(value, cx)?, expr(count, cx)?);
    Ok(super::kotlin_proved::direct_rotate(e, left, w, (&v, &n), cx)
        .unwrap_or_else(|| format!("salRot(({v}).toLong(), ({n}).toLong(), {}, {left}).{}()", w.bit_width(), kt_to_method(w))))
}

/// `[e0, e1, ...]` as a fresh `arrayOf<T>` (aggregate elements are copied in).
// @sace-calls array_parts
pub fn array_lit(items: &[MirExpr], ty: &MirType, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let (elem, len) = array_parts(ty)?;
    if len != items.len() {
        return Err(unsupported(TARGET, "array literal length mismatch"));
    }
    let mut vals = Vec::with_capacity(items.len());
    for item in items {
        vals.push(owned(item, cx)?);
    }
    Ok(format!("arrayOf<{}>({})", kt_type(elem)?, vals.join(", ")))
}

/// The element slot `array[index]` of node `e` (an element reference for aggregates), bounds
/// checked unless its `ArrayBounds` site is certified.
// @sace-calls array_parts
// @sace-calls direct_index
pub fn array_get(e: &MirExpr, array: &MirExpr, index: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let (_, len) = array_parts(&array.ty)?;
    let idx = expr(index, cx)?;
    let slot = super::kotlin_proved::direct_index(e, &idx, cx).unwrap_or_else(|| format!("salIdx(({idx}).toLong(), {len})"));
    Ok(format!("({})[{slot}]", expr(array, cx)?))
}

/// A `Slice<T>` view operation (bounds checked by the `salSubSlice` / `salSliceGet` helpers);
/// `asSlice` over a temporary array fails closed like on every other target.
// @sace-calls mir_place_path
// @sace-calls render_view
pub fn view(op: ViewOp, args: &[MirExpr], cx: &FnCx<'_>) -> Result<String, EmitError> {
    if op == ViewOp::AsSlice && args.first().and_then(mir_place_path).is_none() {
        return Err(unsupported(TARGET, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"));
    }
    let ops = args.iter().map(|a| expr(a, cx)).collect::<Result<Vec<String>, EmitError>>()?;
    render_view(TARGET, op, &ops, "", 0)
        .ok_or_else(|| unsupported(TARGET, format!("view `{op:?}`: StrSlice views need the SAL heap runtime")))
}

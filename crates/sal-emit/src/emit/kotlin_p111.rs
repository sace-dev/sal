//! Phase 1.1.1 / 1.1.2 Kotlin lowering. Bitwise operators run on the `Long` widening of the
//! operand (sign-extended for signed types, zero-extended for unsigned ones) and truncate back
//! with `toByte()` / `toUInt()` / ..., which is exact two's complement for every width; shift
//! and rotate counts trap outside `0..bits`. Arrays are `Array<T>` with bounds-checked indices
//! (`salIdx`), and `Slice<T>` views are the `List<T>` view of `Array.asList()` / `subList`.

#![forbid(unsafe_code)]

use super::kotlin_expr::{expr, kt_to_method, owned};
use super::kotlin_stmt::FnCx;
use super::{TARGET, kt_type};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirExpr, MirExprKind, MirType, ViewOp};
use sal_core::ast::BinOp;

/// Runtime helpers appended to the checked-arithmetic runtime.
pub const KT_P111_RT: &str = "\
private fun salCount(n: Long, bits: Int): Int {
    if (n < 0L || n >= bits.toLong()) throw ArithmeticException(\"SAL shift count out of range\")
    return n.toInt()
}
private fun salShl(a: Long, n: Long, bits: Int): Long = a shl salCount(n, bits)
private fun salShr(a: Long, n: Long, bits: Int, signed: Boolean): Long {
    val c = salCount(n, bits)
    return if (signed) a shr c else a ushr c
}
private fun salRot(a: Long, n: Long, bits: Int, left: Boolean): Long {
    val c = salCount(n, bits)
    val u = if (bits == 64) a else a and ((1L shl bits) - 1L)
    val back = (bits - c) % bits
    return if (left) (u shl c) or (u ushr back) else (u ushr c) or (u shl back)
}
private fun salIdx(i: Long, n: Int): Int {
    if (i < 0L || i >= n.toLong()) throw IndexOutOfBoundsException(\"SAL array index out of bounds\")
    return i.toInt()
}

";

/// The `(element, length)` of an array type.
pub fn array_parts(ty: &MirType) -> Result<(&MirType, usize), EmitError> {
    match ty {
        MirType::Array(elem, len) => Ok((elem, *len)),
        other => Err(unsupported(TARGET, format!("array operation on `{other:?}`"))),
    }
}

/// `&` `|` `^` `<<` `>>` on the integer type `ty`.
// @sace-calls kt_to_method
pub fn bitwise(op: BinOp, lhs: &MirExpr, rhs: &MirExpr, ty: &MirType, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let MirType::Int(w) = ty else {
        return Err(unsupported(TARGET, format!("bitwise `{op}` on `{ty:?}`")));
    };
    let (a, b, bits) = (expr(lhs, cx)?, expr(rhs, cx)?, w.bit_width());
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

/// `rotateLeft` / `rotateRight` (the count traps outside `0..bits`).
pub fn rotate(left: bool, value: &MirExpr, count: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let MirType::Int(w) = value.ty else {
        return Err(unsupported(TARGET, format!("rotate of `{:?}`", value.ty)));
    };
    let (v, n) = (expr(value, cx)?, expr(count, cx)?);
    Ok(format!("salRot(({v}).toLong(), ({n}).toLong(), {}, {left}).{}()", w.bit_width(), kt_to_method(w)))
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

/// The bounds-checked element slot `array[index]` (an element reference for aggregates).
// @sace-calls array_parts
pub fn array_get(array: &MirExpr, index: &MirExpr, cx: &FnCx<'_>) -> Result<String, EmitError> {
    let (_, len) = array_parts(&array.ty)?;
    Ok(format!("({})[salIdx(({}).toLong(), {len})]", expr(array, cx)?, expr(index, cx)?))
}

/// `true` for a local or a field path of one (`x`, `x.a.b`): the only operands `asSlice` borrows.
fn is_var_path(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) => true,
        MirExprKind::Field { base, .. } => is_var_path(base),
        _ => false,
    }
}

/// A `Slice<T>` view operation (bounds checked by the `salSubSlice` / `salSliceGet` helpers);
/// `asSlice` over a temporary array fails closed like on every other target.
// @sace-calls is_var_path
pub fn view(op: ViewOp, args: &[MirExpr], cx: &FnCx<'_>) -> Result<String, EmitError> {
    if op == ViewOp::AsSlice && !args.first().is_some_and(is_var_path) {
        return Err(unsupported(TARGET, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"));
    }
    let ops = args.iter().map(|a| expr(a, cx)).collect::<Result<Vec<String>, EmitError>>()?;
    Ok(match (op, ops.as_slice()) {
        (ViewOp::AsSlice, [a]) => format!("({a}).asList()"),
        (ViewOp::SubSlice, [s, lo, hi]) => format!("salSubSlice({s}, ({lo}).toLong(), ({hi}).toLong())"),
        (ViewOp::SliceGet, [s, i]) => format!("salSliceGet({s}, ({i}).toLong())"),
        (ViewOp::SliceLength, [s]) => format!("({s}).size.toLong()"),
        _ => return Err(unsupported(TARGET, format!("view `{op:?}`: StrSlice views need the SAL heap runtime"))),
    })
}

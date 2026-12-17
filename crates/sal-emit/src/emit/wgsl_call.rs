//! WGSL calls, constructors, and indexing over `SAL-MIR`: user calls (an `edit` place is
//! passed as `&var` / a forwarded `ptr<function, T>`; a field place goes through a
//! whole-variable wrapper, see `wgsl_edit`), record constructors (a wrapper keeps source
//! argument order when it differs from field order), bounds-checked `arrayGet` / `arraySet`
//! through `sal_index_*`, and `rotateLeft` / `rotateRight` with checked counts.

use super::wgsl_edit::{edit_wrapper, record_wrapper, wgsl_ident};
use super::wgsl_expr::{WgslFn, WgslSeqOperand, wgsl_capture, wgsl_is_literal, wgsl_emit_expr, wgsl_emit_operands, wgsl_flush, wgsl_local, wgsl_place_ref, wgsl_sequence, wgsl_use_helper};
use super::wgsl_proofs::{wgsl_count, wgsl_unchecked_index};
use super::wgsl_rt::{WgslHelper, WgslScalar, wgsl_scalar};
use super::TARGET;
use super::glsl_syntax::{GpuLang, glsl_ident};
use crate::emit::{EmitError, unsupported};
use crate::emit::float_math::{FloatLang, render_float_math};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// `callee(args)`: values sequenced left to right, `edit` places by pointer.
// @sace-calls wgsl_local
// @sace-calls wgsl_is_literal
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_sequence
// @sace-calls edit_wrapper
// @sace-calls wgsl_fn_ident
// @sace-calls glsl_ident
// @sace-calls fn_ident
pub(super) fn wgsl_emit_call(f: &mut WgslFn<'_, '_>, callee: &str, args: &[MirArg]) -> Result<String, EmitError> {
    let mir = f.mir;
    let target_fn = mir.functions.iter().find(|g| g.name == callee).ok_or_else(|| unsupported(TARGET, format!("call to `{callee}`")))?;
    let mut rendered = Vec::with_capacity(args.len());
    let mut fields: Vec<(usize, String, String)> = Vec::new();
    let mut ops = Vec::with_capacity(args.len());
    for (idx, arg) in args.iter().enumerate() {
        match arg {
            // GLSL `inout` takes any lvalue (copy-in / copy-out), field paths included.
            MirArg::Place(p) if f.module.lang == GpuLang::Glsl => {
                let path = p.fields.iter().fold(String::new(), |mut acc, x| {
                    acc.push('.');
                    acc.push_str(&glsl_ident(x));
                    acc
                });
                rendered.push(format!("{}{path}", wgsl_local(f, &p.local)));
                ops.push(WgslSeqOperand { ty: Some(p.ty.clone()), pos: f.setup.len(), had_call: false, had_user_call: false, is_literal: false, is_edit: true });
            }
            MirArg::Place(p) => {
                let path: String = p.fields.iter().map(|x| format!(".{}", wgsl_ident(x))).collect();
                // Disjoint fields of one root share a single pointer (see `edit_wrapper`).
                let shared = !path.is_empty() && fields.iter().any(|field| field.1 == p.local);
                if !path.is_empty() {
                    fields.push((idx, p.local.clone(), path));
                }
                if shared {
                    continue;
                }
                let name = wgsl_local(f, &p.local);
                rendered.push(if f.ptr_params.contains(p.local.as_str()) { name } else { format!("&{name}") });
                ops.push(WgslSeqOperand { ty: Some(p.ty.clone()), pos: f.setup.len(), had_call: false, had_user_call: false, is_literal: false, is_edit: true });
            }
            MirArg::Value(v) => {
                let (calls, user_calls) = (f.calls, f.user_calls);
                rendered.push(wgsl_emit_expr(f, v)?);
                let is_literal = wgsl_is_literal(v);
                ops.push(WgslSeqOperand { ty: Some(v.ty.clone()), pos: f.setup.len(), had_call: f.calls > calls, had_user_call: f.user_calls > user_calls, is_literal, is_edit: false });
            }
        }
    }
    wgsl_sequence(f, &mut rendered, &ops)?;
    let target = if fields.is_empty() { f.module.lang.fn_ident(callee) } else { edit_wrapper(f, target_fn, &fields)? };
    f.user_calls += 1;
    f.calls += 1;
    if f.module.faulting.contains(callee) {
        f.fault_calls += 1;
        f.may_fault = true;
    }
    Ok(format!("{target}({})", rendered.join(", ")))
}

/// `Record(values)` in field order, or through a wrapper taking source argument order.
// @sace-calls wgsl_emit_operands
// @sace-calls record_wrapper
// @sace-calls fn_ident
pub(super) fn wgsl_emit_record(f: &mut WgslFn<'_, '_>, name: &str, fields: &[(String, MirExpr)]) -> Result<String, EmitError> {
    let mir = f.mir;
    let record = mir.records.get(name).ok_or_else(|| unsupported(TARGET, format!("unknown record `{name}`")))?;
    let order = fields
        .iter()
        .map(|(field, _)| record.fields.iter().position(|d| d.name == *field).ok_or_else(|| unsupported(TARGET, format!("unknown field `{field}` on `{name}`"))))
        .collect::<Result<Vec<usize>, EmitError>>()?;
    if order.len() != record.fields.len() {
        return Err(unsupported(TARGET, format!("record `{name}` field count mismatch")));
    }
    let values = wgsl_emit_operands(f, &fields.iter().map(|(_, v)| v).collect::<Vec<_>>())?;
    let target = if order.iter().copied().eq(0..order.len()) { f.module.lang.fn_ident(name) } else { record_wrapper(f, record, order)? };
    Ok(format!("{target}({})", values.join(", ")))
}

/// Emits `index` and returns `(slot, constant)`: an in-range constant is used directly, a
/// certified (`proved`) index is converted to `u32` unchecked, any other index goes through
/// `sal_index_*` against the array length.
// @sace-calls wgsl_emit_operands
// @sace-calls wgsl_use_helper
// @sace-calls wgsl_scalar
// @sace-calls wgsl_unchecked_index
fn wgsl_array_slot(f: &mut WgslFn<'_, '_>, index: &MirExpr, size: usize, proved: bool) -> Result<(String, bool), EmitError> {
    let raw = wgsl_emit_operands(f, &[index])?.pop().unwrap_or_default();
    let len = i128::try_from(size).unwrap_or(i128::MAX);
    if matches!(index.kind, MirExprKind::Int(i) if (0..len).contains(&i)) {
        return Ok((raw, true));
    }
    if let Some(slot) = wgsl_unchecked_index(&index.ty, &raw).filter(|_| proved) {
        return Ok((slot, false));
    }
    let helper = match wgsl_scalar(&index.ty) {
        Some(WgslScalar::U32) => WgslHelper::IndexU32,
        Some(WgslScalar::I32) => WgslHelper::IndexI32,
        _ => return Err(unsupported(TARGET, "array index that is not `Int32` / `UInt32` (WGSL integers are 32-bit)")),
    };
    Ok((wgsl_use_helper(f, helper, &format!("{raw}, {size}u")), false))
}

/// `(a[slot])`; the array is captured first when the index runs setup or a user call.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_array_slot
// @sace-calls wgsl_capture
pub(super) fn wgsl_array_get(f: &mut WgslFn<'_, '_>, array: &MirExpr, index: &MirExpr, proved: bool) -> Result<String, EmitError> {
    let MirType::Array(_, size) = &array.ty else { return Err(unsupported(TARGET, "array access on non-Array")) };
    let mut base = wgsl_emit_expr(f, array)?;
    let (position, user_calls) = (f.setup.len(), f.user_calls);
    let (slot, _) = wgsl_array_slot(f, index, *size, proved)?;
    if position < f.setup.len() || f.user_calls > user_calls {
        wgsl_capture(f, &mut base, Some(&array.ty), position)?;
    }
    Ok(format!("({base}[{slot}])"))
}

/// `a[slot] = value;`: index, then bounds check, then value, so the check runs before the
/// value's effects.
// @sace-calls wgsl_place_ref
// @sace-calls wgsl_array_slot
// @sace-calls wgsl_capture
// @sace-calls wgsl_emit_operands
// @sace-calls wgsl_flush
pub(super) fn wgsl_array_set(out: &mut String, pad: &str, f: &mut WgslFn<'_, '_>, (place, index, value): (&MirPlace, &MirExpr, &MirExpr), proved: bool) -> Result<(), EmitError> {
    let MirType::Array(_, size) = &place.ty else { return Err(unsupported(TARGET, "`arraySet` on non-Array")) };
    let base = wgsl_place_ref(f, place);
    let (mut slot, constant) = wgsl_array_slot(f, index, *size, proved)?;
    if !constant {
        let at = f.setup.len();
        wgsl_capture(f, &mut slot, Some(&MirType::Int(IntWidth::UInt32)), at)?;
    }
    let value = wgsl_emit_operands(f, &[value])?.pop().unwrap_or_default();
    wgsl_flush(f, out, pad);
    let _ = writeln!(out, "{pad}{base}[{slot}] = {value};");
    Ok(())
}

/// `bit count` of a 32-bit operand through `countOneBits`, as `i32`.
// @sace-calls wgsl_emit_operands
pub(super) fn wgsl_pop_count(f: &mut WgslFn<'_, '_>, op: sal_mir::mir::BitCount, value: &MirExpr) -> Result<String, EmitError> {
    use sal_mir::mir::BitCount;
    let builtin = match op {
        BitCount::Ones => "countOneBits",
        BitCount::Leading => "countLeadingZeros",
        BitCount::Trailing => "countTrailingZeros",
    };
    let [v] = <[String; 1]>::try_from(wgsl_emit_operands(f, &[value])?).map_err(|_| unsupported(TARGET, "bit count operand"))?;
    match value.ty.int_width().map(IntWidth::bit_width) {
        Some(32) => Ok(format!("i32({builtin}(u32({v})))")),
        _ => Err(unsupported(TARGET, "bit count on a non-32-bit integer")),
    }
}

/// `sal_rot{l,r}_{i32,u32}(value, sal_count_*(count))` (a certified count skips `sal_count_*`).
// @sace-calls wgsl_emit_operands
// @sace-calls wgsl_use_helper
// @sace-calls wgsl_scalar
// @sace-calls wgsl_count
pub(super) fn wgsl_rotate(f: &mut WgslFn<'_, '_>, left: bool, value: &MirExpr, count: &MirExpr, proved: bool) -> Result<String, EmitError> {
    let [v, c] = <[String; 2]>::try_from(wgsl_emit_operands(f, &[value, count])?).map_err(|_| unsupported(TARGET, "rotate operands"))?;
    let c = wgsl_count(f, &count.ty, &c, proved);
    let helper = match (left, wgsl_scalar(&value.ty)) {
        (true, Some(WgslScalar::U32)) => WgslHelper::RotlU32,
        (false, Some(WgslScalar::U32)) => WgslHelper::RotrU32,
        (true, Some(WgslScalar::I32)) => WgslHelper::RotlI32,
        (false, Some(WgslScalar::I32)) => WgslHelper::RotrI32,
        _ => return Err(unsupported(TARGET, "rotate on a non-32-bit integer")),
    };
    Ok(wgsl_use_helper(f, helper, &format!("{v}, {c}")))
}

/// A float intrinsic as its WGSL builtin; a `gpuSample*` read also declares the texture bindings.
// @sace-calls wgsl_emit_operands
// @sace-calls render_float_math
pub(super) fn wgsl_float_math(f: &mut WgslFn<'_, '_>, op: sal_mir::mir::FloatOp, args: &[MirExpr], ty: &MirType) -> Result<String, EmitError> {
    let values = wgsl_emit_operands(f, &args.iter().collect::<Vec<_>>())?;
    f.module.uses_tex |= op.is_gpu_sample();
    let lang = if f.module.lang == GpuLang::Glsl { FloatLang::Glsl } else { FloatLang::Wgsl };
    render_float_math(lang, TARGET, op, *ty == MirType::Float32, &values)
}

//! Exact base-10 `Decimal128` WebAssembly 1.0 lowering via `"env"` host imports (derived from
//! [`sal_mir::rt_manifest`]), arithmetic error trap checks, and counted-loop frame-scoped
//! handle cleanup driven by [`crate::plan::walk_decimal_slots`].

use super::encode::{FuncType, ValType};
use super::layout::RetShape;
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_checked_wasm_int_cast};
use super::WasmError;
use crate::plan::{DecimalBinOp, DecimalCmp, WalkStep, decimal_binop_plan, walk_decimal_slots};
use sal_core::ast::BinOp;
use sal_core::numeric::{Decimal128, IntWidth};
use sal_mir::mir::{MirDecFrame, MirType};
use sal_mir::rt_manifest::{RtTy, rt_symbol};

const DEC_SPLIT_BASE: i128 = 1_000_000_000_000_000_000;

/// `Decimal128` runtime builtins a WebAssembly 1.0 build imports from `"env"`.
const DEC_BUILTINS: [&str; 9] = [
    "sal_rt_dec_from_int", "sal_rt_dec_from_scaled", "sal_rt_dec_add", "sal_rt_dec_sub", "sal_rt_dec_mul",
    "sal_rt_dec_eq", "sal_rt_dec_lt", "sal_rt_dec_mantissa", "sal_rt_dec_scale",
];

/// `true` for the `sal_rt_*` builtins WebAssembly 1.0 builds import (the `Decimal128` set).
pub fn is_wasm_dec_symbol(symbol: &str) -> bool {
    DEC_BUILTINS.contains(&symbol)
}

const fn wasm_rt_ty(ty: RtTy) -> Option<ValType> {
    match ty {
        RtTy::I64 => Some(ValType::I64),
        RtTy::F64 => Some(ValType::F64),
        RtTy::Ptr | RtTy::Void => None,
    }
}

// @sace-calls rt_symbol
// @sace-calls wasm_rt_ty
/// WebAssembly `"env"` import signature of a supported `sal_rt_*` symbol, derived directly from
/// [`sal_mir::rt_manifest`] (pointer-taking symbols fail closed and return `None`).
pub fn rt_import_signature(name: &str) -> Option<FuncType> {
    if !name.starts_with("sal_rt_dec_") && !matches!(name, "sal_rt_has_arith_error" | "sal_rt_live_allocations") {
        return None;
    }
    let spec = rt_symbol(name)?;
    let params = spec.params.iter().map(|&t| wasm_rt_ty(t)).collect::<Option<Vec<_>>>()?;
    let results = vec![wasm_rt_ty(spec.ret)?];
    Some(FuncType { params, results })
}

pub fn emit_check_arith_error(emitter: &mut WasmEmitter<'_>) {
    emitter.call_rt("sal_rt_has_arith_error");
    emitter.code.i64_const(0);
    emitter.code.op(0x52);
    emitter.code.if_void();
    emitter.emit_trap_cleanup();
    emitter.code.end();
}

pub fn emit_dec_from_i128(emitter: &mut WasmEmitter<'_>, mantissa: i128, scale: u8) {
    if let Ok(m64) = i64::try_from(mantissa) {
        emitter.code.i64_const(m64);
        if scale == 0 {
            emitter.call_rt("sal_rt_dec_from_int");
        } else {
            emitter.code.i64_const(i64::from(scale));
            emitter.call_rt("sal_rt_dec_from_scaled");
        }
        emit_check_arith_error(emitter);
        return;
    }
    let (hi, lo) = ((mantissa / DEC_SPLIT_BASE) as i64, (mantissa % DEC_SPLIT_BASE) as i64);
    emitter.code.i64_const(hi);
    emitter.call_rt("sal_rt_dec_from_int");
    emit_check_arith_error(emitter);
    emitter.code.i64_const(DEC_SPLIT_BASE as i64);
    emitter.code.i64_const(i64::from(scale));
    emitter.call_rt("sal_rt_dec_from_scaled");
    emit_check_arith_error(emitter);
    emitter.call_rt("sal_rt_dec_mul");
    emit_check_arith_error(emitter);
    if lo != 0 {
        emitter.code.i64_const(lo);
        emitter.code.i64_const(i64::from(scale));
        emitter.call_rt("sal_rt_dec_from_scaled");
        emit_check_arith_error(emitter);
        emitter.call_rt("sal_rt_dec_add");
        emit_check_arith_error(emitter);
    }
}

/// Materializes the exact base-10 literal `raw` (an out-of-range literal traps at runtime).
pub fn emit_dec_lit(emitter: &mut WasmEmitter<'_>, raw: &str) {
    if let Ok(dec) = Decimal128::parse_str(raw) {
        emit_dec_from_i128(emitter, dec.mantissa(), dec.scale());
    } else {
        emitter.code.i64_const(0);
        emitter.code.i64_const(29);
        emitter.call_rt("sal_rt_dec_from_scaled");
        emit_check_arith_error(emitter);
    }
}

pub fn emit_dec_neg(emitter: &mut WasmEmitter<'_>) {
    emitter.call_rt("sal_rt_dec_neg");
    emit_check_arith_error(emitter);
}

// @sace-calls decimal_binop_plan
pub fn emit_dec_binop(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
) -> Result<WasmScalar, &'static str> {
    match decimal_binop_plan(op) {
        Some(DecimalBinOp::Arith(sym)) => {
            emitter.call_rt(sym);
            emit_check_arith_error(emitter);
            Ok(WasmScalar::Decimal)
        }
        Some(DecimalBinOp::DirectBool(sym)) => {
            emitter.call_rt(sym);
            Ok(WasmScalar::Bool)
        }
        Some(DecimalBinOp::NotEq) => {
            emitter.call_rt("sal_rt_dec_eq");
            emitter.code.op(0x50);
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        Some(DecimalBinOp::Cmp(cmp)) => {
            emitter.call_rt("sal_rt_dec_cmp");
            let (rhs, opcode) = match cmp {
                DecimalCmp::Le => (0, 0x57), // i64.le_s
                DecimalCmp::Gt => (1, 0x51), // i64.eq
                DecimalCmp::Ge => (0, 0x59), // i64.ge_s
            };
            emitter.code.i64_const(rhs);
            emitter.code.op(opcode);
            emitter.code.op(0xAD);
            Ok(WasmScalar::Bool)
        }
        None => Err("operator is unsupported on exact Decimal in WebAssembly 1.0"),
    }
}

pub fn emit_dec_cast(emitter: &mut WasmEmitter<'_>, src: WasmScalar, dst: WasmScalar) {
    match (src, dst) {
        (WasmScalar::Int(IntWidth::UInt64), WasmScalar::Decimal) => {
            emitter.call_rt("sal_rt_dec_from_u64");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Int(sw), WasmScalar::Decimal) => {
            if sw.bit_width() <= 32 {
                emitter.code.op(if sw.is_signed() { 0xAC } else { 0xAD });
            }
            emitter.call_rt("sal_rt_dec_from_int");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Decimal, WasmScalar::Int(dw)) => {
            let (sym, src_w) = if dw.is_signed() {
                ("sal_rt_dec_to_int", IntWidth::Int64)
            } else {
                ("sal_rt_dec_to_u64", IntWidth::UInt64)
            };
            emitter.call_rt(sym);
            emit_check_arith_error(emitter);
            emit_checked_wasm_int_cast(emitter, src_w, dw, false);
        }
        (WasmScalar::F32 | WasmScalar::F64, WasmScalar::Decimal) => {
            if src == WasmScalar::F32 { emitter.code.op(0xBB); }
            emitter.call_rt("sal_rt_dec_from_f64");
            emit_check_arith_error(emitter);
        }
        (WasmScalar::Decimal, WasmScalar::F32 | WasmScalar::F64) => {
            emitter.call_rt("sal_rt_dec_to_f64");
            if dst == WasmScalar::F32 { emitter.code.op(0xB6); }
        }
        (WasmScalar::Decimal, WasmScalar::Bool) => {
            emit_dec_from_i128(emitter, 0, 0);
            emitter.call_rt("sal_rt_dec_eq");
            emitter.code.op(0x50);
            emitter.code.op(0xAD);
        }
        _ => {}
    }
}

// @sace-calls walk_decimal_slots
// @sace-calls wasm_tag_bytes
// @sace-calls push_mem_addr
/// Marks every `Decimal128` handle stored in the value of type `ty` at `loc` as surviving,
/// using a counted loop for arrays (O(1) bytecode size).
fn emit_keep_decimals(emitter: &mut WasmEmitter<'_>, ty: &MirType, loc: &MemLoc) {
    fn emit_steps(emitter: &mut WasmEmitter<'_>, loc: &MemLoc, steps: &[WalkStep]) {
        for step in steps {
            match step {
                WalkStep::Slot { offset } => {
                    let off = emitter.push_loc_base(loc, *offset);
                    emitter.code.load_val(ValType::I64, off);
                    emitter.call_rt("sal_rt_dec_keep");
                    emitter.code.drop_();
                }
                WalkStep::Choice { offset, tag_ty, arms } => {
                    let off = emitter.push_loc_base(loc, *offset);
                    let tag_bytes = emitter.wasm_tag_bytes(tag_ty);
                    emitter.code.wasm_load_mem(ValType::I64, tag_bytes, off);
                    let tag = emitter.fresh_local(ValType::I64);
                    emitter.code.local_set(tag);
                    for (vtag, body) in arms {
                        emitter.code.local_get(tag);
                        emitter.code.i64_const(*vtag);
                        emitter.code.op(0x51);
                        emitter.code.if_void();
                        emit_steps(emitter, loc, body);
                        emitter.code.end();
                    }
                }
                WalkStep::Array { offset, len, stride, elem } => {
                    let bytes = stride.saturating_mul(u32::try_from(*len).unwrap_or(u32::MAX));
                    let (at, end) = (emitter.fresh_local(ValType::I32), emitter.fresh_local(ValType::I32));
                    let start_loc = loc.add_offset(*offset);
                    emitter.push_mem_addr(&start_loc);
                    emitter.code.local_set(at);
                    emitter.code.local_get(at);
                    emitter.code.i32_const(bytes.cast_signed());
                    emitter.code.op(0x6A);
                    emitter.code.local_set(end);
                    emitter.code.block_void();
                    emitter.code.loop_void();
                    emitter.code.local_get(at);
                    emitter.code.local_get(end);
                    emitter.code.op(0x4F); // i32.ge_u
                    emitter.code.br_if(1);
                    emit_steps(emitter, &MemLoc::PtrLocal { idx: at, offset: 0 }, elem);
                    emitter.code.local_get(at);
                    emitter.code.i32_const(stride.cast_signed());
                    emitter.code.op(0x6A);
                    emitter.code.local_set(at);
                    emitter.code.br(0);
                    emitter.code.end();
                    emitter.code.end();
                }
            }
        }
    }
    let steps = walk_decimal_slots(emitter.mir, ty);
    emit_steps(emitter, loc, &steps);
}

// @sace-calls emit_keep_decimals
/// Releases this frame's `Decimal128` handles on exit, keeping `edit` parameter decimals, a
/// written `sret` result, and (for `KeepReturn`) the returned handle in `keep_ret_local`.
pub fn emit_dec_frame_release(
    emitter: &mut WasmEmitter<'_>,
    keep_ret_local: Option<u32>,
    has_value: bool,
) -> Result<(), WasmError> {
    let Some(mark) = emitter.dec_mark else { return Ok(()); };
    let f = emitter.f;
    if has_value
        && emitter.ret == RetShape::Sret
        && let Some(sret_idx) = emitter.sret_local
    {
        emit_keep_decimals(emitter, &f.ret, &MemLoc::PtrLocal { idx: sret_idx, offset: 0 });
    }
    for name in &f.keep_decimals {
        let (ty, loc) = match emitter.locals.get(name).cloned() {
            Some(Binding::EditScalar { addr_local, .. }) => (MirType::Decimal, MemLoc::PtrLocal { idx: addr_local, offset: 0 }),
            Some(Binding::Mem { ty, loc }) => (ty, loc),
            _ => continue,
        };
        emit_keep_decimals(emitter, &ty, &loc);
    }
    emitter.code.local_get(mark);
    match keep_ret_local {
        Some(ret_idx) if f.dec_frame == MirDecFrame::KeepReturn => emitter.code.local_get(ret_idx),
        _ => emitter.code.i64_const(-1),
    }
    emitter.call_rt("sal_rt_dec_release_from");
    emitter.code.drop_();
    Ok(())
}

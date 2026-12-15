//! Exact-width integer (`Int8`..`UInt64`), `Float32`/`Float64`, `Decimal128`,
//! and checked cast WebAssembly 1.0 helpers.

use super::checked::trap_if_top;
use super::decimal::emit_dec_cast;
use super::encode::{CodeBuf, ValType};
use super::lower::WasmEmitter;
use sal_mir::mir::{MirType, ScalarRepr};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WasmScalar {
    Int(IntWidth),
    Bool,
    F32,
    F64,
    Decimal,
}

/// WebAssembly scalar class of a `SAL-MIR` type (`Unit` is an `i64` zero); `None` for aggregates
/// and heap-runtime types.
pub const fn scalar_of(ty: &MirType) -> Option<WasmScalar> {
    match ty {
        MirType::Int(w) if w.bit_width() <= 64 => Some(WasmScalar::Int(*w)),
        MirType::Unit => Some(WasmScalar::Int(IntWidth::Int64)),
        MirType::Bool => Some(WasmScalar::Bool),
        MirType::Float32 => Some(WasmScalar::F32),
        MirType::Float64 => Some(WasmScalar::F64),
        MirType::Decimal => Some(WasmScalar::Decimal),
        _ => None,
    }
}

/// In-memory byte width of a scalar: its natural [`MirType::mem_repr`] width (`Bool` / `Int8`
/// / `UInt8` one byte, `Int16` / `UInt16` two, `Int32` / `UInt32` / `Float32` four, else eight).
pub fn wasm_mem_bytes(s: WasmScalar) -> u32 {
    let ty = match s {
        WasmScalar::Bool => MirType::Bool,
        WasmScalar::Int(w) => MirType::Int(w),
        WasmScalar::F32 => MirType::Float32,
        WasmScalar::F64 | WasmScalar::Decimal => return 8,
    };
    ty.mem_repr().map_or(8, ScalarRepr::bytes)
}

pub const fn wasm_val_type(s: WasmScalar) -> ValType {
    match s {
        WasmScalar::Int(
            IntWidth::Int8
            | IntWidth::Int16
            | IntWidth::Int32
            | IntWidth::UInt8
            | IntWidth::UInt16
            | IntWidth::UInt32,
        ) => ValType::I32,
        WasmScalar::Int(IntWidth::Int64 | IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128)
        | WasmScalar::Bool
        | WasmScalar::Decimal => ValType::I64,
        WasmScalar::F32 => ValType::F32,
        WasmScalar::F64 => ValType::F64,
    }
}

pub fn emit_narrow_mask(code: &mut CodeBuf, w: IntWidth) {
    match w {
        IntWidth::UInt8 => {
            code.i32_const(0xFF);
            code.op(0x71);
        }
        IntWidth::UInt16 => {
            code.i32_const(0xFFFF);
            code.op(0x71);
        }
        IntWidth::Int8 => {
            code.i32_const(24);
            code.op(0x74);
            code.i32_const(24);
            code.op(0x75);
        }
        IntWidth::Int16 => {
            code.i32_const(16);
            code.op(0x74);
            code.i32_const(16);
            code.op(0x75);
        }
        IntWidth::Int32 | IntWidth::UInt32 | IntWidth::Int64 | IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => {}
    }
}

pub fn emit_zero_val(code: &mut CodeBuf, ty: ValType) {
    match ty {
        ValType::I32 => code.i32_const(0),
        ValType::I64 => code.i64_const(0),
        ValType::F32 => code.f32_const(0.0),
        ValType::F64 => code.f64_const(0.0),
    }
}

pub fn emit_int_cmp(code: &mut CodeBuf, op: BinOp, w: IntWidth) {
    let signed = w.is_signed();
    let cmp = if w.bit_width() <= 32 {
        match (op, signed) {
            (BinOp::Eq, _) => 0x46,
            (BinOp::Ne, _) => 0x47,
            (BinOp::Lt, true) => 0x48,
            (BinOp::Lt, false) => 0x49,
            (BinOp::Gt, true) => 0x4A,
            (BinOp::Gt, false) => 0x4B,
            (BinOp::Le, true) => 0x4C,
            (BinOp::Le, false) => 0x4D,
            (_, true) => 0x4E,
            (_, false) => 0x4F,
        }
    } else {
        match (op, signed) {
            (BinOp::Eq, _) => 0x51,
            (BinOp::Ne, _) => 0x52,
            (BinOp::Lt, true) => 0x53,
            (BinOp::Lt, false) => 0x54,
            (BinOp::Gt, true) => 0x55,
            (BinOp::Gt, false) => 0x56,
            (BinOp::Le, true) => 0x57,
            (BinOp::Le, false) => 0x58,
            (_, true) => 0x59,
            (_, false) => 0x5A,
        }
    };
    code.op(cmp);
    code.op(0xAD);
}

pub fn emit_float_binop(
    code: &mut CodeBuf,
    op: BinOp,
    is_f32: bool,
) -> Result<WasmScalar, &'static str> {
    let f_scalar = if is_f32 { WasmScalar::F32 } else { WasmScalar::F64 };
    let (opcode, ret) = match (op, is_f32) {
        (BinOp::Add, true) => (0x92, f_scalar),
        (BinOp::Sub, true) => (0x93, f_scalar),
        (BinOp::Mul, true) => (0x94, f_scalar),
        (BinOp::Div, true) => (0x95, f_scalar),
        (BinOp::Eq, true) => (0x5B, WasmScalar::Bool),
        (BinOp::Ne, true) => (0x5C, WasmScalar::Bool),
        (BinOp::Lt, true) => (0x5D, WasmScalar::Bool),
        (BinOp::Gt, true) => (0x5E, WasmScalar::Bool),
        (BinOp::Le, true) => (0x5F, WasmScalar::Bool),
        (BinOp::Ge, true) => (0x60, WasmScalar::Bool),
        (BinOp::Add, false) => (0xA0, f_scalar),
        (BinOp::Sub, false) => (0xA1, f_scalar),
        (BinOp::Mul, false) => (0xA2, f_scalar),
        (BinOp::Div, false) => (0xA3, f_scalar),
        (BinOp::Eq, false) => (0x61, WasmScalar::Bool),
        (BinOp::Ne, false) => (0x62, WasmScalar::Bool),
        (BinOp::Lt, false) => (0x63, WasmScalar::Bool),
        (BinOp::Gt, false) => (0x64, WasmScalar::Bool),
        (BinOp::Le, false) => (0x65, WasmScalar::Bool),
        (BinOp::Ge, false) => (0x66, WasmScalar::Bool),
        (BinOp::Rem, _) => return Err("`%` is not supported for Float in WebAssembly 1.0"),
        (BinOp::And | BinOp::Or | BinOp::Implies, _) => return Err("logical op requires Bool operands"),
        (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr, _) => return Err("bitwise operators require integer operands"),
    };
    code.op(opcode);
    if ret == WasmScalar::Bool {
        code.op(0xAD);
    }
    Ok(ret)
}

// @sace-calls trap_exit
pub fn emit_checked_wasm_int_cast(emitter: &mut WasmEmitter<'_>, sw: IntWidth, dw: IntWidth) {
    if sw == dw {
        return;
    }
    if IntWidth::can_widen(sw, dw) {
        if sw.bit_width() <= 32 && dw.bit_width() == 64 {
            emitter.code.op(if sw.is_signed() { 0xAC } else { 0xAD });
        }
        return;
    }
    let (v, _, _) = emitter.scratch_i64_triple();
    let t = emitter.trap_exit();
    let c = &mut emitter.code;
    if sw.bit_width() <= 32 {
        c.op(if sw.is_signed() { 0xAC } else { 0xAD });
    }
    c.local_set(v);
    match (sw.is_signed(), dw.is_signed()) {
        (true, true) => {
            c.local_get(v);
            c.i64_const(dw.min_val() as i64);
            c.op(0x53);
            c.local_get(v);
            c.i64_const(dw.max_val() as i64);
            c.op(0x55);
            c.op(0x72);
            trap_if_top(c, t);
        }
        (false, false) | (false, true) => {
            c.local_get(v);
            c.i64_const(dw.max_val() as i64);
            c.op(0x56);
            trap_if_top(c, t);
        }
        (true, false) => {
            c.local_get(v);
            c.i64_const(0);
            c.op(0x53);
            if dw.max_val() < sw.max_val() {
                c.local_get(v);
                c.i64_const(dw.max_val() as i64);
                c.op(0x55);
                c.op(0x72);
            }
            trap_if_top(c, t);
        }
    }
    c.local_get(v);
    if dw.bit_width() <= 32 {
        c.op(0xA7);
    }
}

// @sace-calls trap_exit
// @sace-calls emit_float_to_int_guard
pub fn emit_checked_wasm_cast(
    emitter: &mut WasmEmitter<'_>,
    src: WasmScalar,
    dst: WasmScalar,
) {
    if src == dst {
        return;
    }
    if src == WasmScalar::Decimal || dst == WasmScalar::Decimal {
        emit_dec_cast(emitter, src, dst);
        return;
    }
    if let (WasmScalar::Int(sw), WasmScalar::Int(dw)) = (src, dst) {
        emit_checked_wasm_int_cast(emitter, sw, dw);
        return;
    }
    let src_vty = wasm_val_type(src);
    let dst_vty = wasm_val_type(dst);
    let src_signed = matches!(src, WasmScalar::Int(w) if w.is_signed());
    let dst_signed = matches!(dst, WasmScalar::Int(w) if w.is_signed());
    if dst == WasmScalar::Bool {
        let c = &mut emitter.code;
        match src_vty {
            ValType::I32 => { c.i32_const(0); c.op(0x47); c.op(0xAD); }
            ValType::I64 => { c.i64_const(0); c.op(0x52); c.op(0xAD); }
            ValType::F32 => { c.f32_const(0.0); c.op(0x5C); c.op(0xAD); }
            ValType::F64 => { c.f64_const(0.0); c.op(0x62); c.op(0xAD); }
        }
        return;
    }
    if matches!((src_vty, dst_vty), (ValType::F32 | ValType::F64, ValType::I32 | ValType::I64)) {
        super::checked::emit_float_to_int_guard(emitter, src_vty == ValType::F64, dst_vty == ValType::I64, dst_signed);
    }
    match (src_vty, dst_vty) {
        (ValType::I32, ValType::I64) => emitter.code.op(if src_signed { 0xAC } else { 0xAD }),
        (ValType::I64, ValType::I32) => emitter.code.op(0xA7),
        (ValType::I32, ValType::F32) => emitter.code.op(if src_signed { 0xB2 } else { 0xB3 }),
        (ValType::I64, ValType::F32) => emitter.code.op(if src_signed { 0xB4 } else { 0xB5 }),
        (ValType::I32, ValType::F64) => emitter.code.op(if src_signed { 0xB7 } else { 0xB8 }),
        (ValType::I64, ValType::F64) => emitter.code.op(if src_signed { 0xB9 } else { 0xBA }),
        (ValType::F32, ValType::I32) => emitter.code.op(if dst_signed { 0xA8 } else { 0xA9 }),
        (ValType::F64, ValType::I32) => emitter.code.op(if dst_signed { 0xAA } else { 0xAB }),
        (ValType::F32, ValType::I64) => emitter.code.op(if dst_signed { 0xAE } else { 0xAF }),
        (ValType::F64, ValType::I64) => emitter.code.op(if dst_signed { 0xB0 } else { 0xB1 }),
        (ValType::F32, ValType::F64) => emitter.code.op(0xBB),
        (ValType::F64, ValType::F32) => emitter.code.op(0xB6),
        _ => {}
    }
    if matches!(src, WasmScalar::F32 | WasmScalar::F64)
        && let WasmScalar::Int(dw) = dst
        && dw.bit_width() < 32
    {
        let (a, _) = emitter.scratch_i32_pair();
        let t = emitter.trap_exit();
        let c = &mut emitter.code;
        c.local_set(a);
        if dw.is_signed() {
            c.local_get(a);
            c.i32_const(dw.min_val() as i32);
            c.op(0x48);
            c.local_get(a);
            c.i32_const(dw.max_val() as i32);
            c.op(0x4A);
            c.op(0x72);
        } else {
            c.local_get(a);
            c.i32_const(dw.max_val() as i32);
            c.op(0x4B);
        }
        trap_if_top(c, t);
        c.local_get(a);
    }
}

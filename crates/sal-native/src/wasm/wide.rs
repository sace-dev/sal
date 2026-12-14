//! 128-bit integer (`Int128` / `UInt128`) lowering for WebAssembly 1.0 as 16-byte
//! little-endian `(lo: i64, hi: i64)` pairs in linear memory.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::{MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, wasm_val_type};
use super::wide_arith::{wide_add_limbs, wide_checked_arith, wide_mul_wrap, wide_neg_limbs, wide_sub_limbs};
use super::WasmError;
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{BitCount, MirArm, MirExpr, MirExprKind, MirPattern, MirType, WrapOp};

/// Materialize a 128-bit expression and load its `(lo, hi)` `i64` limbs into fresh locals.
fn wide_load(e: &mut WasmEmitter<'_>, expr: &MirExpr) -> Result<(u32, u32), WasmError> {
    let loc = match &expr.kind {
        MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => e.agg_loc(expr)?,
        _ => {
            let slot = e.temp_slot(&expr.ty)?;
            e.agg_into(expr, &slot)?;
            slot
        }
    };
    let (lo, hi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let off = e.push_loc_base(&loc, 0);
    e.code.load_val(ValType::I64, off);
    e.code.local_set(lo);
    let off_hi = e.push_loc_base(&loc, 8);
    e.code.load_val(ValType::I64, off_hi);
    e.code.local_set(hi);
    Ok((lo, hi))
}

/// Store `(lo, hi)` into 16-byte destination `dst`.
fn wide_store(e: &mut WasmEmitter<'_>, dst: &MemLoc, lo: u32, hi: u32) {
    let off = e.push_loc_base(dst, 0);
    e.code.local_get(lo);
    e.code.store_val(ValType::I64, off);
    let off_hi = e.push_loc_base(dst, 8);
    e.code.local_get(hi);
    e.code.store_val(ValType::I64, off_hi);
}

/// Checked shift/rotate count in `0..128`, returned as an `i64` local.
fn wide_checked_count(e: &mut WasmEmitter<'_>, count: &MirExpr) -> Result<u32, WasmError> {
    let out = e.fresh_local(ValType::I64);
    if matches!(count.ty, MirType::Int(IntWidth::Int128 | IntWidth::UInt128)) {
        let (cl, ch) = wide_load(e, count)?;
        let t = e.trap_exit();
        let c = &mut e.code;
        c.local_get(ch); c.i64_const(0); c.op(0x52);
        c.local_get(cl); c.i64_const(128); c.op(0x5A);
        c.op(0x72);
        trap_if_top(c, t);
        c.local_get(cl); c.local_set(out);
    } else {
        let sc = e.emit_scalar(count)?;
        let t = e.trap_exit();
        let c = &mut e.code;
        if wasm_val_type(sc) == ValType::I32 { c.op(0xAD); }
        c.local_set(out);
        c.local_get(out); c.i64_const(128); c.op(0x5A);
        trap_if_top(c, t);
    }
    Ok(out)
}

/// Shift `(lo, hi)` by `cnt` (`0..128`): left (`shl`), arithmetic right (`shr_s`), or logical right.
fn wide_shift_limbs(e: &mut WasmEmitter<'_>, (lo, hi): (u32, u32), cnt: u32, left: bool, signed: bool) -> (u32, u32) {
    let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let c = &mut e.code;
    c.local_get(cnt); c.op(0x50); c.if_void();
    c.local_get(lo); c.local_set(rlo);
    c.local_get(hi); c.local_set(rhi);
    c.else_();
    c.local_get(cnt); c.i64_const(64); c.op(0x54); c.if_void();
    if left {
        c.local_get(lo); c.local_get(cnt); c.op(0x86); c.local_set(rlo);
        c.local_get(hi); c.local_get(cnt); c.op(0x86);
        c.local_get(lo); c.i64_const(64); c.local_get(cnt); c.op(0x7D); c.op(0x88);
        c.op(0x84); c.local_set(rhi);
    } else {
        c.local_get(lo); c.local_get(cnt); c.op(0x88);
        c.local_get(hi); c.i64_const(64); c.local_get(cnt); c.op(0x7D); c.op(0x86);
        c.op(0x84); c.local_set(rlo);
        c.local_get(hi); c.local_get(cnt); c.op(if signed { 0x87 } else { 0x88 }); c.local_set(rhi);
    }
    c.else_();
    if left {
        c.i64_const(0); c.local_set(rlo);
        c.local_get(lo); c.local_get(cnt); c.i64_const(64); c.op(0x7D); c.op(0x86); c.local_set(rhi);
    } else {
        c.local_get(hi); c.local_get(cnt); c.i64_const(64); c.op(0x7D);
        c.op(if signed { 0x87 } else { 0x88 }); c.local_set(rlo);
        if signed { c.local_get(hi); c.i64_const(63); c.op(0x87); } else { c.i64_const(0); }
        c.local_set(rhi);
    }
    c.end();
    c.end();
    (rlo, rhi)
}

/// Materialize a 128-bit expression into `dst`.
// @sace-calls wide_add_limbs
// @sace-calls wide_sub_limbs
// @sace-calls wide_mul_wrap
// @sace-calls wide_neg_limbs
// @sace-calls wide_checked_arith
#[allow(clippy::cast_possible_truncation)]
pub(super) fn wasm_wide_into(e: &mut WasmEmitter<'_>, expr: &MirExpr, dst: &MemLoc) -> Result<(), WasmError> {
    let signed = expr.ty == MirType::Int(IntWidth::Int128);
    let out = match &expr.kind {
        MirExprKind::Int(n) => {
            let (lo, hi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
            e.code.i64_const(*n as i64); e.code.local_set(lo);
            e.code.i64_const((*n >> 64) as i64); e.code.local_set(hi);
            (lo, hi)
        }
        MirExprKind::Cast(inner) if matches!(inner.ty, MirType::Int(IntWidth::Int128 | IntWidth::UInt128)) => {
            let v = wide_load(e, inner)?;
            if inner.ty != expr.ty {
                let t = e.trap_exit();
                e.code.local_get(v.1); e.code.i64_const(0); e.code.op(0x53);
                trap_if_top(&mut e.code, t);
            }
            v
        }
        MirExprKind::Cast(inner) => {
            let sc = e.emit_scalar(inner)?;
            let WasmScalar::Int(sw) = sc else { return e.fail(format!("unsupported cast from `{:?}` to 128-bit", inner.ty)) };
            let (lo, hi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
            if wasm_val_type(sc) == ValType::I32 { e.code.op(if sw.is_signed() { 0xAC } else { 0xAD }); }
            e.code.local_set(lo);
            if !signed && sw.is_signed() {
                let t = e.trap_exit();
                e.code.local_get(lo); e.code.i64_const(0); e.code.op(0x53);
                trap_if_top(&mut e.code, t);
            }
            if sw.is_signed() { e.code.local_get(lo); e.code.i64_const(63); e.code.op(0x87); } else { e.code.i64_const(0); }
            e.code.local_set(hi);
            (lo, hi)
        }
        MirExprKind::Unary { op: UnaryOp::BitNot, operand } => {
            let (lo, hi) = wide_load(e, operand)?;
            let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
            e.code.local_get(lo); e.code.i64_const(-1); e.code.op(0x85); e.code.local_set(rlo);
            e.code.local_get(hi); e.code.i64_const(-1); e.code.op(0x85); e.code.local_set(rhi);
            (rlo, rhi)
        }
        MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
            let v = wide_load(e, operand)?;
            let t = e.trap_exit();
            if signed {
                e.code.local_get(v.0); e.code.op(0x50);
                e.code.local_get(v.1); e.code.i64_const(i64::MIN); e.code.op(0x51); e.code.op(0x71);
            } else {
                e.code.local_get(v.0); e.code.local_get(v.1); e.code.op(0x84); e.code.i64_const(0); e.code.op(0x52);
            }
            trap_if_top(&mut e.code, t);
            wide_neg_limbs(e, v)
        }
        MirExprKind::Wrapping { op, lhs, rhs } => {
            let (a, b) = (wide_load(e, lhs)?, wide_load(e, rhs)?);
            match op { WrapOp::Add => wide_add_limbs(e, a, b), WrapOp::Sub => wide_sub_limbs(e, a, b), WrapOp::Mul => wide_mul_wrap(e, a, b) }
        }
        MirExprKind::Binary { op: op @ (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor), lhs, rhs } => {
            let (a, b) = (wide_load(e, lhs)?, wide_load(e, rhs)?);
            let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
            let opc = match op { BinOp::BitAnd => 0x83, BinOp::BitOr => 0x84, _ => 0x85 };
            e.code.local_get(a.0); e.code.local_get(b.0); e.code.op(opc); e.code.local_set(rlo);
            e.code.local_get(a.1); e.code.local_get(b.1); e.code.op(opc); e.code.local_set(rhi);
            (rlo, rhi)
        }
        MirExprKind::Binary { op: op @ (BinOp::Shl | BinOp::Shr), lhs, rhs } => {
            let a = wide_load(e, lhs)?;
            let cnt = wide_checked_count(e, rhs)?;
            wide_shift_limbs(e, a, cnt, *op == BinOp::Shl, signed)
        }
        MirExprKind::Rotate { left, value, count } => {
            let v = wide_load(e, value)?;
            let cnt = wide_checked_count(e, count)?;
            let inv = e.fresh_local(ValType::I64);
            e.code.i64_const(128); e.code.local_get(cnt); e.code.op(0x7D); e.code.i64_const(127); e.code.op(0x83); e.code.local_set(inv);
            let p1 = wide_shift_limbs(e, v, cnt, *left, false);
            let p2 = wide_shift_limbs(e, v, inv, !*left, false);
            let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
            e.code.local_get(p1.0); e.code.local_get(p2.0); e.code.op(0x84); e.code.local_set(rlo);
            e.code.local_get(p1.1); e.code.local_get(p2.1); e.code.op(0x84); e.code.local_set(rhi);
            (rlo, rhi)
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = (wide_load(e, lhs)?, wide_load(e, rhs)?);
            wide_checked_arith(e, *op, a, b, signed)?
        }
        _ => return e.fail(format!("unsupported 128-bit expression in WASM `{:?}`", expr.ty)),
    };
    wide_store(e, dst, out.0, out.1);
    Ok(())
}

/// 128-bit comparison returning `WasmScalar::Bool` (`i64` 0/1).
pub(super) fn wasm_wide_cmp(e: &mut WasmEmitter<'_>, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<WasmScalar, WasmError> {
    let signed = lhs.ty == MirType::Int(IntWidth::Int128);
    let (a, b) = (wide_load(e, lhs)?, wide_load(e, rhs)?);
    let c = &mut e.code;
    match op {
        BinOp::Eq => { c.local_get(a.0); c.local_get(b.0); c.op(0x51); c.local_get(a.1); c.local_get(b.1); c.op(0x51); c.op(0x71); }
        BinOp::Ne => { c.local_get(a.0); c.local_get(b.0); c.op(0x52); c.local_get(a.1); c.local_get(b.1); c.op(0x52); c.op(0x72); }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let hi_strict = match (op, signed) {
                (BinOp::Lt | BinOp::Le, true) => 0x53,
                (BinOp::Lt | BinOp::Le, false) => 0x54,
                (_, true) => 0x55,
                (_, false) => 0x56,
            };
            let lo_op = match op { BinOp::Lt => 0x54, BinOp::Le => 0x58, BinOp::Gt => 0x56, _ => 0x5A };
            c.local_get(a.1); c.local_get(b.1); c.op(hi_strict);
            c.local_get(a.1); c.local_get(b.1); c.op(0x51);
            c.local_get(a.0); c.local_get(b.0); c.op(lo_op); c.op(0x71); c.op(0x72);
        }
        _ => return e.fail(format!("128-bit operator `{op}` does not produce a scalar")),
    }
    c.op(0xAD);
    Ok(WasmScalar::Bool)
}

/// Checked cast from 128-bit integer to a narrower integer scalar (`Int8`..`UInt64`).
#[allow(clippy::cast_possible_truncation)]
pub(super) fn wasm_wide_to_narrow(e: &mut WasmEmitter<'_>, inner: &MirExpr, dst: WasmScalar) -> Result<WasmScalar, WasmError> {
    let WasmScalar::Int(dw) = dst else { return e.fail(format!("unsupported cast from 128-bit to `{dst:?}`")) };
    let (lo, hi) = wide_load(e, inner)?;
    let t = e.trap_exit();
    let c = &mut e.code;
    if inner.ty == MirType::Int(IntWidth::UInt128) {
        c.local_get(hi); c.i64_const(0); c.op(0x52);
        trap_if_top(c, t);
        if dw != IntWidth::UInt64 {
            c.local_get(lo); c.i64_const(dw.max_val() as i64); c.op(0x56);
            trap_if_top(c, t);
        }
    } else if dw == IntWidth::UInt64 {
        c.local_get(hi); c.i64_const(0); c.op(0x52);
        trap_if_top(c, t);
    } else {
        c.local_get(hi); c.local_get(lo); c.i64_const(63); c.op(0x87); c.op(0x52);
        trap_if_top(c, t);
        if dw != IntWidth::Int64 {
            c.local_get(lo); c.i64_const(dw.min_val() as i64); c.op(0x53);
            c.local_get(lo); c.i64_const(dw.max_val() as i64); c.op(0x55); c.op(0x72);
            trap_if_top(c, t);
        }
    }
    c.local_get(lo);
    if dw.bit_width() <= 32 { c.op(0xA7); }
    Ok(dst)
}

/// 128-bit `popCount` / `leadingZeros` / `trailingZeros`, returning `Int64`.
pub(super) fn wasm_wide_popcount(e: &mut WasmEmitter<'_>, op: BitCount, value: &MirExpr) -> Result<WasmScalar, WasmError> {
    let (lo, hi) = wide_load(e, value)?;
    let c = &mut e.code;
    match op {
        BitCount::Ones => { c.local_get(lo); c.op(0x7B); c.local_get(hi); c.op(0x7B); c.op(0x7C); }
        BitCount::Leading => {
            c.local_get(hi); c.op(0x50); c.if_i64();
            c.local_get(lo); c.op(0x79); c.i64_const(64); c.op(0x7C);
            c.else_(); c.local_get(hi); c.op(0x79); c.end();
        }
        BitCount::Trailing => {
            c.local_get(lo); c.op(0x50); c.if_i64();
            c.local_get(hi); c.op(0x7A); c.i64_const(64); c.op(0x7C);
            c.else_(); c.local_get(lo); c.op(0x7A); c.end();
        }
    }
    Ok(WasmScalar::Int(IntWidth::Int64))
}

/// `match` dispatch over a 128-bit integer scrutinee.
#[allow(clippy::cast_possible_truncation)]
pub(super) fn wasm_wide_match(e: &mut WasmEmitter<'_>, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), WasmError> {
    let (lo, hi) = wide_load(e, scrutinee)?;
    e.code.block_void();
    for arm in arms {
        match &arm.pattern {
            MirPattern::Wildcard => { e.emit_block(&arm.body)?; e.code.br(0); break; }
            MirPattern::Int(k) => {
                e.code.local_get(lo); e.code.i64_const(*k as i64); e.code.op(0x51);
                e.code.local_get(hi); e.code.i64_const((*k >> 64) as i64); e.code.op(0x51);
                e.code.op(0x71);
            }
            _ => e.code.i32_const(0),
        }
        e.code.if_void();
        e.emit_block(&arm.body)?;
        e.code.br(1);
        e.code.end();
    }
    e.code.end();
    Ok(())
}

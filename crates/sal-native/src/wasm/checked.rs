//! Checked integer arithmetic and negation for WebAssembly 1.0
//! (`unreachable` trap on overflow, div-by-zero, or `MIN / -1` / `MIN % -1`).

use super::encode::{CodeBuf, ValType};
use super::lower::WasmEmitter;
use super::numeric::{WasmScalar, emit_int_cmp};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;

/// What a trap must undo before `unreachable`: release the frame's `Decimal128` handles (when
/// it marks them), then `$trap_wipe` zeroes every live SAL frame (`Secret<T>` bytes included)
/// and rewinds `$sp` to the outermost caller's, so a host that catches the trap can neither
/// read secrets from `memory` nor leak shadow stack (see [`WasmEmitter::trap_exit`]).
#[derive(Debug, Clone, Copy)]
pub struct TrapExit {
    pub(super) dec_mark: Option<u32>,
    pub(super) wipe_fn: u32,
}

/// Emits the cleanup of `exit`, then `unreachable`.
pub fn emit_trap_exit(code: &mut CodeBuf, exit: TrapExit) {
    if let Some(mark) = exit.dec_mark {
        code.local_get(mark);
        code.i64_const(-1);
        code.call_import("sal_rt_dec_release_from");
        code.drop_();
    }
    code.call_defined(exit.wipe_fn);
    code.unreachable();
}

// @sace-calls emit_trap_exit
/// Traps (through the cleanup of `exit`) when the `i32` on top of the stack is non-zero.
pub fn trap_if_top(code: &mut CodeBuf, exit: TrapExit) {
    code.if_void();
    emit_trap_exit(code, exit);
    code.end();
}

// @sace-calls trap_exit
pub fn emit_sub64_checked_arith(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth) {
    let signed = w.is_signed();
    let (a, b, r) = emitter.scratch_i64_triple();
    let t = emitter.trap_exit();
    let c = &mut emitter.code;
    c.op(if signed { 0xAC } else { 0xAD });
    c.local_set(b);
    c.op(if signed { 0xAC } else { 0xAD });
    c.local_set(a);
    if signed {
        c.local_get(a);
        c.local_get(b);
        c.op(match op { BinOp::Add => 0x7C, BinOp::Sub => 0x7D, _ => 0x7E });
        c.local_set(r);
        c.local_get(r);
        c.i64_const(w.min_val() as i64);
        c.op(0x53);
        c.local_get(r);
        c.i64_const(w.max_val() as i64);
        c.op(0x55);
        c.op(0x72);
        trap_if_top(c, t);
        c.local_get(r);
        c.op(0xA7);
    } else if matches!(op, BinOp::Sub) {
        c.local_get(a);
        c.local_get(b);
        c.op(0x54);
        trap_if_top(c, t);
        c.local_get(a);
        c.local_get(b);
        c.op(0x7D);
        c.op(0xA7);
    } else {
        c.local_get(a);
        c.local_get(b);
        c.op(if matches!(op, BinOp::Add) { 0x7C } else { 0x7E });
        c.local_set(r);
        c.local_get(r);
        c.i64_const(w.max_val() as i64);
        c.op(0x56);
        trap_if_top(c, t);
        c.local_get(r);
        c.op(0xA7);
    }
}

pub fn emit_i64_mul_checked(c: &mut CodeBuf, t: TrapExit, a: u32, b: u32, r: u32, div_op: u8) {
    c.local_get(a);
    c.local_get(b);
    c.op(0x7E);
    c.local_set(r);
    c.local_get(a);
    c.i64_const(0);
    c.op(0x52);
    c.if_void();
    c.local_get(r);
    c.local_get(a);
    c.op(div_op);
    c.local_get(b);
    c.op(0x52);
    trap_if_top(c, t);
    c.end();
    c.local_get(r);
}

// @sace-calls trap_exit
pub fn emit_i64_signed_arith(emitter: &mut WasmEmitter<'_>, op: BinOp) {
    let (a, b, r) = emitter.scratch_i64_triple();
    let t = emitter.trap_exit();
    let c = &mut emitter.code;
    c.local_set(b);
    c.local_set(a);
    match op {
        BinOp::Add => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7C);
            c.local_set(r);
            c.local_get(r);
            c.local_get(a);
            c.op(0x85);
            c.local_get(r);
            c.local_get(b);
            c.op(0x85);
            c.op(0x83);
            c.i64_const(0);
            c.op(0x53);
            trap_if_top(c, t);
            c.local_get(r);
        }
        BinOp::Sub => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7D);
            c.local_set(r);
            c.local_get(a);
            c.local_get(b);
            c.op(0x85);
            c.local_get(a);
            c.local_get(r);
            c.op(0x85);
            c.op(0x83);
            c.i64_const(0);
            c.op(0x53);
            trap_if_top(c, t);
            c.local_get(r);
        }
        _ => emit_i64_mul_checked(c, t, a, b, r, 0x7F),
    }
}

// @sace-calls trap_exit
pub fn emit_i64_unsigned_arith(emitter: &mut WasmEmitter<'_>, op: BinOp) {
    let (a, b, r) = emitter.scratch_i64_triple();
    let t = emitter.trap_exit();
    let c = &mut emitter.code;
    c.local_set(b);
    c.local_set(a);
    match op {
        BinOp::Add => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x7C);
            c.local_set(r);
            c.local_get(r);
            c.local_get(a);
            c.op(0x54);
            trap_if_top(c, t);
            c.local_get(r);
        }
        BinOp::Sub => {
            c.local_get(a);
            c.local_get(b);
            c.op(0x54);
            trap_if_top(c, t);
            c.local_get(a);
            c.local_get(b);
            c.op(0x7D);
        }
        _ => emit_i64_mul_checked(c, t, a, b, r, 0x80),
    }
}

// @sace-calls trap_exit
pub fn emit_checked_div_rem_wasm(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth) {
    let signed = w.is_signed();
    if w.bit_width() <= 32 {
        let (a, b) = emitter.scratch_i32_pair();
        let t = emitter.trap_exit();
    let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        c.local_get(b);
        c.op(0x45);
        trap_if_top(c, t);
        if signed {
            c.local_get(a);
            c.i32_const(w.min_val() as i32);
            c.op(0x46);
            c.local_get(b);
            c.i32_const(-1);
            c.op(0x46);
            c.op(0x71);
            trap_if_top(c, t);
        }
        c.local_get(a);
        c.local_get(b);
        c.op(match (op, signed) {
            (BinOp::Div, true) => 0x6D,
            (BinOp::Div, false) => 0x6E,
            (BinOp::Rem, true) => 0x6F,
            _ => 0x70,
        });
    } else {
        let (a, b, _) = emitter.scratch_i64_triple();
        let t = emitter.trap_exit();
    let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        c.local_get(b);
        c.op(0x50);
        trap_if_top(c, t);
        if signed {
            c.local_get(a);
            c.i64_const(i64::MIN);
            c.op(0x51);
            c.local_get(b);
            c.i64_const(-1);
            c.op(0x51);
            c.op(0x71);
            trap_if_top(c, t);
        }
        c.local_get(a);
        c.local_get(b);
        c.op(match (op, signed) {
            (BinOp::Div, true) => 0x7F,
            (BinOp::Div, false) => 0x80,
            (BinOp::Rem, true) => 0x81,
            _ => 0x82,
        });
    }
}

pub fn emit_checked_wasm_int_binop(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
    w: IntWidth,
) -> Result<WasmScalar, &'static str> {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            if w.bit_width() <= 32 {
                emit_sub64_checked_arith(emitter, op, w);
            } else if w.is_signed() {
                emit_i64_signed_arith(emitter, op);
            } else {
                emit_i64_unsigned_arith(emitter, op);
            }
            Ok(WasmScalar::Int(w))
        }
        BinOp::Div | BinOp::Rem => {
            emit_checked_div_rem_wasm(emitter, op, w);
            Ok(WasmScalar::Int(w))
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            emit_int_cmp(&mut emitter.code, op, w);
            Ok(WasmScalar::Bool)
        }
        BinOp::And | BinOp::Or | BinOp::Implies => Err("logical op handled via short-circuit"),
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => Err("bitwise operators are not lowered to WebAssembly yet"),
    }
}

// @sace-calls trap_exit
pub fn emit_checked_wasm_int_neg(
    emitter: &mut WasmEmitter<'_>,
    w: IntWidth,
) -> Result<WasmScalar, &'static str> {
    if !w.is_signed() {
        return Err("cannot negate unsigned integer in WebAssembly 1.0");
    }
    if w.bit_width() <= 32 {
        let (a, _) = emitter.scratch_i32_pair();
        let t = emitter.trap_exit();
    let c = &mut emitter.code;
        c.local_set(a);
        c.local_get(a);
        c.i32_const(w.min_val() as i32);
        c.op(0x46);
        trap_if_top(c, t);
        c.i32_const(0);
        c.local_get(a);
        c.op(0x6B);
    } else {
        let (a, _, _) = emitter.scratch_i64_triple();
        let t = emitter.trap_exit();
    let c = &mut emitter.code;
        c.local_set(a);
        c.local_get(a);
        c.i64_const(i64::MIN);
        c.op(0x51);
        trap_if_top(c, t);
        c.i64_const(0);
        c.local_get(a);
        c.op(0x7D);
    }
    Ok(WasmScalar::Int(w))
}

/// `(lower bound, lower bound exclusive, upper bound exclusive)` of the floats
/// `iN.trunc_fM_{s,u}` accepts (`wide` = 64-bit destination; NaN fails every compare).
fn trunc_bounds(f64_src: bool, wide: bool, signed: bool) -> (f64, bool, f64) {
    match (signed, wide) {
        (true, false) if f64_src => (-2_147_483_649.0, true, 2_147_483_648.0),
        (true, false) => (-2_147_483_648.0, false, 2_147_483_648.0),
        (true, true) => (-9_223_372_036_854_775_808.0, false, 9_223_372_036_854_775_808.0),
        (false, false) => (-1.0, true, 4_294_967_296.0),
        (false, true) => (-1.0, true, 18_446_744_073_709_551_616.0),
    }
}

// @sace-calls trap_exit
// @sace-calls trunc_bounds
// @sace-calls trap_if_top
/// With a float on the stack, before `iN.trunc_fM_{s,u}`: trap through the frame cleanup
/// (`$trap_wipe`) on NaN or an out-of-range value, so the engine's own truncation trap (which
/// skips the wipe, even through raw exports) can never fire (V2 App 3 B3). Leaves the float.
#[allow(clippy::cast_possible_truncation)]
pub fn emit_float_to_int_guard(emitter: &mut WasmEmitter<'_>, f64_src: bool, wide: bool, signed: bool) {
    let x = emitter.fresh_local(if f64_src { ValType::F64 } else { ValType::F32 });
    let t = emitter.trap_exit();
    let (lo, lo_strict, hi) = trunc_bounds(f64_src, wide, signed);
    let c = &mut emitter.code;
    c.local_set(x);
    let lo_ops = if lo_strict { (0x64, 0x5E) } else { (0x66, 0x60) };
    for (bound, (op64, op32)) in [(lo, lo_ops), (hi, (0x63, 0x5D))] {
        c.local_get(x);
        if f64_src {
            c.f64_const(bound);
            c.op(op64);
        } else {
            c.f32_const(bound as f32);
            c.op(op32);
        }
    }
    c.op(0x71); // i32.and: both bounds hold
    c.op(0x45); // i32.eqz
    trap_if_top(c, t);
    c.local_get(x);
}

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
// @sace-calls call_internal
pub fn emit_sub64_checked_arith(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth) {
    if w == IntWidth::Int32
        && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
        && emitter.dec_mark.is_none()
    {
        let helper = match op {
            BinOp::Add => CHK_I32_ADD,
            BinOp::Sub => CHK_I32_SUB,
            _ => CHK_I32_MUL,
        };
        emitter.code.call_internal(helper);
        return;
    }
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
pub fn emit_checked_div_rem_wasm(emitter: &mut WasmEmitter<'_>, op: BinOp, w: IntWidth, no_zero: bool, no_overflow: bool) {
    let signed = w.is_signed();
    let need_ovf = signed && !no_overflow;
    let raw_op = if w.bit_width() <= 32 {
        match (op, signed) {
            (BinOp::Div, true) => 0x6D,
            (BinOp::Div, false) => 0x6E,
            (BinOp::Rem, true) => 0x6F,
            _ => 0x70,
        }
    } else {
        match (op, signed) {
            (BinOp::Div, true) => 0x7F,
            (BinOp::Div, false) => 0x80,
            (BinOp::Rem, true) => 0x81,
            _ => 0x82,
        }
    };
    if no_zero && !need_ovf {
        emitter.code.op(raw_op);
        return;
    }
    if w.bit_width() <= 32 {
        let (a, b) = emitter.scratch_i32_pair();
        let t = emitter.trap_exit();
        let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        if !no_zero {
            c.local_get(b);
            c.op(0x45);
            trap_if_top(c, t);
        }
        if need_ovf {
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
        c.op(raw_op);
    } else {
        let (a, b, _) = emitter.scratch_i64_triple();
        let t = emitter.trap_exit();
        let c = &mut emitter.code;
        c.local_set(b);
        c.local_set(a);
        if !no_zero {
            c.local_get(b);
            c.op(0x50);
            trap_if_top(c, t);
        }
        if need_ovf {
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
        c.op(raw_op);
    }
}

pub fn emit_checked_wasm_int_binop(
    emitter: &mut WasmEmitter<'_>,
    op: BinOp,
    w: IntWidth,
    no_ovf: bool,
    no_zero: bool,
) -> Result<WasmScalar, &'static str> {
    match op {
        BinOp::Add | BinOp::Sub | BinOp::Mul if no_ovf => {
            let opcode = if w.bit_width() <= 32 {
                match op { BinOp::Add => 0x6A, BinOp::Sub => 0x6B, _ => 0x6C }
            } else {
                match op { BinOp::Add => 0x7C, BinOp::Sub => 0x7D, _ => 0x7E }
            };
            emitter.code.op(opcode);
            Ok(WasmScalar::Int(w))
        }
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
            emit_checked_div_rem_wasm(emitter, op, w, no_zero, no_ovf);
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
    no_ovf: bool,
) -> Result<WasmScalar, &'static str> {
    if !w.is_signed() {
        return Err("cannot negate unsigned integer in WebAssembly 1.0");
    }
    if w.bit_width() <= 32 {
        let (a, _) = emitter.scratch_i32_pair();
        let t = emitter.trap_exit();
        let c = &mut emitter.code;
        c.local_set(a);
        if !no_ovf {
            c.local_get(a);
            c.i32_const(w.min_val() as i32);
            c.op(0x46);
            trap_if_top(c, t);
        }
        c.i32_const(0);
        c.local_get(a);
        c.op(0x6B);
    } else {
        let (a, _, _) = emitter.scratch_i64_triple();
        let t = emitter.trap_exit();
        let c = &mut emitter.code;
        c.local_set(a);
        if !no_ovf {
            c.local_get(a);
            c.i64_const(i64::MIN);
            c.op(0x51);
            trap_if_top(c, t);
        }
        c.i64_const(0);
        c.local_get(a);
        c.op(0x7D);
    }
    Ok(WasmScalar::Int(w))
}

// @sace-calls trap_exit
// @sace-calls float_to_int_bounds_f32
// @sace-calls float_to_int_bounds_f64
// @sace-calls trap_if_top
/// With a float on the stack, before `iN.trunc_fM_{s,u}`: trap through the frame cleanup
/// (`$trap_wipe`) on NaN or an out-of-range value for `dw`, using the exact shared
/// [`sal_core::numeric`] bounds so the engine's own truncation trap can never fire and narrow
/// integer targets (`Int8`/`Int16`/`UInt8`/`UInt16`) need no second check. Leaves the float.
pub fn emit_float_to_int_guard(emitter: &mut WasmEmitter<'_>, f64_src: bool, dw: IntWidth) {
    use sal_core::numeric::{float_to_int_bounds_f32, float_to_int_bounds_f64};
    let x = emitter.fresh_local(if f64_src { ValType::F64 } else { ValType::F32 });
    let t = emitter.trap_exit();
    let c = &mut emitter.code;
    c.local_set(x);
    if f64_src {
        let b = float_to_int_bounds_f64(dw);
        c.local_get(x);
        c.f64_const(b.lo);
        c.op(if b.lo_inclusive { 0x66 } else { 0x64 }); // f64.ge / f64.gt
        c.local_get(x);
        c.f64_const(b.hi);
        c.op(0x63); // f64.lt
    } else {
        let b = float_to_int_bounds_f32(dw);
        c.local_get(x);
        c.f32_const(b.lo);
        c.op(if b.lo_inclusive { 0x60 } else { 0x5E }); // f32.ge / f32.gt
        c.local_get(x);
        c.f32_const(b.hi);
        c.op(0x5D); // f32.lt
    }
    c.op(0x71); // i32.and: both bounds hold
    c.op(0x45); // i32.eqz
    trap_if_top(c, t);
    c.local_get(x);
}

pub(super) const CHK_I32_ADD: &str = "__sal_chk_i32_add";
pub(super) const CHK_I32_SUB: &str = "__sal_chk_i32_sub";
pub(super) const CHK_I32_MUL: &str = "__sal_chk_i32_mul";

// @sace-calls trap_if_top
/// Builds the lazily-emitted internal `(i32, i32) -> i32` checked `Int32` arithmetic helpers
/// requested in `used`, returning `(name, type_idx, body)` triples in deterministic order.
pub(super) fn checked_i32_helpers(
    used: &std::collections::BTreeSet<&'static str>,
    types: &mut Vec<super::encode::FuncType>,
    wipe_fn: u32,
) -> Vec<(&'static str, u32, super::encode::RawFuncBody)> {
    let specs = [
        (CHK_I32_ADD, 0x7Cu8), // i64.add
        (CHK_I32_SUB, 0x7Du8), // i64.sub
        (CHK_I32_MUL, 0x7Eu8), // i64.mul
    ];
    if !specs.iter().any(|(name, _)| used.contains(name)) {
        return Vec::new();
    }
    let ty = super::encode::intern_func_type(
        types,
        super::encode::FuncType {
            params: vec![ValType::I32, ValType::I32],
            results: vec![ValType::I32],
        },
    );
    let exit = TrapExit { dec_mark: None, wipe_fn };
    let mut out = Vec::new();
    for (name, op) in specs {
        if !used.contains(name) {
            continue;
        }
        let mut c = CodeBuf::new();
        c.local_get(0);
        c.op(0xAC); // i64.extend_i32_s
        c.local_get(1);
        c.op(0xAC); // i64.extend_i32_s
        c.op(op);
        c.local_set(2);
        c.local_get(2);
        c.op(0xA7); // i32.wrap_i64
        c.op(0xAC); // i64.extend_i32_s
        c.local_get(2);
        c.op(0x52); // i64.ne
        trap_if_top(&mut c, exit);
        c.local_get(2);
        c.op(0xA7); // i32.wrap_i64
        out.push((name, ty, super::encode::RawFuncBody { locals: vec![(1, ValType::I64)], code: c }));
    }
    out
}

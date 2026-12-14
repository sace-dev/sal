//! 128-bit limb arithmetic (`+`, `-`, `*`, `/`, `%`, wrapping & checked) for WebAssembly 1.0.

use super::checked::trap_if_top;
use super::encode::ValType;
use super::lower::WasmEmitter;
use super::WasmError;
use sal_core::ast::BinOp;

/// `(rlo, rhi) = (al, ah) + (bl, bh)` mod `2^128`.
pub(super) fn wide_add_limbs(e: &mut WasmEmitter<'_>, (al, ah): (u32, u32), (bl, bh): (u32, u32)) -> (u32, u32) {
    let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let c = &mut e.code;
    c.local_get(al); c.local_get(bl); c.op(0x7C); c.local_set(rlo);
    c.local_get(ah); c.local_get(bh); c.op(0x7C);
    c.local_get(rlo); c.local_get(al); c.op(0x54); c.op(0xAD);
    c.op(0x7C); c.local_set(rhi);
    (rlo, rhi)
}

/// `(rlo, rhi) = (al, ah) - (bl, bh)` mod `2^128`.
pub(super) fn wide_sub_limbs(e: &mut WasmEmitter<'_>, (al, ah): (u32, u32), (bl, bh): (u32, u32)) -> (u32, u32) {
    let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let c = &mut e.code;
    c.local_get(al); c.local_get(bl); c.op(0x7D); c.local_set(rlo);
    c.local_get(ah); c.local_get(bh); c.op(0x7D);
    c.local_get(al); c.local_get(bl); c.op(0x54); c.op(0xAD);
    c.op(0x7D); c.local_set(rhi);
    (rlo, rhi)
}

/// Unsigned 64x64 -> 128 product `(lo, hi)` using 32-bit partial products.
fn wide_umul64_128(e: &mut WasmEmitter<'_>, a: u32, b: u32) -> (u32, u32) {
    let (a0, a1, b0, b1) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let (p00, p01, p10, mid) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let (lo, hi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let mask = 0xFFFF_FFFF_i64;
    let c = &mut e.code;
    c.local_get(a); c.i64_const(mask); c.op(0x83); c.local_set(a0);
    c.local_get(a); c.i64_const(32); c.op(0x88); c.local_set(a1);
    c.local_get(b); c.i64_const(mask); c.op(0x83); c.local_set(b0);
    c.local_get(b); c.i64_const(32); c.op(0x88); c.local_set(b1);
    c.local_get(a0); c.local_get(b0); c.op(0x7E); c.local_set(p00);
    c.local_get(a0); c.local_get(b1); c.op(0x7E); c.local_set(p01);
    c.local_get(a1); c.local_get(b0); c.op(0x7E); c.local_set(p10);
    c.local_get(p00); c.i64_const(32); c.op(0x88);
    c.local_get(p01); c.i64_const(mask); c.op(0x83); c.op(0x7C);
    c.local_get(p10); c.i64_const(mask); c.op(0x83); c.op(0x7C); c.local_set(mid);
    c.local_get(p00); c.i64_const(mask); c.op(0x83);
    c.local_get(mid); c.i64_const(32); c.op(0x86); c.op(0x84); c.local_set(lo);
    c.local_get(a1); c.local_get(b1); c.op(0x7E);
    c.local_get(p01); c.i64_const(32); c.op(0x88); c.op(0x7C);
    c.local_get(p10); c.i64_const(32); c.op(0x88); c.op(0x7C);
    c.local_get(mid); c.i64_const(32); c.op(0x88); c.op(0x7C); c.local_set(hi);
    (lo, hi)
}

/// Unsigned 128-bit wrapping multiplication `(al, ah) * (bl, bh)` mod `2^128`.
pub(super) fn wide_mul_wrap(e: &mut WasmEmitter<'_>, (al, ah): (u32, u32), (bl, bh): (u32, u32)) -> (u32, u32) {
    let (lo, hi0) = wide_umul64_128(e, al, bl);
    let hi = e.fresh_local(ValType::I64);
    let c = &mut e.code;
    c.local_get(hi0);
    c.local_get(ah); c.local_get(bl); c.op(0x7E); c.op(0x7C);
    c.local_get(al); c.local_get(bh); c.op(0x7E); c.op(0x7C);
    c.local_set(hi);
    (lo, hi)
}

/// Negate `(lo, hi)` mod `2^128`.
pub(super) fn wide_neg_limbs(e: &mut WasmEmitter<'_>, (lo, hi): (u32, u32)) -> (u32, u32) {
    let zero = e.fresh_local(ValType::I64);
    e.code.i64_const(0);
    e.code.local_set(zero);
    wide_sub_limbs(e, (zero, zero), (lo, hi))
}

/// Conditional negate of `(lo, hi)` when `neg: i32` is non-zero.
fn wide_cond_neg(e: &mut WasmEmitter<'_>, v: (u32, u32), neg: u32) -> (u32, u32) {
    let (nlo, nhi) = wide_neg_limbs(e, v);
    let (rlo, rhi) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let c = &mut e.code;
    c.local_get(nlo); c.local_get(v.0); c.local_get(neg); c.op(0x1B); c.local_set(rlo);
    c.local_get(nhi); c.local_get(v.1); c.local_get(neg); c.op(0x1B); c.local_set(rhi);
    (rlo, rhi)
}

/// Unsigned 128-bit restoring division/remainder: `(q, r)` for `a / b` (`b != 0`).
fn wide_udivrem(e: &mut WasmEmitter<'_>, a: (u32, u32), b: (u32, u32), rem_only: bool) -> (u32, u32) {
    let (ql, qh, rl, rh) = (e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64), e.fresh_local(ValType::I64));
    let (n, ge, bit) = (e.fresh_local(ValType::I32), e.fresh_local(ValType::I32), e.fresh_local(ValType::I64));
    let c = &mut e.code;
    c.local_get(a.0); c.local_set(ql); c.local_get(a.1); c.local_set(qh);
    c.i64_const(0); c.local_set(rl); c.i64_const(0); c.local_set(rh);
    c.i32_const(128); c.local_set(n);
    c.loop_void();
    c.local_get(qh); c.i64_const(63); c.op(0x88); c.local_set(bit);
    c.local_get(rh); c.i64_const(1); c.op(0x86); c.local_get(rl); c.i64_const(63); c.op(0x88); c.op(0x84); c.local_set(rh);
    c.local_get(rl); c.i64_const(1); c.op(0x86); c.local_get(bit); c.op(0x84); c.local_set(rl);
    c.local_get(qh); c.i64_const(1); c.op(0x86); c.local_get(ql); c.i64_const(63); c.op(0x88); c.op(0x84); c.local_set(qh);
    c.local_get(ql); c.i64_const(1); c.op(0x86); c.local_set(ql);
    c.local_get(rh); c.local_get(b.1); c.op(0x56);
    c.local_get(rh); c.local_get(b.1); c.op(0x51);
    c.local_get(rl); c.local_get(b.0); c.op(0x5A); c.op(0x71);
    c.op(0x72); c.local_set(ge);
    c.local_get(ge); c.if_void();
    let (nl, nh) = wide_sub_limbs(e, (rl, rh), b);
    let c = &mut e.code;
    c.local_get(nl); c.local_set(rl); c.local_get(nh); c.local_set(rh);
    c.local_get(ql); c.i64_const(1); c.op(0x84); c.local_set(ql);
    c.end();
    c.local_get(n); c.i32_const(1); c.op(0x6B); c.local_set(n);
    c.local_get(n); c.br_if(0);
    c.end();
    if rem_only { (rl, rh) } else { (ql, qh) }
}

/// Checked 128-bit binary arithmetic (`+`, `-`, `*`, `/`, `%`).
pub(super) fn wide_checked_arith(e: &mut WasmEmitter<'_>, op: BinOp, a: (u32, u32), b: (u32, u32), signed: bool) -> Result<(u32, u32), WasmError> {
    if matches!(op, BinOp::Add | BinOp::Sub) {
        let out = if op == BinOp::Add { wide_add_limbs(e, a, b) } else { wide_sub_limbs(e, a, b) };
        let t = e.trap_exit();
        let c = &mut e.code;
        if signed {
            c.local_get(a.1); c.local_get(out.1); c.op(0x85);
            c.local_get(if op == BinOp::Add { out.1 } else { a.1 }); c.local_get(b.1); c.op(0x85);
            c.op(0x83); c.i64_const(0); c.op(0x53);
        } else if op == BinOp::Add {
            c.local_get(out.1); c.local_get(a.1); c.op(0x54);
            c.local_get(out.1); c.local_get(a.1); c.op(0x51);
            c.local_get(out.0); c.local_get(a.0); c.op(0x54); c.op(0x71); c.op(0x72);
        } else {
            c.local_get(a.1); c.local_get(b.1); c.op(0x54);
            c.local_get(a.1); c.local_get(b.1); c.op(0x51);
            c.local_get(a.0); c.local_get(b.0); c.op(0x54); c.op(0x71); c.op(0x72);
        }
        trap_if_top(c, t);
        return Ok(out);
    }
    let (neg_a, neg_b, neg_r) = (e.fresh_local(ValType::I32), e.fresh_local(ValType::I32), e.fresh_local(ValType::I32));
    let (ua, ub) = if signed {
        e.code.local_get(a.1); e.code.i64_const(0); e.code.op(0x53); e.code.local_set(neg_a);
        e.code.local_get(b.1); e.code.i64_const(0); e.code.op(0x53); e.code.local_set(neg_b);
        e.code.local_get(neg_a); e.code.local_get(neg_b); e.code.op(0x73); e.code.local_set(neg_r);
        (wide_cond_neg(e, a, neg_a), wide_cond_neg(e, b, neg_b))
    } else { (a, b) };
    let val = match op {
        BinOp::Mul => {
            let t = e.trap_exit();
            let c = &mut e.code;
            c.local_get(ua.1); c.i64_const(0); c.op(0x52);
            c.local_get(ub.1); c.i64_const(0); c.op(0x52); c.op(0x71);
            trap_if_top(c, t);
            let (cross_lo, cross_hi) = wide_umul64_128(e, ua.1, ub.0);
            let (cross2_lo, cross2_hi) = wide_umul64_128(e, ua.0, ub.1);
            let (lo, hi0) = wide_umul64_128(e, ua.0, ub.0);
            let hi = e.fresh_local(ValType::I64);
            let t = e.trap_exit();
            let c = &mut e.code;
            c.local_get(cross_hi); c.local_get(cross2_hi); c.op(0x84); c.i64_const(0); c.op(0x52);
            trap_if_top(c, t);
            c.local_get(cross_lo); c.local_get(cross2_lo); c.op(0x84);
            c.local_get(hi0); c.op(0x7C); c.local_set(hi);
            c.local_get(hi); c.local_get(hi0); c.op(0x54);
            trap_if_top(c, t);
            (lo, hi)
        }
        BinOp::Div | BinOp::Rem => {
            let t = e.trap_exit();
            let c = &mut e.code;
            c.local_get(ub.0); c.local_get(ub.1); c.op(0x84); c.op(0x50);
            trap_if_top(c, t);
            if signed {
                c.local_get(a.0); c.op(0x50);
                c.local_get(a.1); c.i64_const(i64::MIN); c.op(0x51); c.op(0x71);
                c.local_get(b.0); c.i64_const(-1); c.op(0x51); c.op(0x71);
                c.local_get(b.1); c.i64_const(-1); c.op(0x51); c.op(0x71);
                trap_if_top(c, t);
            }
            wide_udivrem(e, ua, ub, op == BinOp::Rem)
        }
        _ => return e.fail(format!("unsupported 128-bit operator `{op}`")),
    };
    if !signed { return Ok(val); }
    if op == BinOp::Mul {
        let t = e.trap_exit();
        let c = &mut e.code;
        c.local_get(val.1); c.i64_const(i64::MIN); c.op(0x56);
        c.local_get(val.1); c.i64_const(i64::MIN); c.op(0x51);
        c.local_get(val.0); c.i64_const(0); c.op(0x52);
        c.local_get(neg_r); c.op(0x45); c.op(0x72); c.op(0x71);
        c.op(0x72);
        trap_if_top(c, t);
    }
    Ok(wide_cond_neg(e, val, if op == BinOp::Rem { neg_a } else { neg_r }))
}

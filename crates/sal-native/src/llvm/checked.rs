//! Checked arithmetic, comparisons, short-circuit logic, and checked casts in LLVM IR.
//!
//! Integer `add`/`sub`/`mul` use `llvm.{s,u}{add,sub,mul}.with.overflow.iN`; division guards
//! `b == 0` (`TRAP_DIV_ZERO`) and signed `MIN / -1` / `MIN % -1` (`TRAP_OVERFLOW`), and a signed
//! division of range-proved `a >= 0` by `b > 0` is unsigned (`udiv` / `urem`);
//! narrowing and float-to-int casts guard range, NaN, and infinity.
//! Every failure branches to the shared `@.sal.trap(code)` stub. A guard is omitted only when
//! the sound operand ranges of [`super::range`] prove it can never fire (the operation is then
//! emitted with `nsw` / `nuw`, or as a plain `trunc` / `sext` / `zext` for casts), or when the
//! proofs certify its site. Speculated integer arithmetic stays wrapping.

use super::expr::{float_const, int_const};
use super::func::FnEmitter;
use super::range::{IntRange, binop_range};
use super::{LlvmError, llvm_ty};
use sal_mir::mir::{MirExpr, MirType, SiteKind, TRAP_CAST, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::{IntWidth, float_to_int_bounds_f32, float_to_int_bounds_f64};

fn int_ty(w: IntWidth) -> &'static str {
    llvm_ty(&MirType::Int(w))
}

fn icmp_pred(op: BinOp, signed: bool) -> Option<&'static str> {
    Some(match (op, signed) {
        (BinOp::Eq, _) => "eq",
        (BinOp::Ne, _) => "ne",
        (BinOp::Lt, true) => "slt",
        (BinOp::Lt, false) => "ult",
        (BinOp::Le, true) => "sle",
        (BinOp::Le, false) => "ule",
        (BinOp::Gt, true) => "sgt",
        (BinOp::Gt, false) => "ugt",
        (BinOp::Ge, true) => "sge",
        (BinOp::Ge, false) => "uge",
        _ => return None,
    })
}

impl FnEmitter<'_> {
    fn bool_of(&mut self, cmp: &str) -> String {
        let c = self.assign(cmp);
        self.assign(&format!("zext i1 {c} to i64"))
    }

    // @sace-calls expr_range
    /// `op operand` (`proved`: the proofs certify that a signed negation cannot overflow).
    pub fn unary(&mut self, op: UnaryOp, operand: &MirExpr, proved: bool) -> Result<String, LlvmError> {
        let v = self.scalar(operand)?;
        let ty = llvm_ty(&operand.ty);
        match (op, &operand.ty) {
            (UnaryOp::Not, _) => Ok(self.bool_of(&format!("icmp eq {ty} {v}, 0"))),
            (UnaryOp::BitNot, MirType::Int(_)) => Ok(self.assign(&format!("xor {ty} {v}, -1"))),
            (UnaryOp::Neg, MirType::Decimal) => {
                let r = self.rt("sal_rt_dec_neg", &[v]);
                self.check_rt_error();
                Ok(r)
            }
            (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => Ok(self.assign(&format!("fneg {ty} {v}"))),
            (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => {
                if proved || self.expr_range(operand).is_some_and(|r| r.lo > w.min_val()) {
                    return Ok(self.assign(&format!("sub nsw {ty} 0, {v}")));
                }
                let min = int_const(w.min_val(), &operand.ty);
                let c = self.assign(&format!("icmp eq {ty} {v}, {min}"));
                self.trap_if(&c, TRAP_OVERFLOW);
                Ok(self.assign(&format!("sub {ty} 0, {v}")))
            }
            (_, other) => self.err(format!("cannot negate {other:?}")),
        }
    }

    // @sace-calls expr_range
    // @sace-calls decimal_binop
    // @sace-calls int_binop
    // @sace-calls logical
    // @sace-calls bitwise
    /// `lhs op rhs`, the operands of expression `node`.
    pub fn binary(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, node: &MirExpr) -> Result<String, LlvmError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.logical(op, lhs, rhs);
        }
        if op.is_bitwise() {
            return self.bitwise(op, lhs, rhs, node);
        }
        // (a - b) == c iff a == b + c modulo the operand width. The
        // original subtraction must be certified; the auxiliary sum is
        // deliberately wrapping. Evaluate all three operands once, in order.
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && matches!(lhs.ty, MirType::Int(_))
            && let sal_mir::mir::MirExprKind::Binary { op: BinOp::Sub, lhs: a, rhs: b } = &lhs.kind
            && self.ll_certified(lhs, SiteKind::SubOverflow)
        {
            let a = self.scalar(a)?;
            let b = self.scalar(b)?;
            let c = self.scalar(rhs)?;
            let ty = llvm_ty(&lhs.ty);
            let sum = self.assign(&format!("add {ty} {b}, {c}"));
            let pred = if op == BinOp::Eq { "eq" } else { "ne" };
            return Ok(self.bool_of(&format!("icmp {pred} {ty} {a}, {sum}")));
        }
        let l = self.scalar(lhs)?;
        let r = self.scalar(rhs)?;
        match &lhs.ty {
            MirType::Decimal => self.decimal_binop(op, l, r),
            MirType::Float32 | MirType::Float64 => {
                let ty = llvm_ty(&lhs.ty);
                let instr = match op {
                    BinOp::Add => "fadd",
                    BinOp::Sub => "fsub",
                    BinOp::Mul => "fmul",
                    BinOp::Div => "fdiv",
                    BinOp::Eq => return Ok(self.bool_of(&format!("fcmp oeq {ty} {l}, {r}"))),
                    BinOp::Ne => return Ok(self.bool_of(&format!("fcmp une {ty} {l}, {r}"))),
                    BinOp::Lt => return Ok(self.bool_of(&format!("fcmp olt {ty} {l}, {r}"))),
                    BinOp::Le => return Ok(self.bool_of(&format!("fcmp ole {ty} {l}, {r}"))),
                    BinOp::Gt => return Ok(self.bool_of(&format!("fcmp ogt {ty} {l}, {r}"))),
                    BinOp::Ge => return Ok(self.bool_of(&format!("fcmp oge {ty} {l}, {r}"))),
                    _ => return self.err(format!("operator `{op}` is unsupported on Float")),
                };
                Ok(self.assign(&format!("{instr} {ty} {l}, {r}")))
            }
            MirType::Int(w) => {
                let operands = self.expr_range(lhs).zip(self.expr_range(rhs));
                self.int_binop(op, *w, (&l, &r), operands, node)
            }
            _ => self.int_binop(op, IntWidth::Int64, (&l, &r), None, node),
        }
    }

    // @sace-calls contains
    // @sace-calls fits
    // @sace-calls binop_range
    // @sace-calls ll_certified
    // @sace-calls int_divrem
    // @sace-calls checked_integer_op
/// Integer `op` on `l` / `r` (expression `node`); `operands` are their proved ranges when
    /// known. Only attach no-wrap flags on paths where the proof holds.
    fn int_binop(&mut self, op: BinOp, w: IntWidth, (l, r): (&str, &str), operands: Option<(IntRange, IntRange)>, node: &MirExpr) -> Result<String, LlvmError> {
        let ty = int_ty(w);
        let signed = w.is_signed();
        if let Some(pred) = icmp_pred(op, signed) {
            return Ok(self.bool_of(&format!("icmp {pred} {ty} {l}, {r}")));
        }
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let base = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    _ => "mul",
                };
                // select_if proved the operation on its own edge only.
                if self.selecting {
                    return Ok(self.assign(&format!("{base} {ty} {l}, {r}")));
                }
                let site = match op {
                    BinOp::Add => SiteKind::AddOverflow,
                    BinOp::Sub => SiteKind::SubOverflow,
                    _ => SiteKind::MulOverflow,
                };
                if operands.and_then(|(a, b)| binop_range(op, a, b)).is_some_and(|out| out.fits(w)) || self.ll_certified(node, site) {
                    let no_wrap = if signed { "nsw" } else { "nuw" };
                    return Ok(self.assign(&format!("{base} {no_wrap} {ty} {l}, {r}")));
                }
                let intrinsic = format!("llvm.{}{base}.with.overflow.{ty}", if signed { 's' } else { 'u' });
                Ok(checked_integer_op(self, &intrinsic, ty, l, r))
            }
            BinOp::Div | BinOp::Rem => Ok(self.int_divrem(op, w, (l, r), operands, node)),
            _ => self.err(format!("unsupported integer operator `{op}`")),
        }
    }

    // @sace-calls contains
    // @sace-calls ll_certified
    /// Integer `/` / `%` of expression `node`: the zero guard (`TRAP_DIV_ZERO`) and the signed
    /// `MIN / -1` guard (`TRAP_OVERFLOW`) are omitted when the operand ranges or the proofs rule
    /// them out. A signed division whose ranges prove `lhs >= 0` and `rhs > 0` (so neither guard
    /// can fire) is emitted as unsigned `udiv` / `urem`: truncating signed and unsigned division
    /// agree on such operands, and the unsigned form needs no sign fix-up (a power-of-two `%`
    /// becomes one mask, a constant divisor one unsigned magic multiply).
    fn int_divrem(&mut self, op: BinOp, w: IntWidth, (l, r): (&str, &str), operands: Option<(IntRange, IntRange)>, node: &MirExpr) -> String {
        let (ty, signed) = (int_ty(w), w.is_signed());
        let (zero_site, min_site) = if op == BinOp::Div { (SiteKind::DivZero, SiteKind::DivOverflow) } else { (SiteKind::RemZero, SiteKind::RemOverflow) };
        let nonzero = operands.is_some_and(|(_, b)| !b.contains(0)) || self.ll_certified(node, zero_site);
        let no_min_neg1 = operands.is_some_and(|(a, b)| !a.contains(w.min_val()) || !b.contains(-1)) || self.ll_certified(node, min_site);
        if !nonzero {
            let zero = self.assign(&format!("icmp eq {ty} {r}, 0"));
            self.trap_if(&zero, TRAP_DIV_ZERO);
        }
        if signed && !no_min_neg1 {
            let min = int_const(w.min_val(), &MirType::Int(w));
            let is_min = self.assign(&format!("icmp eq {ty} {l}, {min}"));
            let is_m1 = self.assign(&format!("icmp eq {ty} {r}, -1"));
            let both = self.assign(&format!("and i1 {is_min}, {is_m1}"));
            self.trap_if(&both, TRAP_OVERFLOW);
        }
        let unsigned = !signed || operands.is_some_and(|(a, b)| a.lo >= 0 && b.lo > 0);
        let instr = match (op, unsigned) {
            (BinOp::Div, false) => "sdiv",
            (BinOp::Div, true) => "udiv",
            (_, false) => "srem",
            (_, true) => "urem",
        };
        self.assign(&format!("{instr} {ty} {l}, {r}"))
    }

        // @sace-calls decimal_binop_plan
    fn decimal_binop(&mut self, op: BinOp, l: String, r: String) -> Result<String, LlvmError> {
        use crate::plan::{DecimalBinOp, DecimalCmp, decimal_binop_plan};
        let args = [l, r];
        match decimal_binop_plan(op) {
            Some(DecimalBinOp::Arith(symbol)) => {
                let out = self.rt(symbol, &args);
                self.check_rt_error();
                Ok(out)
            }
            Some(DecimalBinOp::DirectBool(symbol)) => Ok(self.rt(symbol, &args)),
            Some(DecimalBinOp::NotEq) => {
                let eq = self.rt("sal_rt_dec_eq", &args);
                Ok(self.bool_of(&format!("icmp eq i64 {eq}, 0")))
            }
            Some(DecimalBinOp::Cmp(cmp_op)) => {
                let cmp = self.rt("sal_rt_dec_cmp", &args);
                let test = match cmp_op {
                    DecimalCmp::Le => format!("icmp sle i64 {cmp}, 0"),
                    DecimalCmp::Gt => format!("icmp eq i64 {cmp}, 1"),
                    DecimalCmp::Ge => format!("icmp sge i64 {cmp}, 0"),
                };
                Ok(self.bool_of(&test))
            }
            None => self.err(format!("operator `{op}` is unsupported on Decimal")),
        }
    }

    // @sace-calls refine_on_edge
    /// Short-circuit `and` / `or`: the right operand is emitted under the ranges refined by the
    /// left operand's outcome on that edge (`true` for `and`, `false` for `or`).
    fn logical(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, LlvmError> {
        let l = self.scalar(lhs)?;
        let lb = self.assign(&format!("icmp ne i64 {l}, 0"));
        let from = self.cur.clone();
        let (rhs_l, merge) = (self.label("rhs"), self.label("logic"));
        let short = if op == BinOp::And {
            self.emit(&format!("br i1 {lb}, label %{rhs_l}, label %{merge}"));
            "0"
        } else {
            self.emit(&format!("br i1 {lb}, label %{merge}, label %{rhs_l}"));
            "1"
        };
        self.start_block(&rhs_l);
        let outer = self.ranges.clone();
        self.rcx.refine_on_edge(lhs, op == BinOp::And, &mut self.ranges);
        let r = self.scalar(rhs);
        self.ranges = outer;
        let r = r?;
        let rb = self.bool_of(&format!("icmp ne i64 {r}, 0"));
        let rhs_end = self.cur.clone();
        self.emit(&format!("br label %{merge}"));
        self.start_block(&merge);
        Ok(self.assign(&format!("phi i64 [ {short}, %{from} ], [ {rb}, %{rhs_end} ]")))
    }

    // @sace-calls float_to_int
    // @sace-calls int_cast
    /// Checked conversion of `v` from `src` to `dst` (`in_range`: an integer `v` is proved to
    /// fit `dst`, so no range guard is needed).
    pub fn cast(&mut self, v: &str, src: &MirType, dst: &MirType, in_range: bool) -> Result<String, LlvmError> {
        let (st, dt) = (llvm_ty(src), llvm_ty(dst));
        Ok(match (src, dst) {
            _ if src == dst => v.to_string(),
            (MirType::Int(sw), MirType::Int(dw)) => self.int_cast(v, *sw, *dw, in_range),
            (MirType::Int(sw), MirType::Float32 | MirType::Float64) => {
                let instr = if sw.is_signed() { "sitofp" } else { "uitofp" };
                self.assign(&format!("{instr} {st} {v} to {dt}"))
            }
            (MirType::Float32 | MirType::Float64, MirType::Int(dw)) => self.float_to_int(v, src, *dw, in_range),
            (MirType::Float32, MirType::Float64) => self.assign(&format!("fpext float {v} to double")),
            (MirType::Float64, MirType::Float32) => self.assign(&format!("fptrunc double {v} to float")),
            (MirType::Bool, MirType::Int(_)) => self.narrow_i64(v, dst),
            (MirType::Int(_), MirType::Bool) => self.bool_of(&format!("icmp ne {st} {v}, 0")),
            (MirType::Int(sw), MirType::Decimal) => {
                let wide = self.widen_i64(v, src);
                let sym = if *sw == IntWidth::UInt64 { "sal_rt_dec_from_u64" } else { "sal_rt_dec_from_int" };
                let h = self.rt(sym, &[wide]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Int(dw)) => {
                let (sym, from) =
                    if dw.is_signed() { ("sal_rt_dec_to_int", IntWidth::Int64) } else { ("sal_rt_dec_to_u64", IntWidth::UInt64) };
                let raw = self.rt(sym, &[v.to_string()]);
                self.check_rt_error();
                self.int_cast(&raw, from, *dw, false)
            }
            (MirType::Float32 | MirType::Float64, MirType::Decimal) => {
                let wide = if *src == MirType::Float32 { self.assign(&format!("fpext float {v} to double")) } else { v.to_string() };
                let h = self.rt("sal_rt_dec_from_f64", &[wide]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Float32 | MirType::Float64) => {
                let d = self.rt("sal_rt_dec_to_f64", &[v.to_string()]);
                if *dst == MirType::Float32 { self.assign(&format!("fptrunc double {d} to float")) } else { d }
            }
            _ if src.same_layout(dst) => v.to_string(),
            _ => return self.err(format!("unsupported cast from {src:?} to {dst:?}")),
        })
    }

    fn int_cast(&mut self, v: &str, sw: IntWidth, dw: IntWidth, in_range: bool) -> String {
        let (st, dt) = (int_ty(sw), int_ty(dw));
        if sw == dw || (sw.bit_width() == dw.bit_width() && (in_range || IntWidth::can_widen(sw, dw))) {
            return v.to_string();
        }
        if IntWidth::can_widen(sw, dw) || (in_range && sw.bit_width() < dw.bit_width()) {
            let ext = if sw.is_signed() { "sext" } else { "zext" };
            return self.assign(&format!("{ext} {st} {v} to {dt}"));
        }
        if in_range {
            return self.assign(&format!("trunc {st} {v} to {dt}"));
        }
        if sw.is_signed() {
            let min = dw.min_val();
            let lo = self.assign(&format!("icmp slt {st} {v}, {min}"));
            self.trap_if(&lo, TRAP_CAST);
        }
        if !sw.is_signed() || dw.bit_width() < sw.bit_width() {
            let max = dw.max_val();
            let pred = if sw.is_signed() { "sgt" } else { "ugt" };
            let hi = self.assign(&format!("icmp {pred} {st} {v}, {max}"));
            self.trap_if(&hi, TRAP_CAST);
        }
        match sw.bit_width().cmp(&dw.bit_width()) {
            std::cmp::Ordering::Less => self.assign(&format!("zext {st} {v} to {dt}")),
            std::cmp::Ordering::Greater => self.assign(&format!("trunc {st} {v} to {dt}")),
            std::cmp::Ordering::Equal => v.to_string(),
        }
    }

    // @sace-calls float_to_int_bounds_f32
    // @sace-calls float_to_int_bounds_f64
    /// `fptosi` / `fptoui` of `v`, guarded against NaN and out-of-range values unless `in_range`.
    fn float_to_int(&mut self, v: &str, src: &MirType, dw: IntWidth, in_range: bool) -> String {
        let instr = if dw.is_signed() { "fptosi" } else { "fptoui" };
        if in_range {
            return self.assign(&format!("{instr} {} {v} to {}", llvm_ty(src), int_ty(dw)));
        }
        let (lo_inclusive, lo, hi) = if *src == MirType::Float32 {
            let bounds = float_to_int_bounds_f32(dw);
            (bounds.lo_inclusive, f64::from(bounds.lo), f64::from(bounds.hi))
        } else {
            let bounds = float_to_int_bounds_f64(dw);
            (bounds.lo_inclusive, bounds.lo, bounds.hi)
        };
        let ft = llvm_ty(src);
        let pred = if lo_inclusive { "oge" } else { "ogt" };
        let lo_ok = self.assign(&format!("fcmp {pred} {ft} {v}, {}", float_const(lo)));
        let hi_ok = self.assign(&format!("fcmp olt {ft} {v}, {}", float_const(hi)));
        let ok = self.assign(&format!("and i1 {lo_ok}, {hi_ok}"));
        let bad = self.assign(&format!("xor i1 {ok}, true"));
        self.trap_if(&bad, TRAP_CAST);
        self.assign(&format!("{instr} {ft} {v} to {}", int_ty(dw)))
    }
}

pub(super) fn checked_integer_op(e: &mut FnEmitter<'_>, intrinsic: &str, ty: &str, l: &str, r: &str) -> String {
    let pair = format!("{{ {ty}, i1 }}");
    e.st.declare(intrinsic, &pair, &format!("{ty}, {ty}"));
    let res = e.assign(&format!("call {pair} @\"{intrinsic}\"({ty} {l}, {ty} {r})"));
    let value = e.assign(&format!("extractvalue {pair} {res}, 0"));
    let overflow = e.assign(&format!("extractvalue {pair} {res}, 1"));
    e.trap_if(&overflow, TRAP_OVERFLOW);
    value
}

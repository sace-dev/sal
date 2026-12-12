//! Checked arithmetic, comparisons, short-circuit logic, and checked casts in LLVM IR.
//!
//! Integer `add`/`sub`/`mul` use `llvm.{s,u}{add,sub,mul}.with.overflow.iN`; division guards
//! `b == 0` (`TRAP_DIV_ZERO`) and signed `MIN / -1` / `MIN % -1` (`TRAP_OVERFLOW`), and a signed
//! division of range-proved `a >= 0` by `b > 0` is unsigned (`udiv` / `urem`);
//! narrowing and float-to-int casts guard range, NaN, and infinity.
//! Every failure branches to the shared `@.sal.trap(code)` stub. A guard is omitted only when
//! the sound operand ranges of [`super::range`] prove it can never fire (the operation is then
//! emitted with `nsw` / `nuw`, or as a plain `trunc` / `sext` / `zext` for casts), or when the
//! proofs certify its site (see [`super::elide_body`]: the plain wrapping instruction).

use super::expr::{float_const, int_const};
use super::func::FnEmitter;
use super::range::{IntRange, binop_range};
use super::{LlvmError, llvm_ty};
use crate::jit::checked_cast::{float_to_int_bounds_f32, float_to_int_bounds_f64};
use sal_mir::mir::{MirExpr, MirType, SiteKind, TRAP_CAST, TRAP_DIV_ZERO, TRAP_OVERFLOW};
use cranelift_codegen::ir::condcodes::FloatCC;
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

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
                let r = self.rt_call("i64", "sal_rt_dec_neg", &[("i64", v)]);
                self.check_rt_error();
                Ok(r)
            }
            (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => Ok(self.assign(&format!("fneg {ty} {v}"))),
            (UnaryOp::Neg, MirType::Int(w)) if w.is_signed() => {
                if self.expr_range(operand).is_some_and(|r| r.lo > w.min_val()) {
                    return Ok(self.assign(&format!("sub nsw {ty} 0, {v}")));
                }
                if proved {
                    return Ok(self.assign(&format!("sub {ty} 0, {v}")));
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
            && self.ll_proved(lhs, SiteKind::SubOverflow)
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
    // @sace-calls ll_proved
    // @sace-calls int_divrem
    /// Integer `op` on `l` / `r` (expression `node`); `operands` are their proved ranges when
    /// known. A check the proofs certify for `node` is dropped: the plain wrapping instruction
    /// equals the checked one whenever it cannot fault (no `nsw` / `nuw`, so never poison).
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
                if operands.and_then(|(a, b)| binop_range(op, a, b)).is_some_and(|out| out.fits(w)) {
                    let no_wrap = if signed { "nsw" } else { "nuw" };
                    return Ok(self.assign(&format!("{base} {no_wrap} {ty} {l}, {r}")));
                }
                let site = match op {
                    BinOp::Add => SiteKind::AddOverflow,
                    BinOp::Sub => SiteKind::SubOverflow,
                    _ => SiteKind::MulOverflow,
                };
                if self.ll_proved(node, site) {
                    return Ok(self.assign(&format!("{base} {ty} {l}, {r}")));
                }
                let intrinsic = format!("llvm.{}{base}.with.overflow.{ty}", if signed { 's' } else { 'u' });
                let pair = format!("{{ {ty}, i1 }}");
                self.st.declare(&intrinsic, &pair, &format!("{ty}, {ty}"));
                let res = self.assign(&format!("call {pair} @\"{intrinsic}\"({ty} {l}, {ty} {r})"));
                let value = self.assign(&format!("extractvalue {pair} {res}, 0"));
                let overflow = self.assign(&format!("extractvalue {pair} {res}, 1"));
                self.trap_if(&overflow, TRAP_OVERFLOW);
                Ok(value)
            }
            BinOp::Div | BinOp::Rem => Ok(self.int_divrem(op, w, (l, r), operands, node)),
            _ => self.err(format!("unsupported integer operator `{op}`")),
        }
    }

    // @sace-calls contains
    // @sace-calls ll_proved
    /// Integer `/` / `%` of expression `node`: the zero guard (`TRAP_DIV_ZERO`) and the signed
    /// `MIN / -1` guard (`TRAP_OVERFLOW`) are omitted when the operand ranges or the proofs rule
    /// them out. A signed division whose ranges prove `lhs >= 0` and `rhs > 0` (so neither guard
    /// can fire) is emitted as unsigned `udiv` / `urem`: truncating signed and unsigned division
    /// agree on such operands, and the unsigned form needs no sign fix-up (a power-of-two `%`
    /// becomes one mask, a constant divisor one unsigned magic multiply).
    fn int_divrem(&mut self, op: BinOp, w: IntWidth, (l, r): (&str, &str), operands: Option<(IntRange, IntRange)>, node: &MirExpr) -> String {
        let (ty, signed) = (int_ty(w), w.is_signed());
        let (zero_site, min_site) = if op == BinOp::Div { (SiteKind::DivZero, SiteKind::DivOverflow) } else { (SiteKind::RemZero, SiteKind::RemOverflow) };
        let nonzero = operands.is_some_and(|(_, b)| !b.contains(0)) || self.ll_proved(node, zero_site);
        let no_min_neg1 = operands.is_some_and(|(a, b)| !a.contains(w.min_val()) || !b.contains(-1)) || self.ll_proved(node, min_site);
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

    fn decimal_binop(&mut self, op: BinOp, l: String, r: String) -> Result<String, LlvmError> {
        let args = [("i64", l), ("i64", r)];
        let symbol = match op {
            BinOp::Add => "sal_rt_dec_add",
            BinOp::Sub => "sal_rt_dec_sub",
            BinOp::Mul => "sal_rt_dec_mul",
            BinOp::Eq => return Ok(self.rt_call("i64", "sal_rt_dec_eq", &args)),
            BinOp::Lt => return Ok(self.rt_call("i64", "sal_rt_dec_lt", &args)),
            BinOp::Ne => {
                let eq = self.rt_call("i64", "sal_rt_dec_eq", &args);
                return Ok(self.bool_of(&format!("icmp eq i64 {eq}, 0")));
            }
            BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cmp = self.rt_call("i64", "sal_rt_dec_cmp", &args);
                let test = match op {
                    BinOp::Le => format!("icmp sle i64 {cmp}, 0"),
                    BinOp::Gt => format!("icmp eq i64 {cmp}, 1"),
                    _ => format!("icmp sge i64 {cmp}, 0"),
                };
                return Ok(self.bool_of(&test));
            }
            _ => return self.err(format!("operator `{op}` is unsupported on Decimal")),
        };
        let out = self.rt_call("i64", symbol, &args);
        self.check_rt_error();
        Ok(out)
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
                let h = self.rt_call("i64", sym, &[("i64", wide)]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Int(dw)) => {
                let (sym, from) =
                    if dw.is_signed() { ("sal_rt_dec_to_int", IntWidth::Int64) } else { ("sal_rt_dec_to_u64", IntWidth::UInt64) };
                let raw = self.rt_call("i64", sym, &[("i64", v.to_string())]);
                self.check_rt_error();
                self.int_cast(&raw, from, *dw, false)
            }
            (MirType::Float32 | MirType::Float64, MirType::Decimal) => {
                let wide = if *src == MirType::Float32 { self.assign(&format!("fpext float {v} to double")) } else { v.to_string() };
                let h = self.rt_call("i64", "sal_rt_dec_from_f64", &[("double", wide)]);
                self.check_rt_error();
                h
            }
            (MirType::Decimal, MirType::Float32 | MirType::Float64) => {
                let d = self.rt_call("double", "sal_rt_dec_to_f64", &[("i64", v.to_string())]);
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
        let v64 = self.widen_i64(v, &MirType::Int(sw));
        let max = int_const(dw.max_val(), &MirType::Int(IntWidth::Int64));
        let bad = match (sw.is_signed(), dw.is_signed()) {
            (true, true) => {
                let min = int_const(dw.min_val(), &MirType::Int(IntWidth::Int64));
                let lo = self.assign(&format!("icmp slt i64 {v64}, {min}"));
                let hi = self.assign(&format!("icmp sgt i64 {v64}, {max}"));
                self.assign(&format!("or i1 {lo}, {hi}"))
            }
            (false, _) => self.assign(&format!("icmp ugt i64 {v64}, {max}")),
            (true, false) => {
                let neg = self.assign(&format!("icmp slt i64 {v64}, 0"));
                if dw.max_val() < sw.max_val() {
                    let hi = self.assign(&format!("icmp sgt i64 {v64}, {max}"));
                    self.assign(&format!("or i1 {neg}, {hi}"))
                } else {
                    neg
                }
            }
        };
        self.trap_if(&bad, TRAP_CAST);
        if dw.bit_width() < 64 { self.assign(&format!("trunc i64 {v64} to {dt}")) } else { v64 }
    }

    /// `fptosi` / `fptoui` of `v`, guarded against NaN and out-of-range values unless `in_range`.
    fn float_to_int(&mut self, v: &str, src: &MirType, dw: IntWidth, in_range: bool) -> String {
        let instr = if dw.is_signed() { "fptosi" } else { "fptoui" };
        if in_range {
            return self.assign(&format!("{instr} {} {v} to {}", llvm_ty(src), int_ty(dw)));
        }
        let (cc, lo, hi) = if *src == MirType::Float32 {
            let (cc, lo, hi) = float_to_int_bounds_f32(dw);
            (cc, f64::from(lo), f64::from(hi))
        } else {
            float_to_int_bounds_f64(dw)
        };
        let ft = llvm_ty(src);
        let pred = if cc == FloatCC::GreaterThan { "ogt" } else { "oge" };
        let lo_ok = self.assign(&format!("fcmp {pred} {ft} {v}, {}", float_const(lo)));
        let hi_ok = self.assign(&format!("fcmp olt {ft} {v}, {}", float_const(hi)));
        let ok = self.assign(&format!("and i1 {lo_ok}, {hi_ok}"));
        let bad = self.assign(&format!("xor i1 {ok}, true"));
        self.trap_if(&bad, TRAP_CAST);
        self.assign(&format!("{instr} {ft} {v} to {}", int_ty(dw)))
    }
}

//! If-convert only diamonds whose two values are safe at the common predecessor.
//! MIR represents expression branches as assignments to a shared temporary.

use super::FnEmitter;
use crate::llvm::{LlvmError, expr::zero_const, llvm_ty, range, ret_llvm, scalar_llvm};
use sal_core::ast::{BinOp, UnaryOp};
use sal_mir::mir::{MirArm, MirChoice, MirDecFrame, MirExpr, MirExprKind, MirField, MirPattern, MirStmt, MirType};

fn register(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(_) | MirType::Bool | MirType::Float32 | MirType::Float64)
}

fn direct_load(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) => true,
        MirExprKind::Field { base, .. } => direct_load(base),
        _ => false,
    }
}

/// No edge refinements or site proofs here: they may only hold on the taken arm.
/// In particular, never speculate checked arithmetic, casts, shifts or indexing.
fn pure_scalar(e: &MirExpr) -> bool {
    register(&e.ty) && match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero => true,
        MirExprKind::Unary { op: UnaryOp::Not | UnaryOp::BitNot, operand } => pure_scalar(operand),
        MirExprKind::Binary {
            op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor,
            lhs, rhs,
        } => pure_scalar(lhs) && pure_scalar(rhs),
        _ => direct_load(e),
    }
}

/// Structural Option layout: one empty case and one register payload.
fn option_layout(choice: &MirChoice) -> Option<(i64, &MirField)> {
    let [a, b] = choice.variants.as_slice() else { return None };
    let full = if a.fields.is_empty() { b } else if b.fields.is_empty() { a } else { return None };
    let [field] = full.fields.as_slice() else { return None };
    (choice.size <= 16 && register(&field.ty)).then_some((full.tag, field))
}

fn pure_option(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Variant { fields, .. } => fields.iter().all(|(_, v)| pure_scalar(v)),
        _ => direct_load(e),
    }
}

impl FnEmitter<'_> {
    /// Common cleanup and exit for ordinary and selected return values.
    // @sace-calls keep_decimals
    pub(super) fn finish_return(&mut self, present: bool, ret_val: &str) {
        let f = self.f;
        if let Some(mark) = self.dec_mark.clone() {
            for name in &f.keep_decimals {
                if let Some((addr, ty)) = self.locals.get(name).cloned() {
                    self.keep_decimals(&addr, &ty);
                }
            }
            if let (true, Some(sret)) = (present, self.sret.clone()) {
                self.keep_decimals(&sret, &f.ret);
            }
            let keep = if f.dec_frame == MirDecFrame::KeepReturn && present { ret_val.to_owned() } else { "-1".to_string() };
            self.rt_call("i64", "sal_rt_dec_release_from", &[("i64", mark), ("i64", keep)]);
        }
        if self.small_ret.is_some() { self.emit("br label %small_return"); }
        else { self.emit(&format!("ret {} {ret_val}", ret_llvm(&f.ret, false))); }
        self.terminated = true;
    }

    fn choose(&mut self, cond: &str, ty: &str, a: &str, b: &str) -> String {
        self.assign(&format!("select i1 {cond}, {ty} {a}, {ty} {b}"))
    }

    fn option_lanes(&mut self, e: &MirExpr, full: i64, field: &MirField) -> Result<(String, String), LlvmError> {
        let zero = zero_const(&field.ty);
        if let MirExprKind::Variant { tag, fields, .. } = &e.kind {
            let value = match fields.first() {
                Some((_, v)) => self.scalar(v)?,
                None => zero.to_owned(),
            };
            return Ok((tag.to_string(), value));
        }
        let base = self.agg_ptr(e)?;
        let tag = self.ll_load_tag(&e.ty, &base);
        let at = self.gep(&base, field.offset);
        let raw = self.load(&field.ty, &at);
        // The inactive lane is addressable but may be uninitialized. Never propagate it.
        let active = self.assign(&format!("icmp eq i64 {tag}, {full}"));
        let value = self.choose(&active, llvm_ty(&field.ty), &raw, zero);
        Ok((tag, value))
    }

    fn select_option(&mut self, c: &str, a: &MirExpr, b: &MirExpr, dst: &str, choice: &MirChoice) -> Result<(), LlvmError> {
        let Some((full, field)) = option_layout(choice) else { return self.err("expected small option") };
        let (ta, va) = self.option_lanes(a, full, field)?;
        let (tb, vb) = self.option_lanes(b, full, field)?;
        let tag = self.choose(c, "i64", &ta, &tb);
        let val = self.choose(c, llvm_ty(&field.ty), &va, &vb);
        let t = scalar_llvm(choice.tag_repr());
        let tag = if t == "i64" { tag } else { self.assign(&format!("trunc i64 {tag} to {t}")) };
        self.emit(&format!("store {t} {tag}, ptr {dst}, align {}", choice.tag_bytes));
        let at = self.gep(dst, field.offset);
        self.store(&field.ty, &val, &at);
        Ok(())
    }

    pub(super) fn select_if(&mut self, cond: &MirExpr, yes: &[MirStmt], no: &[MirStmt], rest: &[MirStmt]) -> Result<bool, LlvmError> {
        let (place, a, b) = match (yes, no) {
            ([MirStmt::Assign { place, value: a }], [MirStmt::Assign { place: other, value: b }])
                if place == other && place.fields.is_empty() => (Some(place), a, b),
            ([MirStmt::Return(Some(a))], [MirStmt::Return(Some(b))]) => (None, a, b),
            ([MirStmt::Return(Some(a))], []) => {
                let Some(MirStmt::Return(Some(b))) = rest.first() else { return Ok(false) };
                (None, a, b)
            }
            _ => return Ok(false),
        };
        if a.ty != b.ty { return Ok(false); }
        let choice = match &a.ty {
            MirType::Choice(name) if pure_option(a) && pure_option(b) => {
                let Some(ch) = self.mir.choices.get(name).filter(|ch| option_layout(ch).is_some()) else { return Ok(false) };
                Some(ch)
            }
            _ if pure_scalar(a) && pure_scalar(b) => None,
            _ => return Ok(false),
        };
        let c = self.cond_i1(cond)?;
        let addr = match place {
            Some(p) => Some(self.place_addr(p)?.0),
            None => self.sret.clone(),
        };
        let result = if let Some(ch) = choice {
            let Some(dst) = addr.as_ref() else { return self.err("missing option destination") };
            self.select_option(&c, a, b, dst, ch)?;
            "0".to_owned()
        } else {
            let x = self.scalar(a)?;
            let y = self.scalar(b)?;
            let v = self.choose(&c, llvm_ty(&a.ty), &x, &y);
            if let Some(dst) = addr { self.store(&a.ty, &v, &dst); }
            v
        };
        if let Some(p) = place {
            let mut other = self.ranges.clone();
            self.rcx.assign(&mut self.ranges, p, a);
            self.rcx.assign(&mut other, p, b);
            self.ranges = range::join_env(&self.ranges, &other);
        } else {
            self.finish_return(true, &result);
        }
        Ok(true)
    }

    /// Monomorphization expands isSome/isNone to a variant test and a wildcard.
    pub(in crate::llvm) fn select_tag_test(&mut self, disc: &str, arms: &[MirArm]) -> Result<bool, LlvmError> {
        let [yes, no] = arms else { return Ok(false) };
        let MirPattern::Variant { tag, .. } = yes.pattern else { return Ok(false) };
        if !matches!(no.pattern, MirPattern::Wildcard) { return Ok(false); }
        let [MirStmt::Assign { place, value: a }] = yes.body.as_slice() else { return Ok(false) };
        let [MirStmt::Assign { place: p, value: b }] = no.body.as_slice() else { return Ok(false) };
        if place != p || !place.fields.is_empty() || !matches!(a.kind, MirExprKind::Bool(true))
            || !matches!(b.kind, MirExprKind::Bool(false)) { return Ok(false); }
        let (addr, ty) = self.place_addr(place)?;
        let test = self.assign(&format!("icmp eq i64 {disc}, {tag}"));
        let v = self.assign(&format!("zext i1 {test} to i64"));
        self.store(&ty, &v, &addr);
        range::forget_root(&mut self.ranges, &place.local);
        Ok(true)
    }
}

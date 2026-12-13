//! If-convert only diamonds whose two values are safe at the common predecessor.
//! MIR represents expression branches as assignments to a shared temporary.

use super::FnEmitter;
use crate::llvm::{LlvmError, expr::zero_const, llvm_ty, range, ret_llvm, scalar_llvm};
use sal_core::ast::{BinOp, UnaryOp};
use sal_mir::mir::{MirArm, MirChoice, MirDecFrame, MirExpr, MirExprKind, MirField, MirPattern, MirStmt, MirType};

#[path = "select_tail.rs"]
mod select_tail;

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

/// Validate the entire tree before speculating it. Only wrapping instructions
/// can use a proof that holds on the taken edge but not at the predecessor.
fn pure_scalar(cx: &FnEmitter<'_>, env: &range::RangeEnv, e: &MirExpr) -> bool {
    use sal_mir::mir::SiteKind;
    let pure = |x| pure_scalar(cx, env, x);
    register(&e.ty) && match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero => true,
        MirExprKind::Unary { op: UnaryOp::Not | UnaryOp::BitNot, operand } => pure(operand),
        MirExprKind::BitCount(_, operand) => pure(operand),
        MirExprKind::Rotate { value, count, .. } => pure(value)
            && matches!((&count.kind, &value.ty), (MirExprKind::Int(n), MirType::Int(w)) if (0..i128::from(w.bit_width())).contains(n)),
        MirExprKind::Cast(inner) => pure(inner)
            && e.ty.int_width().is_some_and(|dw| cx.rcx.eval(inner, env).is_some_and(|r| r.fits(dw))),
        MirExprKind::Binary { op, lhs, rhs } if pure(lhs) && pure(rhs) => match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => true,
            BinOp::Shl | BinOp::Shr => matches!((&rhs.kind, &lhs.ty), (MirExprKind::Int(n), MirType::Int(w))
                if (0..i128::from(w.bit_width())).contains(n)),
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let MirType::Int(w) = e.ty else { return false };
                let site = match op {
                    BinOp::Add => SiteKind::AddOverflow,
                    BinOp::Sub => SiteKind::SubOverflow,
                    _ => SiteKind::MulOverflow,
                };
                cx.ll_proved(e, site) || cx.rcx.eval(lhs, env).zip(cx.rcx.eval(rhs, env))
                    .and_then(|(l, r)| range::binop_range(*op, l, r)).is_some_and(|out| out.fits(w))
            }
            _ => false,
        },
        _ => direct_load(e),
    }
}

/// Structural Option layout: one empty case and one register payload.
fn option_layout(choice: &MirChoice) -> Option<(i64, &MirField)> {
    let [a, b] = choice.variants.as_slice() else { return None };
    let full = if a.fields.is_empty() { b } else if b.fields.is_empty() { a } else { return None };
    let [field] = full.fields.as_slice() else { return None };
    (choice.size <= 32 && register(&field.ty)).then_some((full.tag, field))
}

fn pure_option(cx: &FnEmitter<'_>, env: &range::RangeEnv, e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Variant { fields, .. } => fields.iter().all(|(_, v)| pure_scalar(cx, env, v)),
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

    fn contains_option(&self, ty: &MirType) -> bool {
        match ty {
            MirType::Choice(n) => self.mir.choices.get(n).and_then(option_layout).is_some(),
            MirType::Record(n) => self.mir.records.get(n)
                .is_some_and(|r| r.fields.iter().any(|f| self.contains_option(&f.ty))),
            _ => false,
        }
    }

    /// Restore the local invariant after raw transfers. Never follow views or
    /// descend into variant storage: those projections are not trusted.
    pub(in crate::llvm) fn normalize_options(&mut self, dst: &str, ty: &MirType) {
        match ty {
            MirType::Record(name) => {
                if let Some(record) = self.mir.records.get(name) {
                    for field in &record.fields {
                        if self.contains_option(&field.ty) {
                            let at = self.gep(dst, field.offset);
                            self.normalize_options(&at, &field.ty);
                        }
                    }
                }
            }
            MirType::Choice(_) => { self.copy_register_fields(dst, dst, ty, false); }
            _ => {}
        }
    }

    pub(in crate::llvm) fn normalized_option_local(&self, e: &MirExpr) -> bool {
        if let MirExprKind::Field { base, .. } = &e.kind {
            return matches!(base.ty, MirType::Record(_)) && self.normalized_option_local(base);
        }
        let MirExprKind::Local(n) = &e.kind else { return false };
        !self.rcx.is_escaped(n) && self.f.params.iter().find(|p| p.name == *n)
            .is_none_or(|p| self.internal_only && p.mode != super::ParamMode::Edit)
    }

    /// A SAL caller can forward a foreign parameter or borrow a projected element.
    /// Snapshot those options with normalized lanes, without changing the original.
    pub(in crate::llvm) fn internal_choice_arg(&mut self, e: &MirExpr) -> Result<String, LlvmError> {
        if self.normalized_option_local(e) || !self.contains_option(&e.ty) {
            return self.agg_ptr(e);
        }
        let slot = self.alloca(&e.ty);
        self.agg_into(e, &slot)?;
        Ok(slot)
    }

    // @sace-calls load_option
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
        let normalized = self.normalized_option_local(e);
        Ok(self.load_option(&base, &e.ty, full, field, normalized))
    }

    fn load_option(&mut self, base: &str, ty: &MirType, full: i64, field: &MirField, normalized: bool) -> (String, String) {
        let tag = self.ll_load_tag(ty, base);
        let at = self.gep(base, field.offset);
        let raw = self.load(&field.ty, &at);
        if normalized { return (tag, raw); }
        // The inactive lane is addressable but may be uninitialized. Never propagate it.
        let active = self.assign(&format!("icmp eq i64 {tag}, {full}"));
        let value = self.choose(&active, llvm_ty(&field.ty), &raw, zero_const(&field.ty));
        (tag, value)
    }

    /// Share lane semantics with if-conversion, including an explicit zero for None.
    pub(in crate::llvm) fn materialize_option(&mut self, e: &MirExpr, dst: &str) -> Result<bool, LlvmError> {
        if !matches!(e.kind, MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::Variant { .. }) { return Ok(false); }
        let MirType::Choice(name) = &e.ty else { return Ok(false) };
        let Some(choice) = self.mir.choices.get(name) else { return Ok(false) };
        let Some((full, field)) = option_layout(choice) else { return Ok(false) };
        let (tag, value) = self.option_lanes(e, full, field)?;
        self.store_option(dst, choice, field, tag, &value);
        Ok(true)
    }

    fn select_option(&mut self, c: &str, a: &MirExpr, b: &MirExpr, dst: &str, choice: &MirChoice) -> Result<(), LlvmError> {
        let Some((full, field)) = option_layout(choice) else { return self.err("expected small option") };
        let (ta, va) = self.option_lanes(a, full, field)?;
        let (tb, vb) = self.option_lanes(b, full, field)?;
        let tag = self.choose(c, "i64", &ta, &tb);
        let val = self.choose(c, llvm_ty(&field.ty), &va, &vb);
        // @sace-calls store_option
        self.store_option(dst, choice, field, tag, &val);
        Ok(())
    }

    // @sace-calls integer_extrema
    // @sace-calls select_if_tail
    pub(super) fn select_if(&mut self, cond: &MirExpr, yes: &[MirStmt], no: &[MirStmt], rest: &[MirStmt]) -> Result<bool, LlvmError> {
        let (place, a, b) = match (yes, no) {
            ([MirStmt::Assign { place, value: a }], [MirStmt::Assign { place: other, value: b }])
                if place == other && place.fields.is_empty() => (Some(place), a, b),
            ([MirStmt::Return(Some(a))], [MirStmt::Return(Some(b))]) => (None, a, b),
            ([MirStmt::Return(Some(a))], []) => {
                let Some(MirStmt::Return(Some(b))) = rest.first() else { return self.select_if_tail(cond, yes, no, rest) };
                (None, a, b)
            }
            _ => return self.select_if_tail(cond, yes, no, rest),
        };
        if a.ty != b.ty { return Ok(false); }
        let mut left = self.ranges.clone();
        let mut right = self.ranges.clone();
        self.rcx.refine_on_edge(cond, true, &mut left);
        self.rcx.refine_on_edge(cond, false, &mut right);
        let choice = match &a.ty {
            MirType::Choice(name) if pure_option(self, &left, a) && pure_option(self, &right, b) => {
                // All targets return <=32B flat options in SSA registers, so keep wide option select branchless.
                let Some(ch) = self.mir.choices.get(name).filter(|ch| ch.size <= 32 && option_layout(ch).is_some())
                    else { return Ok(false) };
                Some(ch)
            }
            _ if pure_scalar(self, &left, a) && pure_scalar(self, &right, b) => None,
            _ => return Ok(false),
        };
        let extrema = self.integer_extrema(cond, a, b)?;
        let c = if extrema.is_some() { String::new() } else { self.cond_i1(cond)? };
        self.selecting = true;
        let addr = match place {
            Some(p) => Some(self.place_addr(p)?.0),
            None => self.sret.clone(),
        };
        let result = if let Some(ch) = choice {
            let Some(dst) = addr.as_ref() else { return self.err("missing option destination") };
            self.select_option(&c, a, b, dst, ch)?;
            "0".to_owned()
        } else {
            let v = if let Some(v) = extrema { v } else {
                let x = self.scalar(a)?;
                let y = self.scalar(b)?;
                self.choose(&c, llvm_ty(&a.ty), &x, &y)
            };
            if let Some(dst) = addr { self.store(&a.ty, &v, &dst); }
            v
        };
        self.selecting = false;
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

    /// Recognize only identity payload arms and literal zero defaults. The
    /// monomorphizer rebinds a literal to preserve its contextual integer width.
    pub(in crate::llvm) fn select_zero_default(&mut self, e: &MirExpr, base: &str, arms: &[MirArm]) -> Result<bool, LlvmError> {
        let MirType::Choice(name) = &e.ty else { return Ok(false) };
        let Some((full, field)) = self.mir.choices.get(name).and_then(option_layout) else { return Ok(false) };
        let [some, none] = arms else { return Ok(false) };
        let MirPattern::Variant { tag, bindings, .. } = &some.pattern else { return Ok(false) };
        let [binding] = bindings.as_slice() else { return Ok(false) };
        if *tag != full || binding.field != field.name
            || !matches!(none.pattern, MirPattern::Variant { tag, .. } if tag != full) {
            return Ok(false);
        }
        let Some((last, prefix)) = none.body.split_last() else { return Ok(false) };
        let (place, a, b) = match (some.body.as_slice(), last) {
            ([MirStmt::Assign { place, value: a }], MirStmt::Assign { place: other, value: b })
                if place == other && place.fields.is_empty() && place.local != binding.local => (Some(place), a, b),
            ([MirStmt::Return(Some(a))], MirStmt::Return(Some(b))) => (None, a, b),
            _ => return Ok(false),
        };
        let zero = match prefix {
            [] => b,
            [MirStmt::Let { name, value, .. }] if matches!(&b.kind, MirExprKind::Local(n) if n == name)
                && place.is_none_or(|p| p.local != *name) => value,
            _ => return Ok(false),
        };
        if !matches!(&a.kind, MirExprKind::Local(n) if *n == binding.local)
            || !matches!(zero.kind, MirExprKind::Int(0) | MirExprKind::Bool(false))
            || zero.ty != field.ty || a.ty != field.ty { return Ok(false); }
        let val = if self.normalized_option_local(e) {
            let at = self.gep(base, field.offset);
            self.load(&field.ty, &at)
        } else {
            self.load_option(base, &e.ty, full, field, false).1
        };
        if let Some(p) = place {
            let (addr, ty) = self.place_addr(p)?;
            self.store(&ty, &val, &addr);
            range::forget_root(&mut self.ranges, &p.local);
        } else {
            self.finish_return(true, &val);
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
    /// Snapshot live lanes before writing, including for self-assignment.
    pub(crate) fn copy_register_fields(&mut self, dst: &str, src: &str, ty: &MirType, normalized: bool) -> bool {
        let mir = self.mir;
        match ty {
            MirType::Choice(name) => {
                let Some(choice) = mir.choices.get(name) else { return false };
                let Some((full, field)) = option_layout(choice) else { return false };
                let (tag, value) = self.load_option(src, ty, full, field, normalized);
                self.store_option(dst, choice, field, tag, &value);
            }
            MirType::Record(name) => {
                let Some(record) = mir.records.get(name) else { return false };
                if record.fields.len() > 4 || !record.fields.iter().all(|f| register(&f.ty)) {
                    return false;
                }
                let mut lanes = Vec::new();
                for field in &record.fields {
                    let at = self.gep(src, field.offset);
                    lanes.push((field, self.load(&field.ty, &at)));
                }
                for (field, value) in lanes {
                    let at = self.gep(dst, field.offset);
                    self.store(&field.ty, &value, &at);
                }
            }
            _ => return false,
        }
        true
    }
    /// Recognize both arm orders, including the monomorphized min/max helpers.
    /// Only fold leaves: a checked condition must never disappear on an arm proof.
    fn integer_extrema(&mut self, cond: &MirExpr, a: &MirExpr, b: &MirExpr) -> Result<Option<String>, LlvmError> {
        let MirExprKind::Binary { op, lhs, rhs } = &cond.kind else { return Ok(None) };
        let MirType::Int(w) = a.ty else { return Ok(None) };
        let leaf = |e: &MirExpr| direct_load(e) || matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Zero);
        if !leaf(a) || !leaf(b) { return Ok(None); }
        let less = match op {
            BinOp::Lt | BinOp::Le => true,
            BinOp::Gt | BinOp::Ge => false,
            _ => return Ok(None),
        };
        let min = if **lhs == *a && **rhs == *b { less }
            else if **lhs == *b && **rhs == *a { !less }
            else { return Ok(None) };
        let sign = if w.is_signed() { "s" } else { "u" };
        let op = if min { "min" } else { "max" };
        let ty = llvm_ty(&a.ty);
        let name = format!("llvm.{sign}{op}.{ty}");
        self.st.declare(&name, ty, &format!("{ty}, {ty}"));
        let x = self.scalar(a)?;
        let y = self.scalar(b)?;
        Ok(Some(self.assign(&format!("call {ty} @\"{name}\"({ty} {x}, {ty} {y})"))))
    }
    fn store_option(&mut self, dst: &str, choice: &MirChoice, field: &MirField, tag: String, val: &str) {
        let t = scalar_llvm(choice.tag_repr());
        let tag = if t == "i64" { tag } else { self.assign(&format!("trunc i64 {tag} to {t}")) };
        self.emit(&format!("store {t} {tag}, ptr {dst}, align {}", choice.tag_bytes));
        let at = self.gep(dst, field.offset);
        self.store(&field.ty, val, &at);
    }
    /// Small literal tables with a final default, lowered in reverse for first-match priority.
    pub(in crate::llvm) fn select_literal_match(&mut self, disc: &str, ty: &MirType, arms: &[MirArm]) -> Result<bool, LlvmError> {
        if !(2..=5).contains(&arms.len()) || !matches!(ty, MirType::Int(_) | MirType::Bool) {
            return Ok(false);
        }
        let mut rows = Vec::new();
        let mut target = None;
        for (i, arm) in arms.iter().enumerate() {
            let key = match arm.pattern {
                MirPattern::Int(n) => n,
                MirPattern::Bool(b) => i128::from(b),
                MirPattern::Wildcard if i + 1 == arms.len() => 0,
                _ => return Ok(false),
            };
            let (place, value) = match arm.body.as_slice() {
                [MirStmt::Assign { place, value }] if place.fields.is_empty() => (Some(place), value),
                [MirStmt::Return(Some(value))] => (None, value),
                _ => return Ok(false),
            };
            if i > 0 && place != target { return Ok(false); }
            target = place;
            let literal = |e: &MirExpr| matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Bool(_) | MirExprKind::Float(_) | MirExprKind::Zero);
            if !literal(value) && !matches!(&value.kind, MirExprKind::Variant { fields, .. }
                if fields.iter().all(|(_, v)| literal(v))) { return Ok(false); }
            rows.push((key, value));
        }
        if !arms.last().is_some_and(|a| matches!(a.pattern, MirPattern::Wildcard)) { return Ok(false); }
        let Some((_, default)) = rows.pop() else { return Ok(false) };
        let dst = if let Some(p) = target { Some(self.place_addr(p)?.0) } else { self.sret.clone() };
        let test = |cx: &mut Self, key| {
            let k = crate::llvm::expr::int_const(key, ty);
            cx.assign(&format!("icmp eq {} {disc}, {k}", llvm_ty(ty)))
        };
        let result = if let MirType::Choice(n) = &default.ty {
            let Some(choice) = self.mir.choices.get(n) else { return Ok(false) };
            let Some((full, field)) = option_layout(choice) else { return Ok(false) };
            let Some(addr) = dst else { return Ok(false) };
            let (mut tag, mut val) = self.option_lanes(default, full, field)?;
            for (key, e) in rows.into_iter().rev() {
                let c = test(self, key);
                let (t, v) = self.option_lanes(e, full, field)?;
                tag = self.choose(&c, "i64", &t, &tag);
                val = self.choose(&c, llvm_ty(&field.ty), &v, &val);
            }
            self.store_option(&addr, choice, field, tag, &val);
            "0".to_owned()
        } else if register(&default.ty) {
            let mut val = self.scalar(default)?;
            for (key, e) in rows.into_iter().rev() {
                let c = test(self, key);
                let v = self.scalar(e)?;
                val = self.choose(&c, llvm_ty(&default.ty), &v, &val);
            }
            if let Some(addr) = dst { self.store(&default.ty, &val, &addr); }
            val
        } else { return Ok(false); };
        if let Some(p) = target { range::forget_root(&mut self.ranges, &p.local); }
        else { self.finish_return(true, &result); }
        Ok(true)
    }
}

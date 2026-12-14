//! Pure-prefix if-conversion for short-circuit `and`/`or` blocks and early-return tails.
//! Only fresh local temporaries and zero-default `Option` unwraps safe at the unrefined
//! predecessor are speculated; no traps, branches or external writes can ever execute.

use super::{FnEmitter, direct_load, option_layout, pure_scalar, register};
use crate::llvm::{LlvmError, llvm_ty, range, scalar_llvm};
use sal_mir::mir::{MirArm, MirChoice, MirExpr, MirExprKind, MirField, MirPattern, MirStmt, MirType};
use std::collections::BTreeSet;

/// Most prefix statements speculated ahead of a conditional assign or early return.
const MAX_PURE_PREFIX: usize = 8;

/// Local target of a pure zero-default `Option` match (`unwrapOr(opt, 0)`), if `arms`
/// has that exact shape and `e` is a direct load safe at the predecessor.
// @sace-calls direct_load
// @sace-calls option_layout
fn pure_zero_default_local<'a>(cx: &FnEmitter<'_>, e: &MirExpr, arms: &'a [MirArm]) -> Option<&'a str> {
    if !direct_load(e) {
        return None;
    }
    let MirType::Choice(name) = &e.ty else { return None };
    let (full, field) = cx.mir.choices.get(name).and_then(option_layout)?;
    let [some, none] = arms else { return None };
    let MirPattern::Variant { tag, bindings, .. } = &some.pattern else { return None };
    let [binding] = bindings.as_slice() else { return None };
    if *tag != full || binding.field != field.name
        || !matches!(none.pattern, MirPattern::Variant { tag, .. } if tag != full)
    {
        return None;
    }
    let (last, prefix) = none.body.split_last()?;
    let (place, a, b) = match (some.body.as_slice(), last) {
        ([MirStmt::Assign { place, value: a }], MirStmt::Assign { place: other, value: b })
            if place == other && place.fields.is_empty() && place.local != binding.local => (place, a, b),
        _ => return None,
    };
    let zero = match prefix {
        [] => b,
        [MirStmt::Let { name, value, .. }]
            if matches!(&b.kind, MirExprKind::Local(n) if n == name) && place.local != *name => value,
        _ => return None,
    };
    (matches!(&a.kind, MirExprKind::Local(n) if *n == binding.local)
        && matches!(zero.kind, MirExprKind::Int(0) | MirExprKind::Bool(false))
        && zero.ty == field.ty
        && a.ty == field.ty)
        .then_some(place.local.as_str())
}

/// Validate a speculative prefix against the unrefined `env`, ensuring every write stays
/// inside locals freshly declared by the prefix itself.
// @sace-calls pure_scalar
// @sace-calls pure_zero_default_local
// @sace-calls register
fn pure_prefix_ok<'a>(
    cx: &FnEmitter<'_>,
    env: &mut range::RangeEnv,
    prefix: &'a [MirStmt],
    forbidden: Option<&str>,
) -> Option<Vec<&'a str>> {
    if prefix.len() > MAX_PURE_PREFIX {
        return None;
    }
    let mut fresh = BTreeSet::new();
    let mut order = Vec::new();
    for s in prefix {
        match s {
            MirStmt::Let { name, ty, value }
                if register(ty)
                    && forbidden != Some(name.as_str())
                    && !cx.locals.contains_key(name)
                    && !fresh.contains(name.as_str())
                    && pure_scalar(cx, env, value) =>
            {
                cx.rcx.bind(env, name, ty, Some(value));
                fresh.insert(name.as_str());
                order.push(name.as_str());
            }
            MirStmt::Assign { place, value }
                if place.fields.is_empty()
                    && fresh.contains(place.local.as_str())
                    && pure_scalar(cx, env, value) =>
            {
                cx.rcx.assign(env, place, value);
            }
            MirStmt::Match { scrutinee, arms } => {
                let target = pure_zero_default_local(cx, scrutinee, arms)?;
                if !fresh.contains(target) {
                    return None;
                }
                range::forget_root(env, target);
            }
            _ => return None,
        }
    }
    Some(order)
}

impl FnEmitter<'_> {
    /// Emit a validated pure prefix without branches or traps.
    // @sace-calls select_zero_default
    fn emit_pure_prefix(&mut self, prefix: &[MirStmt]) -> Result<(), LlvmError> {
        for s in prefix {
            match s {
                MirStmt::Let { name, ty, value } => {
                    let slot = self.alloca(ty);
                    let v = self.scalar(value)?;
                    self.store(ty, &v, &slot);
                    self.rcx.bind(&mut self.ranges, name, ty, Some(value));
                    self.locals.insert(name.clone(), (slot, ty.clone()));
                }
                MirStmt::Assign { place, value } => {
                    let (addr, ty) = self.place_addr(place)?;
                    let v = self.scalar(value)?;
                    self.store(&ty, &v, &addr);
                    self.rcx.assign(&mut self.ranges, place, value);
                }
                MirStmt::Match { scrutinee, arms } => {
                    let base = self.agg_ptr(scrutinee)?;
                    if !self.select_zero_default(scrutinee, &base, arms)? {
                        return self.err("expected pure zero-default option match");
                    }
                }
                _ => return self.err("unexpected non-pure prefix statement"),
            }
        }
        Ok(())
    }

    /// If-convert a guarded pure block (`if cond { <pure prefix>; dst = val; }`) or an early
    /// scalar return ahead of a pure tail (`if cond { return a; }; <pure prefix>; return b;`).
    // @sace-calls pure_prefix_ok
    // @sace-calls pure_scalar
    // @sace-calls register
    // @sace-calls emit_pure_prefix
    // @sace-calls choose
    // @sace-calls finish_return
    pub(super) fn select_if_tail(&mut self, cond: &MirExpr, yes: &[MirStmt], no: &[MirStmt], rest: &[MirStmt]) -> Result<bool, LlvmError> {
        if !no.is_empty() {
            return Ok(false);
        }
        // Pattern A: `if cond { <pure prefix>; place = value; }` (short-circuit `and`/`or`).
        if let Some((MirStmt::Assign { place, value }, prefix)) = yes.split_last()
            && !prefix.is_empty()
            && place.fields.is_empty()
            && register(&place.ty)
            && place.ty == value.ty
        {
            let mut env = self.ranges.clone();
            if let Some(fresh) = pure_prefix_ok(self, &mut env, prefix, Some(place.local.as_str()))
                && pure_scalar(self, &env, value)
            {
                let c = self.cond_i1(cond)?;
                let (addr, ty) = self.place_addr(place)?;
                let old_val = self.load(&ty, &addr);
                let saved = self.ranges.clone();
                self.selecting = true;
                self.emit_pure_prefix(prefix)?;
                let new_val = self.scalar(value)?;
                let sel = self.choose(&c, llvm_ty(&ty), &new_val, &old_val);
                self.store(&ty, &sel, &addr);
                self.selecting = false;
                for name in fresh {
                    self.locals.remove(name);
                    range::forget_root(&mut self.ranges, name);
                }
                self.rcx.assign(&mut self.ranges, place, value);
                self.ranges = range::join_env(&saved, &self.ranges);
                return Ok(true);
            }
        }
        // Pattern B: `if cond { return a; }; <pure prefix>; return b;`.
        if let ([MirStmt::Return(Some(a))], Some((MirStmt::Return(Some(b)), prefix))) = (yes, rest.split_last())
            && !prefix.is_empty()
            && a.ty == b.ty
            && register(&a.ty)
            && pure_scalar(self, &self.ranges, a)
        {
            let mut env = self.ranges.clone();
            if pure_prefix_ok(self, &mut env, prefix, None).is_some() && pure_scalar(self, &env, b) {
                let c = self.cond_i1(cond)?;
                let va = self.scalar(a)?;
                self.selecting = true;
                self.emit_pure_prefix(prefix)?;
                let vb = self.scalar(b)?;
                let sel = self.choose(&c, llvm_ty(&a.ty), &va, &vb);
                self.selecting = false;
                self.finish_return(true, &sel);
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Padding-free field-by-field copy for flat records (up to 8 scalar, enum, or Option fields).
    /// Validates every field before emitting IR and loads every live lane before any store.
    // @sace-calls option_layout
    // @sace-calls register
    pub(super) fn copy_flat_record(&mut self, dst: &str, src: &str, name: &str, normalized: bool) -> bool {
        enum FlatLane<'a> {
            Scalar(&'a MirField, String),
            Enum(&'a MirField, &'a MirChoice, String),
            Opt(&'a MirField, &'a MirChoice, &'a MirField, String, String),
        }
        let mir = self.mir;
        let Some(record) = mir.records.get(name) else { return false };
        let flat_field = |ty: &MirType| {
            register(ty)
                || matches!(ty, MirType::Choice(c) if mir.choices.get(c).is_some_and(|ch| {
                    option_layout(ch).is_some() || ch.variants.iter().all(|v| v.fields.is_empty())
                }))
        };
        if record.fields.len() > 8 || !record.fields.iter().all(|f| flat_field(&f.ty)) {
            return false;
        }
        let mut lanes = Vec::with_capacity(record.fields.len());
        for field in &record.fields {
            let at = self.gep(src, field.offset);
            if register(&field.ty) {
                let val = self.load(&field.ty, &at);
                lanes.push(FlatLane::Scalar(field, val));
            } else if let MirType::Choice(cname) = &field.ty
                && let Some(choice) = mir.choices.get(cname)
            {
                if let Some((full, inner)) = option_layout(choice) {
                    let (tag, val) = self.load_option(&at, &field.ty, full, inner, normalized);
                    lanes.push(FlatLane::Opt(field, choice, inner, tag, val));
                } else {
                    let t = scalar_llvm(choice.tag_repr());
                    let val = self.assign(&format!("load {t}, ptr {at}, align {}", choice.tag_bytes));
                    lanes.push(FlatLane::Enum(field, choice, val));
                }
            }
        }
        for lane in lanes {
            match lane {
                FlatLane::Scalar(field, val) => {
                    let at = self.gep(dst, field.offset);
                    self.store(&field.ty, &val, &at);
                }
                FlatLane::Enum(field, choice, val) => {
                    let at = self.gep(dst, field.offset);
                    let t = scalar_llvm(choice.tag_repr());
                    self.emit(&format!("store {t} {val}, ptr {at}, align {}", choice.tag_bytes));
                }
                FlatLane::Opt(field, choice, inner, tag, val) => {
                    let at = self.gep(dst, field.offset);
                    self.store_option(&at, choice, inner, tag, &val);
                }
            }
        }
        true
    }
}

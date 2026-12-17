//! Fail-closed may-share analysis for `FIR` 3.2 sequences (see `seq.rs`).
//!
//! The runtime updates `Bytes` / `List` handles in place and a plain copy (`let ys = xs`) shares
//! the handle, so value semantics hold only for a local no other binding can reach. [`SeqAlias`]
//! computes, per MIR function (a body or one clause predicate), every local that may share a
//! mutable handle: copied, copied from, matched out of, passed to a call that may return it, a
//! read parameter, or a value whose type holds two handles ([`mir_multi_seq`]: `BytesPair(a: x,
//! b: x)` makes `p.a` and `p.b` one handle). An in-place update of such a local fails closed.

use super::seq::mir_has_seq;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirPattern, MirStmt, MirType};
use crate::spec::SpecModule;
use sal_core::ast::ParamMode;
use std::collections::BTreeSet;

// @sace-calls mir_has_seq
/// `true` if a value of `ty` may hold two or more mutable sequence handles, which may then be
/// one runtime handle: two handle-carrying fields of a record or of one variant, an array of
/// two or more handle-carrying elements, a slice or container of them, or a type that reaches
/// itself while carrying a handle (`seen`: the named types on the current path). Unknown names
/// count.
pub(super) fn mir_multi_seq(spec: &SpecModule, ty: &MirType, seen: &mut BTreeSet<String>) -> bool {
    let carries = |t: &MirType| mir_has_seq(spec, t, false, &mut BTreeSet::new());
    let (name, groups): (&String, Vec<Vec<&MirType>>) = match ty {
        MirType::Array(e, len) => return carries(e) && (*len > 1 || mir_multi_seq(spec, e, seen)),
        MirType::Slice(e) => return carries(e),
        MirType::Container(_, elems) => return elems.iter().any(carries),
        MirType::Own(e) => return mir_multi_seq(spec, e, seen),
        MirType::Record(n) | MirType::Choice(n) if seen.contains(n) => return carries(ty),
        MirType::Record(n) => match spec.mir.records.get(n) {
            Some(r) => (n, vec![r.fields.iter().map(|f| &f.ty).collect()]),
            None => return true,
        },
        MirType::Choice(n) => match spec.mir.choices.get(n) {
            Some(c) => (n, c.variants.iter().map(|v| v.fields.iter().map(|f| &f.ty).collect()).collect()),
            None => return true,
        },
        _ => return false,
    };
    seen.insert(name.clone());
    let multi = groups.iter().any(|g| g.iter().filter(|t| carries(t)).count() > 1 || g.iter().any(|t| mir_multi_seq(spec, t, seen)));
    seen.remove(name);
    multi
}

// @sace-calls function
/// Every local of `f` whose mutable sequence handle may be shared (see the module docs).
pub(super) fn seq_shared_locals(spec: &SpecModule, f: &MirFunction) -> BTreeSet<String> {
    let mut alias = SeqAlias { spec, shared: BTreeSet::new() };
    alias.function(f);
    alias.shared
}

/// Fail-closed may-share analysis (see the module docs).
struct SeqAlias<'s> {
    spec: &'s SpecModule,
    shared: BTreeSet<String>,
}

impl SeqAlias<'_> {
    // @sace-calls mir_has_seq
    fn carries(&self, ty: &MirType) -> bool { mir_has_seq(self.spec, ty, false, &mut BTreeSet::new()) }

    // @sace-calls mir_multi_seq
    /// `ty` may hold two mutable handles that are one runtime handle.
    fn multi(&self, ty: &MirType) -> bool { mir_multi_seq(self.spec, ty, &mut BTreeSet::new()) }

    // @sace-calls carries
    // @sace-calls multi
    /// `e` yields a handle no live binding holds (new allocations, call results without handle
    /// arguments, literals of fresh parts). A call result that may hold two handles is not
    /// fresh: the callee may return one handle twice (`BytesPair(a: x, b: x)`).
    fn fresh(&self, e: &MirExpr) -> bool {
        match &e.kind {
            MirExprKind::Runtime { .. } | MirExprKind::Str(_) | MirExprKind::Zero => true,
            MirExprKind::Call { args, .. } => !self.multi(&e.ty) && args.iter().all(|a| match a {
                MirArg::Value(v) => !self.carries(&v.ty),
                MirArg::Place(p) => !self.carries(&p.ty),
            }),
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().all(|(_, v)| self.fresh(v)),
            MirExprKind::ArrayLit(items) => items.iter().all(|v| self.fresh(v)),
            _ => !self.carries(&e.ty),
        }
    }

    // @sace-calls carries
    // @sace-calls multi
    // @sace-calls stmts
    /// Read handle parameters may share; with two or more handle parameters an `edit` one may
    /// alias another too (`f(edit x, y)` after `let y = x`), and so may two handles inside one
    /// parameter (`f(edit p)` with `p = BytesPair(a: x, b: x)`).
    fn function(&mut self, f: &MirFunction) {
        let many = f.params.iter().filter(|p| self.carries(&p.ty)).count() > 1;
        for p in &f.params {
            if (many || p.mode != ParamMode::Edit || self.multi(&p.ty)) && self.carries(&p.ty) {
                self.shared.insert(p.name.clone());
            }
        }
        self.stmts(&f.body);
    }

    // @sace-calls stmt
    fn stmts(&mut self, body: &[MirStmt]) {
        for s in body {
            self.stmt(s);
        }
    }

    // @sace-calls bind
    // @sace-calls expr
    // @sace-calls stmts
    // @sace-calls carries
    fn stmt(&mut self, s: &MirStmt) {
        match s {
            MirStmt::Let { name, ty, value } => self.bind(name, ty, value),
            MirStmt::Assign { place, value } => self.bind(&place.local, &place.ty, value),
            MirStmt::If { cond, then_body, else_body } => {
                self.expr(cond, false);
                self.stmts(then_body);
                self.stmts(else_body);
            }
            MirStmt::While { cond, body } => {
                self.expr(cond, false);
                self.stmts(body);
            }
            MirStmt::ForRange { start, end, body, .. } => {
                self.expr(start, false);
                self.expr(end, false);
                self.stmts(body);
            }
            // `a[i] = v` copies `v`'s handle into `a`, so both sides may share it (like `Assign`).
            MirStmt::ArraySet { place, index, value } => {
                self.expr(index, false);
                self.bind(&place.local, &place.ty, value);
            }
            MirStmt::Match { scrutinee, arms } => {
                self.expr(scrutinee, true);
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        let carried: Vec<String> = bindings.iter().filter(|bd| self.carries(&bd.ty)).map(|bd| bd.local.clone()).collect();
                        self.shared.extend(carried);
                    }
                    self.stmts(&arm.body);
                }
            }
            MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) | MirStmt::Expr(e) => self.expr(e, false),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => {}
        }
    }

    // @sace-calls carries
    // @sace-calls fresh
    // @sace-calls expr
    /// `local` (or a field of it) := `value`: a copied handle makes both sides shared.
    fn bind(&mut self, local: &str, ty: &MirType, value: &MirExpr) {
        if self.carries(ty) && !self.fresh(value) {
            self.shared.insert(local.to_string());
        }
        self.expr(value, true);
    }

    // @sace-calls carries
    // @sace-calls multi
    // @sace-calls expr
    // @sace-calls mir_mentions
    // @sace-calls mir_children
    /// Visits `e`; `esc`: the value of `e` is kept beyond this expression (stored or copied).
    fn expr(&mut self, e: &MirExpr, esc: bool) {
        let arg_ty = |a: &MirArg| match a { MirArg::Value(v) => v.ty.clone(), MirArg::Place(p) => p.ty.clone() };
        match &e.kind {
            MirExprKind::Local(x) => {
                if esc && self.carries(&e.ty) {
                    self.shared.insert(x.clone());
                }
            }
            MirExprKind::Field { base, .. } => self.expr(base, esc && self.carries(&e.ty)),
            MirExprKind::Runtime { args, .. } => args.iter().for_each(|a| self.expr(a, false)),
            MirExprKind::Call { callee, args } => {
                let kept = !callee.starts_with("__sal_eq_") && self.spec.mir.function(callee).is_none_or(|f| self.carries(&f.ret));
                // With an `edit` handle and two handles among the arguments (two arguments, or
                // one holding two), an `edit` one may receive another (`dst = src`, `p.a = p.b`).
                let carried = |a: &MirArg| self.carries(&arg_ty(a));
                let two = args.iter().filter(|a| carried(a)).count() > 1 || args.iter().any(|a| carried(a) && self.multi(&arg_ty(a)));
                let kept = kept || (two && args.iter().any(|a| matches!(a, MirArg::Place(_)) && carried(a)));
                let roots: Vec<&str> = args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.as_str()) } else { None }).collect();
                for a in args {
                    match a {
                        MirArg::Value(v) => self.expr(v, kept || roots.iter().any(|r| mir_mentions(v, r))),
                        MirArg::Place(p) => {
                            // An `edit` root another argument also reaches is aliased inside the callee.
                            let twice = roots.iter().filter(|r| **r == p.local).count() > 1
                                || args.iter().any(|o| matches!(o, MirArg::Value(v) if self.carries(&v.ty) && mir_mentions(v, &p.local)));
                            if (kept || twice) && self.carries(&p.ty) {
                                self.shared.insert(p.local.clone());
                            }
                        }
                    }
                }
            }
            // An aggregate that may hold two handles copies each part's handle next to another.
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
                let esc = esc || self.multi(&e.ty);
                fields.iter().for_each(|(_, v)| self.expr(v, esc));
            }
            MirExprKind::ArrayLit(items) => {
                let esc = esc || self.multi(&e.ty);
                items.iter().for_each(|v| self.expr(v, esc));
            }
            _ => mir_children(e).into_iter().for_each(|c| self.expr(c, true)),
        }
    }
}

/// The direct operand expressions of `e` (`edit` places excluded).
fn mir_children(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_)
        | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x)
        | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. } => vec![a, b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } | MirExprKind::ArrayLit(args) => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
    }
}

// @sace-calls mir_children
/// `true` if `e` reads local `name` anywhere.
pub(super) fn mir_mentions(e: &MirExpr, name: &str) -> bool {
    matches!(&e.kind, MirExprKind::Local(x) if x == name) || mir_children(e).into_iter().any(|c| mir_mentions(c, name))
}

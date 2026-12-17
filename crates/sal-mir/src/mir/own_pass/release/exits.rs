//! Exit releases of the scope-exit release pass ([`super`]): what a scrub `Drop`, a block end,
//! `break` / `continue` and `return` release, and the scrubs of the stack copies they release
//! through (Neon Sign-Off P0-2 / P1-1).
//!
//! A scrub `Drop` of a released local ends its value. A `lone` local's value is released right
//! there through its `$sec` copy, so an overwrite frees the old value at once (each iteration
//! of a loop too). An aliased local's dead values are saved and released at the exits of its
//! block, every one of them (two overwrites leave two). Each aggregate copy and each release
//! `match` payload binding (`$rb.N`, a stack copy of the field) holding secret storage is
//! scrubbed by its own `Drop` after the release, so `verify_mir_native` checks it like any
//! secret local and the backends volatile-zero its slot.

use super::{INT64, Inserter, MAX_DEPTH, PlaceQuals, RELEASE_BINDING, handle_leaf, holds_leaf, release_call};
use crate::mir::secret_scrub::{SecretQual, scrub_plan};
use crate::mir::{MirArm, MirBinding, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType};

/// The qualifiers of a whole local (empty field path).
fn whole_qual(qual: SecretQual) -> PlaceQuals {
    std::iter::once((Vec::new(), qual)).collect()
}

impl Inserter<'_> {
    // @sace-calls fresh
    // @sace-calls release_copy
    /// `Drop(place)` of a released local, ending its value: the value is first copied into a
    /// fresh `$sec` local (the scrub zeroes the local's secret handle words), then released
    /// through it at once when the local is `lone`, else at the exits of the local's block.
    pub(super) fn scrubbed_drop(&mut self, place: MirPlace, out: &mut Vec<MirStmt>) {
        let (local, ty) = (place.local.clone(), place.ty.clone());
        let copy = self.names.fresh("$sec");
        out.push(MirStmt::Let { name: copy.clone(), ty: ty.clone(), value: MirExpr::new(ty.clone(), MirExprKind::Local(local.clone())) });
        if ty.is_aggregate()
            && let Some(quals) = self.module.scrubs.fns.get(&self.func).and_then(|fs| fs.places.get(&local))
        {
            self.quals.push((copy.clone(), quals.clone()));
        }
        out.push(MirStmt::Drop(place));
        if self.plan.lone.contains(&local) {
            self.release_copy(copy, ty, out);
        } else if let Some(scope) = self.scopes.last_mut() {
            scope.stash.push((local.clone(), copy, ty));
        }
        if let Some(scope) = self.scopes.last_mut() {
            scope.dropped.push(local);
        }
    }

    // @sace-calls release_leaves
    /// Release the value saved in `copy`, then scrub an aggregate copy: it may hold inline
    /// secret bytes (its marks land on released handles, a no-op).
    fn release_copy(&mut self, copy: String, ty: MirType, out: &mut Vec<MirStmt>) {
        let zero = MirExpr::new(INT64, MirExprKind::Int(0));
        self.release_leaves(MirExpr::new(ty.clone(), MirExprKind::Local(copy.clone())), 0, &zero, out);
        if ty.is_aggregate() {
            out.push(MirStmt::Drop(MirPlace { local: copy, fields: Vec::new(), ty }));
        }
    }

    // @sace-calls release_leaves
    // @sace-calls release_copy
    /// Releases, innermost first, of every released local of the scopes from index `from` on:
    /// its current value (unless a `Drop` ended it on this path) and every dead value saved for
    /// it. Then scrubs of the aggregate copies those scopes saved for locals of enclosing
    /// scopes: such a local is aliased (or it is `lone` and never saves), so its dead value may
    /// still be shared and is left to the group, but the copy dies here.
    pub(super) fn exit_releases(&mut self, from: usize) -> Vec<MirStmt> {
        let locals: Vec<(String, MirType, MirExpr)> = self.scopes.iter().skip(from).rev().flat_map(|s| s.locals.iter().rev().cloned()).collect();
        let mut out = Vec::new();
        for (name, ty, keep) in &locals {
            if !self.scopes.iter().any(|s| s.dropped.contains(name)) {
                self.release_leaves(MirExpr::new(ty.clone(), MirExprKind::Local(name.clone())), 0, keep, &mut out);
            }
            let saved = self.scopes.iter().rev().flat_map(|s| s.stash.iter().rev()).filter(|(l, ..)| l == name);
            let saved: Vec<(String, MirType)> = saved.map(|(_, copy, t)| (copy.clone(), t.clone())).collect();
            for (copy, t) in saved {
                self.release_copy(copy, t, &mut out);
            }
        }
        let stale = self.scopes.iter().skip(from).flat_map(|s| s.stash.iter()).filter(|(l, ..)| !locals.iter().any(|(n, ..)| n == l));
        out.extend(stale.filter(|(.., t)| t.is_aggregate()).map(|(_, copy, t)| MirStmt::Drop(MirPlace { local: copy.clone(), fields: Vec::new(), ty: t.clone() })));
        out
    }

    // @sace-calls holds_leaf
    // @sace-calls handle_leaf
    // @sace-calls release_call
    // @sace-calls release_variants
    /// Release every handle leaf of side-effect-free place `e` (unless it is the handle `keep`).
    fn release_leaves(&mut self, e: MirExpr, depth: usize, keep: &MirExpr, out: &mut Vec<MirStmt>) {
        let ty = e.ty.clone();
        if depth > MAX_DEPTH || !holds_leaf(self.module, &ty) {
            return;
        }
        match &ty {
            t if handle_leaf(t) => {
                out.push(release_call(e, keep.clone()));
                self.count += 1;
            }
            MirType::Record(name) => {
                let fields = self.module.records.get(name).map(|r| r.fields.clone()).unwrap_or_default();
                for f in fields {
                    let read = MirExpr::new(f.ty.clone(), MirExprKind::Field { base: Box::new(e.clone()), field: f.name.clone() });
                    self.release_leaves(read, depth + 1, keep, out);
                }
            }
            MirType::Array(elem, len) => {
                for i in 0..*len {
                    let index = MirExpr::new(INT64, MirExprKind::Int(i128::try_from(i).unwrap_or(0)));
                    let read = MirExpr::new((**elem).clone(), MirExprKind::ArrayGet { array: Box::new(e.clone()), index: Box::new(index) });
                    self.release_leaves(read, depth + 1, keep, out);
                }
            }
            MirType::Choice(name) => self.release_variants(e, name, depth, keep, out),
            _ => {}
        }
    }

    // @sace-calls holds_leaf
    // @sace-calls held_qual
    // @sace-calls fresh
    // @sace-calls into_secret
    // @sace-calls has_secret
    // @sace-calls whole_qual
    // @sace-calls scrub_plan
    // @sace-calls release_leaves
    /// `match e { V(fields) => release each handle field, _ => {} }`: only the active variant's
    /// payload is live. A payload binding is a stack copy of its field, qualified like a user
    /// `match` binding (the variant's declared field qualifiers, under an outer `Secret` of `e`):
    /// one holding secret storage is scrubbed by a `Drop` after its releases.
    fn release_variants(&mut self, e: MirExpr, name: &str, depth: usize, keep: &MirExpr, out: &mut Vec<MirStmt>) {
        let variants = self.module.choices.get(name).map(|c| c.variants.clone()).unwrap_or_default();
        let rows = self.module.scrubs.fields.get(name).cloned().unwrap_or_default();
        let outer_secret = matches!(self.held_qual(&e), SecretQual::Secret(_));
        let mut arms = Vec::with_capacity(variants.len());
        for (row, v) in variants.iter().enumerate() {
            if !v.fields.iter().any(|f| holds_leaf(self.module, &f.ty)) {
                continue;
            }
            let (mut bindings, mut body, mut scrubs) = (Vec::new(), Vec::new(), Vec::new());
            for (i, f) in v.fields.iter().enumerate().filter(|(_, f)| holds_leaf(self.module, &f.ty)) {
                let local = self.names.fresh(RELEASE_BINDING);
                let declared = rows.get(row).and_then(|r| r.get(i)).cloned().unwrap_or_default();
                let qual = if outer_secret { declared.into_secret() } else { declared };
                if !self.module.needs_drop(&f.ty) && scrub_plan(self.module, &f.ty, &qual).is_some() {
                    scrubs.push(MirStmt::Drop(MirPlace { local: local.clone(), fields: Vec::new(), ty: f.ty.clone() }));
                }
                if qual.has_secret() {
                    self.quals.push((local.clone(), whole_qual(qual)));
                }
                bindings.push(MirBinding { local: local.clone(), field: f.name.clone(), ty: f.ty.clone() });
                self.release_leaves(MirExpr::new(f.ty.clone(), MirExprKind::Local(local)), depth + 1, keep, &mut body);
            }
            body.append(&mut scrubs);
            arms.push(MirArm { pattern: MirPattern::Variant { name: v.name.clone(), tag: v.tag, bindings }, body });
        }
        if arms.is_empty() {
            return;
        }
        if arms.len() < variants.len() {
            arms.push(MirArm { pattern: MirPattern::Wildcard, body: Vec::new() });
        }
        out.push(MirStmt::Match { scrutinee: e, arms });
    }

    // @sace-calls held_qual
    // @sace-calls place_qual
    // @sace-calls project_field
    // @sace-calls project_elem
    /// Qualifiers of side-effect-free place `e`: its root local's (recorded by lowering, or by
    /// this pass for its own copies and bindings), projected through fields and elements (an
    /// outer `Secret` kept).
    fn held_qual(&self, e: &MirExpr) -> SecretQual {
        let whole: &[String] = &[];
        match &e.kind {
            MirExprKind::Local(n) => {
                let own = self.quals.iter().rev().find(|(l, _)| l == n).and_then(|(_, q)| q.get(whole));
                own.unwrap_or_else(|| self.module.scrubs.place_qual(&self.func, n, whole)).clone()
            }
            MirExprKind::Field { base, field } => self.held_qual(base).project_field(self.module, &base.ty, field),
            MirExprKind::ArrayGet { array, .. } => self.held_qual(array).project_elem(0),
            _ => SecretQual::Plain,
        }
    }
}

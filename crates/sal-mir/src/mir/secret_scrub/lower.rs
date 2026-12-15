//! Lowering side of the `Secret<T>` qualifiers: while `FnLower` resolves every `Secret<T>` to the
//! representation of `T`, it records the [`SecretQual`] of each secret binding (from the source
//! type of a parameter, `let`, `match` binding or `result`, or from the value a compiler
//! temporary or `old` snapshot holds) and of each overwritten secret field place in its
//! [`super::FnSecrets`]. Those qualifiers decide which bindings get a scrub `Drop` and what it
//! zeroes ([`super::drop_scrub`]). Fresh secret values read in place are parked in scrubbed
//! `$sec` temporaries ([`FnLower::secret_read`]); `super::temps` covers every other `$` copy.

use super::{PLAIN, ScrubOpPlan, SecretQual, scrub_plan};
use crate::mir::lower::FnLower;
use crate::mir::scope::is_borrowed;
use crate::mir::stmt::lowered_ends;
use crate::mir::{MirExpr, MirExprKind, MirPlace, MirStmt, MirType};

impl FnLower<'_, '_> {
    // @sace-calls secret_place
    /// Record the qualifiers of local `local` (plain locals are not recorded).
    pub(in crate::mir) fn secret_bind(&mut self, local: &str, qual: SecretQual) {
        self.secret_place(local, &[], qual);
    }

    // @sace-calls has_secret
    /// Record the qualifiers of place `local.fields..` (plain places are not recorded).
    pub(in crate::mir) fn secret_place(&mut self, local: &str, fields: &[String], qual: SecretQual) {
        if qual.has_secret() {
            self.secrets.places.entry(local.to_string()).or_default().insert(fields.to_vec(), qual);
        }
    }

    /// The recorded qualifiers of local `local`.
    pub(in crate::mir) fn local_qual(&self, local: &str) -> &SecretQual {
        let whole: &[String] = &[];
        self.secrets.places.get(local).and_then(|p| p.get(whole)).unwrap_or(&PLAIN)
    }

    // @sace-calls owning
    // @sace-calls scrub_plan
    /// `true` if a binding of `ty` qualified by `qual` is released by an explicit `Drop` when it
    /// dies: it holds `Own` boxes or secret storage to scrub.
    pub(in crate::mir) fn dropped(&self, ty: &MirType, qual: &SecretQual) -> bool {
        self.owning(ty) || scrub_plan(&self.m.tys, ty, qual).is_some()
    }

    // @sace-calls owning
    // @sace-calls scrub_plan
    // @sace-calls new
    // @sace-calls calls_runtime
    /// `true` if overwriting an `arraySet` element of `ty` qualified `qual` must release the
    /// displaced value through a `Drop`: it holds `Own` boxes or runtime-held secret buffers
    /// (`String` / `Bytes` handles, secret boxes). Inline secret bytes are overwritten in place.
    pub(in crate::mir) fn displaced_drop(&self, ty: &MirType, qual: &SecretQual) -> bool {
        self.owning(ty) || scrub_plan(&self.m.tys, ty, qual).is_some_and(|t| ScrubOpPlan::new(&t, false).calls_runtime())
    }

    /// Qualifiers of field `index` of variant row `row` of choice `name`.
    pub(in crate::mir) fn variant_field_qual(&self, name: &str, row: usize, index: usize) -> SecretQual {
        let rows = self.m.tys.scrubs.fields.get(name);
        rows.and_then(|r| r.get(row)).and_then(|r| r.get(index)).cloned().unwrap_or_default()
    }

    // @sace-calls local_qual
    // @sace-calls qual
    // @sace-calls expr_qual
    /// Qualifiers of the value `e` evaluates to: the shared rule of `super::expr_qual` over the
    /// bindings recorded so far and the callees' declared result types.
    pub(in crate::mir) fn expr_qual(&self, e: &MirExpr) -> SecretQual {
        let ret = |callee: &str| {
            let sig = self.m.fns.get(callee).map(|f| &f.sig).or_else(|| self.m.externs.get(callee).copied());
            sig.map_or(SecretQual::Plain, |s| self.m.qual(&s.ret))
        };
        super::expr_qual(&self.m.tys, e, &|n| self.local_qual(n).clone(), &ret)
    }

    // @sace-calls local_qual
    // @sace-calls owning
    // @sace-calls scrub_plan
    // @sace-calls secret_bind
    // @sace-calls own_local
    /// A branch join temporary `v` (`$br`) whose `Secret` qualifiers only its consumer spells
    /// (`let k: Secret<T> = if ..`, `return if ..`: mono erases `secret(..)` tails) is qualified
    /// `qual` and owned, its zeroed declaration hoisted ahead of the statement, so its secret
    /// copy is scrubbed with the scope after the consumer copied it out.
    pub(in crate::mir) fn secret_join(&mut self, v: &MirExpr, qual: &SecretQual) {
        let MirExprKind::Local(name) = &v.kind else { return };
        if !name.starts_with("$br") || self.local_qual(name).has_secret() || self.owning(&v.ty) || scrub_plan(&self.m.tys, &v.ty, qual).is_none() {
            return;
        }
        let Some(at) = self.pre.iter().position(|s| matches!(s, MirStmt::Let { name: n, .. } if n == name)) else { return };
        let decl = self.pre.remove(at);
        self.hoisted.push(decl);
        self.secret_bind(name, qual.clone());
        self.own_local(name, &v.ty);
    }

    // @sace-calls owning
    // @sace-calls expr_qual
    // @sace-calls project_elem
    // @sace-calls scrub_plan
    // @sace-calls lowered_ends
    // @sace-calls fresh
    // @sace-calls secret_bind
    // @sace-calls own_local
    /// `own(x)` bound into a place qualified `qual` whose payload qualifiers mono erased
    /// (`own(secret(x))`): the payload is first copied into a `$sec` temporary carrying them
    /// (scrubbed with its scope), so every backend marks the fresh box secret at allocation and
    /// a later consuming `unbox` zeroes it.
    pub(in crate::mir) fn secret_box_value(&mut self, v: MirExpr, qual: &SecretQual) -> MirExpr {
        let payload = qual.project_elem(0);
        let keep = match &v.kind {
            MirExprKind::OwnNew(inner) => self.owning(&inner.ty) || self.expr_qual(inner).has_secret() || scrub_plan(&self.m.tys, &inner.ty, &payload).is_none(),
            _ => true,
        };
        if keep || lowered_ends(&self.pre) {
            return v;
        }
        let MirExpr { ty: box_ty, kind } = v;
        let inner = match kind {
            MirExprKind::OwnNew(inner) => inner,
            kind => return MirExpr::new(box_ty, kind),
        };
        let name = self.fresh("$sec");
        let ty = inner.ty.clone();
        self.pre.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value: *inner });
        self.secret_bind(&name, payload);
        self.own_local(&name, &ty);
        MirExpr::new(box_ty, MirExprKind::OwnNew(Box::new(MirExpr::new(ty, MirExprKind::Local(name)))))
    }

    // @sace-calls is_borrowed
    // @sace-calls owning
    // @sace-calls lowered_ends
    // @sace-calls scrub_plan
    // @sace-calls calls_runtime
    // @sace-calls fresh
    // @sace-calls hoist_owned
    /// A fresh value holding secret storage (qualified `qual`) read in place (a field base, a
    /// `match` scrutinee, a `read` argument, a discarded result): an aggregate, or a runtime
    /// buffer, is first stored in an owned `$sec` temporary scrubbed with its scope, so no
    /// unscrubbed backend staging slot (or unmarked buffer) ever holds the secret.
    pub(in crate::mir) fn secret_read(&mut self, v: MirExpr, qual: &SecretQual) -> MirExpr {
        if is_borrowed(&v) || matches!(v.kind, MirExprKind::Zero | MirExprKind::View { .. }) || self.owning(&v.ty) || lowered_ends(&self.pre) {
            return v;
        }
        let Some(plan) = scrub_plan(&self.m.tys, &v.ty, qual).map(|t| ScrubOpPlan::new(&t, false)) else { return v };
        if !v.ty.is_aggregate() && !plan.calls_runtime() {
            return v;
        }
        let name = self.fresh("$sec");
        let ty = v.ty.clone();
        self.hoist_owned(&name, &ty, qual.clone());
        self.pre.push(MirStmt::Assign { place: MirPlace { local: name.clone(), fields: Vec::new(), ty: ty.clone() }, value: v });
        MirExpr::new(ty, MirExprKind::Local(name))
    }

    // @sace-calls secret_bind
    /// The `$ret` local `lower_return` parked a returned value in holds the function result: it
    /// carries the result's qualifiers (the backend zeroes an aggregate one after the copy).
    pub(in crate::mir) fn secret_ret(&mut self, v: &MirExpr) {
        if let MirExprKind::Local(n) = &v.kind
            && n.starts_with("$ret")
        {
            let qual = self.secrets.ret.clone();
            self.secret_bind(n, qual);
        }
    }

    // @sace-calls local_qual
    // @sace-calls project_field
    // @sace-calls record_field
    /// Qualifiers of `place`: its root local's, projected through its fields (an outer `Secret`
    /// kept: a field of a `Secret<Holder>` local is secret).
    pub(in crate::mir) fn target_qual(&self, place: &MirPlace) -> SecretQual {
        let mut qual = self.local_qual(&place.local).clone();
        let mut ty = self.scopes.iter().rev().flat_map(|s| s.values()).find(|(l, _)| *l == place.local).map(|(_, t)| t.clone());
        for field in &place.fields {
            let Some(cur) = ty else { return SecretQual::Plain };
            qual = qual.project_field(&self.m.tys, &cur, field);
            ty = self.m.tys.record_field(&cur, field).map(|f| f.ty.clone());
        }
        qual
    }
}

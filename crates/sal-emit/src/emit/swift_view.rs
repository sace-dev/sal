//! Mutable `Slice<T>` views in the Swift 6 emitter. A view is an `ArraySlice<T>`, a value
//! type: `sliceSet` (or an `edit` call) on a view bound by `asEditSlice` / `subSliceEdit`
//! changes only that copy. So every view local remembers the array place (or outer view) it
//! borrows, its root is declared `var`, and after each statement that writes the view it is
//! copied back, `root[view.indices] = view` (an `ArraySlice` keeps its base's indices), up to
//! the owning array. An `inout` `edit Slice<T>` parameter is a root itself: the caller writes it
//! back after the call.

#![forbid(unsafe_code)]

use super::swift_rt::swift_ident;
use super::swift_stmt::{FnCx, Visit, visit_expr};
use super::{TARGET, swift_ty};
use crate::emit::EmitError;
use crate::emit::common::unsupported;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirStmt, MirType, ViewOp};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Bound on view-of-view chains followed back to their array.
const MAX_VIEW_DEPTH: usize = 64;

/// The array place or view local an `asSlice` / `subSlice` view expression borrows.
pub(super) fn view_root(e: &MirExpr) -> Option<&MirExpr> {
    let MirExprKind::View { op: ViewOp::AsSlice | ViewOp::SubSlice, args } = &e.kind else { return None };
    let base = args.first()?;
    match &base.kind {
        MirExprKind::View { .. } => view_root(base),
        MirExprKind::Local(_) | MirExprKind::Field { .. } => Some(base),
        _ => None,
    }
}

/// The local at the root of a place expression (`a` of `a.b.c`).
fn root_local(e: &MirExpr) -> Option<&str> {
    match &e.kind {
        MirExprKind::Local(n) => Some(n),
        MirExprKind::Field { base, .. } => root_local(base),
        _ => None,
    }
}

// @sace-calls root_local
/// Every local a mutated view borrows from (transitively) is mutated too, so it is a `var`.
pub(super) fn mark_view_roots(views: &BTreeMap<String, &MirExpr>, mutated: &mut BTreeSet<String>) {
    let mut queue: Vec<String> = mutated.iter().filter(|m| views.contains_key(*m)).cloned().collect();
    while let Some(view) = queue.pop() {
        if let Some(root) = views.get(&view).and_then(|r| root_local(r))
            && mutated.insert(root.to_string())
            && views.contains_key(root)
        {
            queue.push(root.to_string());
        }
    }
}

impl FnCx<'_> {
    // @sace-calls local
    // @sace-calls swift_ident
    /// The Swift lvalue of a view root (`buf`, `rec.samples`).
    fn root_lvalue(&self, e: &MirExpr) -> String {
        match &e.kind {
            MirExprKind::Field { base, field } => format!("{}.{}", self.root_lvalue(base), swift_ident(field)),
            MirExprKind::Local(n) => self.local(n),
            _ => "_".to_string(),
        }
    }

    // @sace-calls visit_expr
    /// View locals statement `s` writes: an `arraySet` place, or an `edit` argument of a call
    /// in one of its own expressions (nested blocks write back on their own).
    fn written_views(&self, s: &MirStmt) -> Vec<String> {
        let heads: Vec<&MirExpr> = match s {
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) => vec![e],
            MirStmt::If { cond: e, .. } | MirStmt::While { cond: e, .. } | MirStmt::Match { scrutinee: e, .. } => vec![e],
            MirStmt::ArraySet { index, value, .. } => vec![index, value],
            MirStmt::ForRange { start, end, .. } => vec![start, end],
            _ => Vec::new(),
        };
        let mut found = Vec::new();
        if let MirStmt::ArraySet { place, .. } = s
            && place.fields.is_empty()
            && self.views.contains_key(&place.local)
        {
            found.push(place.local.clone());
        }
        for e in heads {
            visit_expr(e, &mut |node| {
                if let Visit::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) = node {
                    found.extend(args.iter().filter_map(|a| match a {
                        MirArg::Place(p) if p.fields.is_empty() && self.views.contains_key(&p.local) => Some(p.local.clone()),
                        _ => None,
                    }));
                }
            });
        }
        found
    }

    // @sace-calls root_lvalue
    // @sace-calls local
    /// `root[view.indices] = view` for each written view, then for each view it borrows from.
    fn write_back(&self, out: &mut String, written: &[String], pad: &str) {
        for view in written {
            let mut cur = view.as_str();
            for _ in 0..MAX_VIEW_DEPTH {
                let Some(root) = self.views.get(cur) else { break };
                let v = self.local(cur);
                let _ = writeln!(out, "{pad}{}[{v}.indices] = {v}", self.root_lvalue(root));
                match &root.kind {
                    MirExprKind::Local(n) => cur = n,
                    _ => break,
                }
            }
        }
    }

    // @sace-calls written_views
    // @sace-calls stmt
    // @sace-calls write_back
    // @sace-calls fresh
    // @sace-calls expr
    // @sace-calls cond
    // @sace-calls swift_ty
    // @sace-calls if_chain
    // @sace-calls switch
    /// Prints `s`, then writes back every view it wrote. A `return`, `if` or `match` whose own
    /// expression writes a view binds that value first, so the write-back precedes the branch.
    pub(super) fn stmt_viewed(&mut self, out: &mut String, s: &MirStmt, ind: usize) -> Result<(), EmitError> {
        let written = self.written_views(s);
        if written.is_empty() {
            return self.stmt(out, s, ind);
        }
        let pad = " ".repeat(ind);
        match s {
            MirStmt::Return(Some(e)) if *self.ret != MirType::Unit => {
                let t = self.fresh("sal_wb");
                let _ = writeln!(out, "{pad}let {t}: {} = {}", swift_ty(&e.ty)?, self.expr(e)?);
                self.write_back(out, &written, &pad);
                let _ = writeln!(out, "{pad}return {t}");
            }
            MirStmt::If { cond, then_body, else_body } => {
                let t = self.fresh("sal_wb");
                let _ = writeln!(out, "{pad}let {t}: Bool = {}", self.cond(cond)?);
                self.write_back(out, &written, &pad);
                let bound = MirExpr { ty: MirType::Bool, kind: MirExprKind::Local(t) };
                self.if_chain(out, (&bound, then_body, else_body), ind, false)?;
            }
            MirStmt::Match { scrutinee, arms } => {
                let t = self.fresh("sal_wb");
                let _ = writeln!(out, "{pad}let {t}: {} = {}", swift_ty(&scrutinee.ty)?, self.expr(scrutinee)?);
                self.write_back(out, &written, &pad);
                let bound = MirExpr { ty: scrutinee.ty.clone(), kind: MirExprKind::Local(t) };
                self.switch(out, &bound, arms, ind)?;
            }
            MirStmt::While { .. } | MirStmt::ForRange { .. } => {
                return Err(unsupported(TARGET, "an `edit` slice view written in a loop head"));
            }
            MirStmt::Return(Some(e)) => {
                let _ = writeln!(out, "{pad}{}", self.expr(e)?);
                self.write_back(out, &written, &pad);
                let _ = writeln!(out, "{pad}return");
            }
            _ => {
                self.stmt(out, s, ind)?;
                self.write_back(out, &written, &pad);
            }
        }
        Ok(())
    }
}

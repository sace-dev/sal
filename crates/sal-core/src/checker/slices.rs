//! Zero-copy borrowed views `Slice<T>` and `StrSlice` without lifetime annotations.
//!
//! Views never escape (see `type_may_escape`): they live only in `read` parameters, local
//! bindings and temporaries. Each local view remembers the local variables whose storage it
//! borrows (through `asSlice` / `asStrSlice`, transitively through `subSlice` /
//! `strSubSlice` and view copies). While such a view is in scope its backing variables
//! cannot be assigned, mutated (`edit`, `arraySet`, `listPush` ...) or moved (`take`), and
//! a view is only ever re-pointed at storage that lives at least as long as the view.

use super::FnChecker;
use super::branch_expr::walk_branch_expr;
use super::exprs::collect_expr_root_vars;
use crate::ast::{CallArg, Expr, FnSig, Span, TypeExpr};
use std::collections::BTreeSet;

/// One live local view: its binding name and the `(variable, binding id)` pairs it borrows.
#[derive(Debug, Clone, Default)]
pub(crate) struct SliceBorrow {
    pub(super) name: String,
    pub(super) origins: Vec<(String, u64)>,
}

impl<'a> FnChecker<'a> {
    /// Origins of a local variable `name` if it is a live view, else of its own storage.
    fn place_origins(&self, name: &str, as_storage: bool) -> Vec<(String, u64)> {
        let Some(binding) = self.locals.get(name) else {
            return Vec::new();
        };
        match self.slice_borrows.get(&binding.id) {
            Some(borrow) => borrow.origins.clone(),
            None if as_storage || (binding.mutable && matches!(&binding.ty, TypeExpr::Generic { name, .. } if name == "Slice")) => vec![(name.to_string(), binding.id)],
            None => Vec::new(),
        }
    }

    /// Variables whose storage a view-valued expression borrows.
    // @sace-calls place_origins
    // @sace-calls collect_expr_root_vars
    pub(super) fn view_origins(&self, expr: &Expr) -> Vec<(String, u64)> {
        match expr {
            Expr::Var(name, _) => self.place_origins(name, false),
            Expr::Call { callee, args, .. } => match (callee.as_str(), args.first()) {
                ("asSlice" | "asStrSlice", Some(arg)) => {
                    // A temporary array dies before every binding or branch result.
                    match arg.expr.root_var() {
                        Some(root) if self.locals.contains_key(root) => self.place_origins(root, true),
                        _ => vec![("temporary array".to_string(), u64::MAX)],
                    }
                }
                ("subSlice" | "strSubSlice", Some(arg)) => self.view_origins(&arg.expr),
                _ => Vec::new(),
            },
            // Branch expressions: conservatively every variable they mention.
            _ => {
                let mut roots = BTreeSet::new();
                collect_expr_root_vars(expr, &mut roots);
                roots.iter().flat_map(|root| self.place_origins(root, true)).collect()
            }
        }
    }

    /// Records the origins of a freshly bound local view `name = value`.
    // @sace-calls view_origins
    pub(super) fn note_slice_binding(&mut self, name: &str, value: &Expr) {
        let origins = self.view_origins(value);
        if origins.iter().any(|(_, id)| *id == u64::MAX) {
            self.push(value.span(), "a slice binding needs a variable or field, not a temporary value", None);
            return;
        }
        if let Some(binding) = self.locals.get(name) {
            self.slice_borrows.insert(binding.id, SliceBorrow { name: name.to_string(), origins });
        }
    }

    /// True when origin `(name, id)` is still bound and declared no deeper than `scope`, or
    /// older than binding `older_than` (which it then encloses).
    fn origin_outlives(&self, (name, id): &(String, u64), older_than: u64, scope: usize) -> bool {
        *id < older_than || self.locals.get(name).is_some_and(|b| b.id == *id && b.scope <= scope)
    }

    /// `view = other` keeps every earlier origin borrowed as well; the new storage must live
    /// at least as long as `view` itself (no branch- or loop-local storage).
    // @sace-calls view_origins
    // @sace-calls origin_outlives
    pub(super) fn note_slice_assign(&mut self, target: &Expr, value: &Expr, span: Span) {
        let Expr::Var(name, _) = target else { return };
        let Some((id, scope)) = self.locals.get(name).map(|b| (b.id, b.scope)) else { return };
        if !self.slice_borrows.contains_key(&id) {
            if self.locals.get(name).is_some_and(|b| matches!(&b.ty, TypeExpr::Generic { name, .. } if name == "Slice")) {
                self.push(span, "cannot rebind a slice parameter; use sliceSet to write elements", None);
            }
            return;
        }
        let extra = self.view_origins(value);
        if let Some((short, _)) = extra.iter().find(|o| !self.origin_outlives(o, id, scope)) {
            let short = short.clone();
            self.push(
                span,
                format!("slice `{name}` cannot borrow `{short}`: `{short}` does not live as long as `{name}`"),
                Some(format!("declare `{short}` in the same block as `{name}` (or an enclosing one)")),
            );
        }
        if let Some(borrow) = self.slice_borrows.get_mut(&id) {
            for origin in extra {
                if !borrow.origins.contains(&origin) {
                    borrow.origins.push(origin);
                }
            }
        }
    }

    /// A slice-valued `if` / `match` branch result may only borrow storage from outside the
    /// branch: bindings from `watermark` on, and `match` pattern bindings (one block deeper
    /// than the branch expression), die when the branch ends.
    // @sace-calls view_origins
    // @sace-calls check_defer_view_invalidation
    pub(super) fn check_branch_view_result(&mut self, expr: &Expr, ty: &TypeExpr, watermark: u64, span: Span) {
        if self.table.type_may_escape(ty) {
            return;
        }
        let depth = self.depth;
        let local = |(name, id): &&(String, u64)| {
            *id >= watermark || self.locals.get(name).is_some_and(|b| b.id == *id && b.scope > depth)
        };
        if let Some((name, _)) = self.view_origins(expr).iter().find(local) {
            self.push(
                span,
                format!("branch result `{ty}` borrows `{name}`, which does not outlive the branch"),
                Some(format!("declare `{name}` before the `if` / `match` expression")),
            );
        }
        self.check_defer_view_invalidation(expr, ty, true, span, "branch result");
    }

    /// Storage borrowed by slice temporaries in one call argument (`asSlice(xs)`, a
    /// `subSlice` of one, or such a temporary produced by an `if` / `match` branch).
    // @sace-calls view_origins
    // @sace-calls walk_branch_expr
    pub(super) fn temp_view_origins(&self, expr: &Expr) -> Vec<(String, u64)> {
        match expr {
            Expr::Call { callee, args, .. } => match (callee.as_str(), args.first()) {
                ("asSlice" | "asStrSlice", Some(_)) => self.view_origins(expr),
                ("subSlice" | "strSubSlice", Some(arg)) => self.temp_view_origins(&arg.expr),
                _ => Vec::new(),
            },
            Expr::If { .. } | Expr::Match { .. } => {
                let mut out = Vec::new();
                walk_branch_expr(expr, &mut |_| {}, &mut |e| out.extend(self.temp_view_origins(e)));
                out
            }
            _ => Vec::new(),
        }
    }

    /// Storage origins borrowed while a `for item in collection` loop iterates over `iter`.
    // @sace-calls place_origins
    // @sace-calls view_origins
    pub(super) fn iter_borrow_origins(&self, iter: &Expr, is_slice: bool) -> Vec<(String, u64)> {
        let mut origins = Vec::new();
        if let Some(root) = iter.root_var() {
            origins.extend(self.place_origins(root, true));
        }
        if is_slice {
            for origin in self.view_origins(iter) {
                if !origins.contains(&origin) {
                    origins.push(origin);
                }
            }
        }
        origins
    }

    /// Rejects mutating or moving `root` (or any handle alias of it) while a live local view,
    /// or a slice temporary of a call being checked, borrows its storage.
    // @sace-calls check_borrowed_by
    pub(super) fn check_not_borrowed(&mut self, root: &str, span: Span, action: &str) {
        self.check_borrowed_by(root, span, action, true);
    }

    /// A call through (or passing) a closure runs its `edit` captures `names` right then: no
    /// live slice may borrow them. The closures holding them (the callee itself, copies of it)
    /// are the borrowers that make the call legal, so they never block it.
    // @sace-calls check_borrowed_by
    pub(super) fn check_edits_unborrowed(&mut self, names: &[String], span: Span, action: &str) {
        for name in names {
            self.check_borrowed_by(name, span, action, false);
        }
    }

    /// [`Self::check_not_borrowed`]; live closures block too only `with_closures`.
    // @sace-calls handle_alias_closure
    fn check_borrowed_by(&mut self, root: &str, span: Span, action: &str, with_closures: bool) {
        let Some(root_id) = self.locals.get(root).map(|b| b.id) else { return };
        if self.in_defer { self.defer_pending_mutated.insert(root_id); }
        let aliases = self.handle_alias_closure(root_id);
        let hit = |origins: &[(String, u64)]| origins.iter().any(|(_, id)| aliases.contains(id));
        // A closure lands here when it captures `root` (by `edit` or as a borrow): name it as one.
        let blocker = self
            .slice_borrows
            .iter()
            .find_map(|(slice_id, borrow)| {
                let b = self.locals.get(&borrow.name).filter(|b| b.id == *slice_id && hit(&borrow.origins))?;
                let closure = self.table.holds_fn(&b.ty);
                if closure && !with_closures {
                    return None;
                }
                Some(if closure {
                    (format!("closure `{}` captures it", borrow.name), "the closure")
                } else {
                    (format!("slice `{}` borrows it", borrow.name), "the slice")
                })
            })
            .or_else(|| hit(&self.temp_borrows).then(|| ("a slice argument of this call borrows it".to_string(), "the slice")))
            .or_else(|| {
                self.loop_stack
                    .iter()
                    .any(|frame| hit(&frame.iter_origins))
                    .then(|| ("a `for` loop iterates over it".to_string(), "the `for` loop"))
            });
        if let Some((view, what)) = blocker {
            self.push(
                span,
                format!("cannot {action} `{root}` while {view}"),
                Some(format!("finish using {what} (end its block) before changing `{root}`")),
            );
        }
    }

    /// Overload resolution for slice builtins: `asSlice` over `Array<T, N>` or `List<T>`, and
    /// `Int` / `Int32` / `UInt32` indices for `sliceGet` / `strSliceByteAt`.
    // @sace-calls probe_type
    pub(super) fn adjust_slice_sig(&mut self, sig: &mut FnSig, args: &[CallArg]) {
        if let ("asSlice" | "asStrSlice", [arg]) = (sig.name.as_str(), args)
            && !(sig.name == "asSlice" && matches!(self.probe_type(&arg.expr), Some(TypeExpr::Array { .. })))
            && !arg.expr.root_var().is_some_and(|root| self.locals.contains_key(root))
        {
            self.push(
                arg.span,
                format!("`{}` needs a variable or field to borrow, not a temporary value", sig.name),
                Some("bind the value with `let` first, then borrow the variable".to_string()),
            );
        }
        match (sig.name.as_str(), args) {
            ("asSlice" | "asEditSlice", [arg]) => {
                if let Some(TypeExpr::Array { size, .. }) = self.probe_type(&arg.expr)
                    && let Some(param) = sig.params.first_mut()
                {
                    param.ty = TypeExpr::Array { elem: Box::new(TypeExpr::named("a")), size };
                }
            }
            ("sliceGet" | "strSliceByteAt", [_, index]) | ("sliceSet", [_, index, _]) => {
                if let Some(TypeExpr::Named(n)) = self.probe_type(&index.expr)
                    && matches!(n.as_str(), "Int32" | "UInt32")
                    && let Some(param) = sig.params.get_mut(1)
                {
                    param.ty = TypeExpr::named(n);
                }
            }
            _ => {}
        }
    }
}

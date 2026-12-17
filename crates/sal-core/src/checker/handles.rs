//! Shared heap handles and the borrowed-storage guards built on them.
//!
//! `List<T>`, `String`, `Bytes`, the other containers and `Own<T>` are handles: copying one
//! (`let ys = xs`, `ys = xs`, a pattern binding, a call that returns its argument) shares
//! the same storage. Copies are linked into alias groups, so a slice borrowing one alias
//! blocks mutation, drops and moves through every other alias. Handle-typed parameters may
//! alias each other at the call site and are linked up front. Slice temporaries written as
//! call arguments borrow their storage while the call's other arguments are evaluated, and
//! allocating callees may free or grow a handle they only `read`.
//!
//! A `read` parameter (or a closure's `read` capture) holding a mutable container (`List`,
//! `Map`, `Set`, `Queue`, `Pool`, `Bytes`) is the caller's storage, so under MVS it and every
//! copy of it are read-only: no container mutator, `edit` argument or `take` reaches it.
//! Locals (`let` or `var`), `edit` / `take` parameters and `listClone`-style copies stay
//! writable; a container builtin's result is fresh or re-aliased (`R5`), never a copy.

use super::FnChecker;
use super::containers::is_container_builtin;
use super::exprs::collect_expr_root_vars;
use crate::ast::{CallArg, Expr, FnSig, ParamMode, Span, TypeExpr};
use crate::builtins::lookup_builtin;
use crate::builtins::poly::POLY_BUILTINS;
use std::collections::BTreeSet;

/// A builtin that grows, shrinks, overwrites or frees the handle passed as its first argument
/// (every `*Drop` included: freeing a `read` handle would free the caller's storage).
pub(super) fn is_handle_mutator(callee: &str) -> bool {
    lookup_builtin(callee).is_some_and(|spec| spec.handle.mutates())
}

/// A builtin whose handle result is freshly allocated rather than copied from an argument.
fn allocates_fresh_handle(value: &Expr) -> bool {
    matches!(value, Expr::Call { callee, .. } if lookup_builtin(callee).is_some_and(|spec| spec.handle.is_fresh()))
}

/// Local roots whose handles `value` may hand on without a runtime alias: every root it
/// mentions, except through a container builtin, whose result is fresh or re-aliased (`R5`).
/// A borrowed handle element of a `read` container (`listGet(xs, 0)` of a `List<List<Int>>`)
/// is such an alias: `SAL-MIR` retains it, so a mutation copies on write and never reaches the
/// caller's storage (`sal7_wellformed::borrowed_reads_alias_child_handles_only_when_present`).
// @sace-calls is_container_builtin
// @sace-calls allocates_fresh_handle
// @sace-calls collect_expr_root_vars
fn copied_handle_roots(value: &Expr, out: &mut BTreeSet<String>) {
    match value {
        Expr::Call { callee, .. } if is_container_builtin(callee) => {}
        Expr::Call { .. } if allocates_fresh_handle(value) => {}
        Expr::Call { args, .. } => args.iter().for_each(|a| copied_handle_roots(&a.expr, out)),
        Expr::FieldAccess { base, .. } | Expr::Cast { expr: base, .. } | Expr::UnitWrap { expr: base, .. } | Expr::Try { expr: base, .. } => {
            copied_handle_roots(base, out);
        }
        _ => collect_expr_root_vars(value, out),
    }
}

impl FnChecker<'_> {
    fn link_handles(&mut self, a: u64, b: u64) {
        if a != b {
            self.handle_aliases.entry(a).or_default().insert(b);
            self.handle_aliases.entry(b).or_default().insert(a);
        }
    }

    /// Every binding id that may share heap storage with binding `id` (itself included).
    pub(super) fn handle_alias_closure(&self, id: u64) -> BTreeSet<u64> {
        let mut seen = BTreeSet::from([id]);
        let mut stack = vec![id];
        while let Some(cur) = stack.pop() {
            for next in self.handle_aliases.get(&cur).into_iter().flatten() {
                if seen.insert(*next) {
                    stack.push(*next);
                }
            }
        }
        seen
    }

    /// Handle-holding parameters may be the same caller handle (`f(xs, xs)`), and a `read` one
    /// is the caller's storage: it stays read-only.
    // @sace-calls holds_heap_handle
    // @sace-calls holds_mutable_handle
    // @sace-calls link_handles
    pub(super) fn link_handle_params(&mut self) {
        let params: Vec<(u64, bool)> = self
            .sig
            .params
            .iter()
            .filter(|p| self.table.holds_heap_handle(&p.ty))
            .filter_map(|p| {
                let read_only = p.mode == ParamMode::Read && self.table.holds_mutable_handle(&p.ty);
                self.locals.get(&p.name).map(|b| (b.id, read_only))
            })
            .collect();
        self.read_only.extend(params.iter().filter(|(_, read_only)| *read_only).map(|(id, _)| *id));
        let ids: Vec<u64> = params.into_iter().map(|(id, _)| id).collect();
        for pair in ids.windows(2) {
            if let [a, b] = pair {
                self.link_handles(*a, *b);
            }
        }
    }

    /// Binding `id` of type `ty` now holds whatever handles `value` mentions, unless `value`
    /// allocates a fresh one.
    // @sace-calls allocates_fresh_handle
    // @sace-calls collect_expr_root_vars
    // @sace-calls link_handles
    // @sace-calls note_read_only_copy
    pub(super) fn note_handle_copy(&mut self, id: u64, ty: &TypeExpr, value: &Expr) {
        if !self.table.holds_heap_handle(ty) || allocates_fresh_handle(value) {
            return;
        }
        self.note_read_only_copy(id, value);
        let mut roots = BTreeSet::new();
        collect_expr_root_vars(value, &mut roots);
        let sources: Vec<u64> = roots
            .iter()
            .filter_map(|root| self.locals.get(root))
            .filter(|b| self.table.holds_heap_handle(&b.ty))
            .map(|b| b.id)
            .collect();
        for source in sources {
            self.link_handles(id, source);
        }
    }

    /// Pattern bindings from `first_id` on copy handles out of the scrutinee.
    // @sace-calls note_handle_copy
    pub(super) fn note_pattern_handles(&mut self, first_id: u64, scrutinee: &Expr) {
        let bound: Vec<(u64, TypeExpr)> =
            self.locals.values().filter(|b| b.id >= first_id).map(|b| (b.id, b.ty.clone())).collect();
        for (id, ty) in bound {
            self.note_handle_copy(id, &ty, scrutinee);
        }
    }

    /// P2-17e: a place (a local or a field path) whose type holds an `Own<T>` box, used as the
    /// value of an owning position (`let`, assignment, `return`, a constructor field), is
    /// deep-cloned by `SAL-MIR`: a new box is allocated, so the function needs `effects [alloc]`.
    /// `moves` exempts a bare owned local that the position moves instead (`x = x` re-assigns `x`).
    // @sace-calls holds_own_box
    // @sace-calls is_own_param
    pub(super) fn check_own_copy(&mut self, value: &Expr, ty: &TypeExpr, span: Span, moves: bool) {
        let (Some(path), Some(root)) = (value.place_path(), value.root_var()) else { return };
        // A destructuring projection (`let R(o) = take r`) moves the field out of its temporary.
        let Some(binding) = self.locals.get(root).filter(|_| !root.starts_with('$')) else { return };
        let borrowed = self.is_own_param(root, binding) && self.sig.params.iter().any(|p| p.name == root && p.mode != ParamMode::Take);
        if self.in_contract || self.sig.effects.effects.contains("alloc") || (moves && path.len() == 1 && !borrowed) || !self.table.holds_own_box(ty) {
            return;
        }
        self.push(
            span,
            format!("copying `{}: {ty}` deep-clones its `Own` box, which allocates: `{}` needs `effects [alloc]`", path.join("."), self.sig.name),
            Some(format!("add `alloc` to the effects of `{}`, or move the value with `take`", self.sig.name)),
        );
    }

    /// A user, `extern` or interface callee with `effects [alloc]` may free or grow a handle
    /// it receives as `read`; no live slice may borrow the argument's storage meanwhile.
    // @sace-calls check_not_borrowed
    pub(super) fn check_alloc_callee_arg(&mut self, sig: &FnSig, arg: &CallArg, mode: ParamMode, ty: &TypeExpr) {
        let builtin = lookup_builtin(&sig.name).is_some() || POLY_BUILTINS.contains(&sig.name.as_str());
        let user = self.table.functions.contains_key(&sig.name) || !builtin;
        if mode != ParamMode::Read || !user || !sig.effects.effects.contains("alloc") || !self.table.holds_heap_handle(ty) {
            return;
        }
        let mut roots = BTreeSet::new();
        collect_expr_root_vars(&arg.expr, &mut roots);
        let action = format!("pass to allocating `{}`", sig.name);
        for root in &roots {
            self.check_not_borrowed(root, arg.span, &action);
        }
    }

    /// A closure body's `read` captures `names` copy the outer handles, so they are read-only
    /// there (mutating a captured container needs an `edit` capture of a mutable binding).
    // @sace-calls holds_mutable_handle
    pub(super) fn seed_read_only<'n>(&mut self, names: impl Iterator<Item = &'n str>) {
        for name in names {
            if let Some(b) = self.locals.get(name).filter(|b| self.table.holds_mutable_handle(&b.ty)) {
                self.read_only.insert(b.id);
            }
        }
    }

    /// Binding `id` stays read-only for good once it may copy a read-only handle (a branch or
    /// loop may skip a later re-binding).
    // @sace-calls copied_handle_roots
    fn note_read_only_copy(&mut self, id: u64, value: &Expr) {
        let mut roots = BTreeSet::new();
        copied_handle_roots(value, &mut roots);
        if roots.iter().any(|root| self.locals.get(root).is_some_and(|b| self.read_only.contains(&b.id))) {
            self.read_only.insert(id);
        }
    }

    /// Rejects mutating, `edit`-passing or moving (`action`) a handle `expr` may copy from a
    /// caller's `read` argument: under MVS the caller's value must not change.
    // @sace-calls copied_handle_roots
    pub(super) fn check_not_read_only(&mut self, expr: &Expr, span: Span, action: &str) {
        let mut roots = BTreeSet::new();
        copied_handle_roots(expr, &mut roots);
        for root in roots {
            let Some(ty) = self.locals.get(&root).filter(|b| self.read_only.contains(&b.id)).map(|b| b.ty.clone()) else {
                continue;
            };
            self.push(
                span,
                format!("cannot {action} read-only `{root}: {ty}`: it is (or copies) a `read` parameter or capture, so it shares the caller's storage"),
                Some(format!("receive `{root}` with `edit` (or `take`), or work on a copy (`listClone`, `mapClone`, ...)")),
            );
        }
    }

    /// An `edit` or `take` argument hands its storage to the callee to change or keep.
    // @sace-calls check_not_read_only
    pub(super) fn check_read_only_arg(&mut self, arg: &CallArg, mode: ParamMode) {
        let action = match (arg.mode, mode) {
            (ParamMode::Take, _) | (_, ParamMode::Take) => "move (`take`)",
            (ParamMode::Edit, _) | (_, ParamMode::Edit) => "pass by `edit`",
            _ => return,
        };
        self.check_not_read_only(&arg.expr, arg.span, action);
    }

    /// A container mutator (`listPush(xs, ..)`, `bytesSet(b, ..)`): every variable its handle
    /// operand may evaluate to must be writable and free of live slices.
    // @sace-calls check_not_read_only
    // @sace-calls check_not_borrowed
    // @sace-calls collect_expr_root_vars
    // @sace-calls is_handle_mutator
    pub(super) fn check_handle_mutation(&mut self, callee: &str, args: &[CallArg], span: Span) {
        let Some(first) = args.first().filter(|_| is_handle_mutator(callee)) else { return };
        self.check_not_read_only(&first.expr, span, "mutate");
        let mut roots = BTreeSet::new();
        collect_expr_root_vars(&first.expr, &mut roots);
        for root in &roots {
            self.check_not_borrowed(root, span, "mutate");
        }
    }
}

//! Scoped `defer` linearity and control-flow checking for linear `must` bindings.

use super::match_stmt::check_block_local_must_leaks;
use super::{FnChecker, LocalBinding, ScopeState};
use crate::ast::{Expr, Pattern, Span, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Default)]
pub(crate) struct DeferFrame {
    pub(super) watermark: u64,
    pub(super) consumed: Vec<u64>,
    pub(super) used: Vec<u64>,
    pub(super) mutated: Vec<u64>,
}

/// Rejects forbidden control flow (`return`, `break`, `continue`, `defer`, `try`) in `defer`.
fn check_defer_expr(checker: &mut FnChecker<'_>, expr: &Expr) {
    match expr {
        Expr::Try { expr: e, span: tspan } => {
            checker.push(*tspan, "`try` is not allowed inside `defer`", None);
            check_defer_expr(checker, e);
        }
        Expr::If { cond, then_body, else_body, .. } => {
            check_defer_expr(checker, cond);
            check_defer_stmts(checker, then_body);
            check_defer_stmts(checker, else_body);
        }
        Expr::Match { scrutinee, arms, .. } => {
            check_defer_expr(checker, scrutinee);
            arms.iter().for_each(|arm| check_defer_stmts(checker, &arm.body));
        }
        // Closure literals establish their own function boundary; control flow inside them does not exit `defer`.
        Expr::Closure { .. } => {}
        Expr::UnitWrap { expr: e, .. } | Expr::Cast { expr: e, .. } | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. } | Expr::Old { expr: e, .. } => {
            check_defer_expr(checker, e);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_defer_expr(checker, lhs);
            check_defer_expr(checker, rhs);
        }
        Expr::Call { args, .. } => args.iter().for_each(|a| check_defer_expr(checker, &a.expr)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            check_defer_expr(checker, receiver);
            args.iter().for_each(|a| check_defer_expr(checker, &a.expr));
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| check_defer_expr(checker, e)),
        _ => {}
    }
}

fn check_defer_stmts(checker: &mut FnChecker<'_>, stmts: &[Stmt]) {
    for stmt in stmts {
        match stmt {
            Stmt::Defer { span, .. } => checker.push(*span, "nested `defer` is not allowed inside `defer`", None),
            Stmt::Return { span, .. } | Stmt::Break(span) | Stmt::Continue(span) => {
                checker.push(*span, "control flow (`return`, `break`, `continue`) is not allowed inside `defer`", None);
            }
            Stmt::Let { value: e, .. } | Stmt::Expr { expr: e, .. } => check_defer_expr(checker, e),
            Stmt::Assign { target, value, .. } => {
                check_defer_expr(checker, target);
                check_defer_expr(checker, value);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_defer_expr(checker, cond);
                check_defer_stmts(checker, then_body);
                check_defer_stmts(checker, else_body);
            }
            Stmt::While { cond, body, .. } => {
                check_defer_expr(checker, cond);
                check_defer_stmts(checker, body);
            }
            Stmt::ForRange { start, end, body, .. } => {
                check_defer_expr(checker, start);
                check_defer_expr(checker, end);
                check_defer_stmts(checker, body);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                check_defer_expr(checker, scrutinee);
                arms.iter().for_each(|arm| check_defer_stmts(checker, &arm.body));
            }
        }
    }
}

fn collect_used_expr(
    e: &Expr, outer: &BTreeMap<String, LocalBinding>, shadowed: &mut Vec<BTreeSet<String>>, out: &mut BTreeSet<u64>,
) {
    match e {
        Expr::Var(n, _) => {
            if !shadowed.iter().any(|s| s.contains(n)) && let Some(b) = outer.get(n) { out.insert(b.id); }
        }
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. } | Expr::Try { expr, .. } | Expr::Old { expr, .. } => {
            collect_used_expr(expr, outer, shadowed, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_used_expr(lhs, outer, shadowed, out);
            collect_used_expr(rhs, outer, shadowed, out);
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|x| collect_used_expr(x, outer, shadowed, out)),
        Expr::Call { callee, args, .. } => {
            // A call of a local `Fn` / `FnOnce` binding uses that binding.
            if !shadowed.iter().any(|s| s.contains(callee)) && let Some(b) = outer.get(callee) { out.insert(b.id); }
            for a in args {
                if callee.starts_with("$spec.") && let Some(v) = &a.name {
                    shadowed.push(BTreeSet::from([v.clone()]));
                    collect_used_expr(&a.expr, outer, shadowed, out);
                    shadowed.pop();
                } else {
                    collect_used_expr(&a.expr, outer, shadowed, out);
                }
            }
        }
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            collect_used_expr(receiver, outer, shadowed, out);
            args.iter().for_each(|a| collect_used_expr(&a.expr, outer, shadowed, out));
        }
        Expr::If { cond, then_body, else_body, .. } => {
            collect_used_expr(cond, outer, shadowed, out);
            collect_used_block(then_body, &[], outer, shadowed, out);
            collect_used_block(else_body, &[], outer, shadowed, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_used_expr(scrutinee, outer, shadowed, out);
            for arm in arms {
                let binds = match &arm.pattern {
                    Pattern::Variant { bindings, .. } => bindings.as_slice(),
                    _ => &[],
                };
                collect_used_block(&arm.body, binds, outer, shadowed, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            let names: Vec<_> = params.iter().map(|p| p.name.clone()).collect();
            collect_used_block(body, &names, outer, shadowed, out);
        }
        _ => {}
    }
}

fn collect_used_block(
    stmts: &[Stmt], binds: &[String], outer: &BTreeMap<String, LocalBinding>,
    shadowed: &mut Vec<BTreeSet<String>>, out: &mut BTreeSet<u64>,
) {
    shadowed.push(binds.iter().cloned().collect());
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                collect_used_expr(value, outer, shadowed, out);
                if let Some(top) = shadowed.last_mut() { top.insert(name.clone()); }
            }
            Stmt::Assign { target, value, .. } => {
                collect_used_expr(target, outer, shadowed, out);
                collect_used_expr(value, outer, shadowed, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_used_expr(cond, outer, shadowed, out);
                collect_used_block(then_body, &[], outer, shadowed, out);
                collect_used_block(else_body, &[], outer, shadowed, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_used_expr(cond, outer, shadowed, out);
                collect_used_block(body, &[], outer, shadowed, out);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                collect_used_expr(start, outer, shadowed, out);
                collect_used_expr(end, outer, shadowed, out);
                collect_used_block(body, std::slice::from_ref(var), outer, shadowed, out);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                collect_used_expr(scrutinee, outer, shadowed, out);
                for arm in arms {
                    let binds = match &arm.pattern { Pattern::Variant { bindings, .. } => bindings.as_slice(), _ => &[] };
                    collect_used_block(&arm.body, binds, outer, shadowed, out);
                }
            }
            Stmt::Defer { body, .. } => collect_used_block(body, &[], outer, shadowed, out),
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => collect_used_expr(e, outer, shadowed, out),
            _ => {}
        }
    }
    shadowed.pop();
}

/// Collects every outer binding id referenced (and not shadowed) inside `stmts`.
fn collect_defer_used_ids(stmts: &[Stmt], outer: &BTreeMap<String, LocalBinding>, out: &mut BTreeSet<u64>) {
    let mut shadowed = Vec::new();
    collect_used_block(stmts, &[], outer, &mut shadowed, out);
}

impl<'a> FnChecker<'a> {
    pub(super) fn scope_state(&self) -> ScopeState {
        ScopeState { locals: self.locals.clone(), moved_ids: self.moved_ids.clone(), deferred_ids: self.deferred_must_ids.clone() }
    }

    pub(super) fn restore_scope_state(&mut self, state: ScopeState) {
        self.locals = state.locals;
        self.moved_ids = state.moved_ids;
        self.deferred_must_ids = state.deferred_ids;
    }

    pub(super) fn push_defer_frame(&mut self) {
        self.defer_frames.push(DeferFrame { watermark: self.next_binding_id, ..DeferFrame::default() });
    }

    // @sace-calls check_outer_slices_against_defers
    pub(super) fn pop_defer_frame(&mut self, apply_to_moved: bool, span: Span) {
        if apply_to_moved && !self.defer_frames.is_empty() {
            let idx = self.defer_frames.len() - 1;
            let wm = self.defer_frames[idx].watermark;
            self.check_outer_slices_against_defers(idx, wm, span);
        }
        if let Some(frame) = self.defer_frames.pop() {
            for id in frame.consumed {
                self.deferred_must_ids.remove(&id);
                if apply_to_moved { self.moved_ids.insert(id); }
            }
        }
    }

    // @sace-calls handle_alias_closure
    pub(super) fn is_deferred_used(&self, id: u64) -> bool {
        let aliases = self.handle_alias_closure(id);
        self.defer_frames.iter().any(|f| f.used.iter().any(|u| aliases.contains(u)))
    }

    /// Marks `name` (`id`) as consumed, rejecting a move if a live `defer` owns or still uses it.
    // @sace-calls is_deferred_used
    pub(super) fn mark_must_moved(&mut self, name: &str, id: u64, span: Span) {
        if self.deferred_must_ids.contains(&id) {
            self.push(
                span,
                format!("linear `must` value `{name}` is already scheduled for consumption by `defer`"),
                Some(format!("remove `{name}` consumption here or remove the `defer`")),
            );
        } else if self.is_deferred_used(id) {
            self.push(
                span,
                format!("cannot move `{name}` while a live `defer` still uses it"),
                Some(format!("move `{name}` inside `defer` or remove the `defer` using `{name}`")),
            );
        }
        self.moved_ids.insert(id);
    }

    pub(super) fn is_must_covered(&self, id: u64) -> bool {
        self.moved_ids.contains(&id) || self.deferred_must_ids.contains(&id)
    }

    // @sace-calls handle_alias_closure
    // @sace-calls view_origins
    pub(super) fn check_defer_view_invalidation(
        &mut self, expr: &Expr, ty: &TypeExpr, top_only: bool, span: Span, what: &str,
    ) {
        if self.table.type_may_escape(ty) { return; }
        let frames = if top_only { &self.defer_frames[self.defer_frames.len().saturating_sub(1)..] } else { &self.defer_frames[..] };
        let mutated: BTreeSet<u64> = frames.iter().flat_map(|f| f.mutated.iter().copied()).collect();
        if mutated.is_empty() { return; }
        for (name, orig_id) in self.view_origins(expr) {
            if self.handle_alias_closure(orig_id).iter().any(|a| mutated.contains(a)) {
                self.push(span, format!("{what} `{ty}` borrows `{name}`, which is mutated or dropped by `defer` on scope exit"), None);
            }
        }
    }

    // @sace-calls handle_alias_closure
    pub(super) fn check_outer_slices_against_defers(&mut self, frame_start: usize, watermark: u64, span: Span) {
        let mutated: BTreeSet<u64> = self.defer_frames.get(frame_start..).into_iter().flatten().flat_map(|f| f.mutated.iter().copied()).collect();
        if mutated.is_empty() { return; }
        let outer: Vec<_> = self.slice_borrows.iter()
            .filter(|(sid, b)| **sid < watermark && self.locals.get(&b.name).is_some_and(|l| l.id == **sid))
            .map(|(_, b)| (b.name.clone(), b.origins.clone())).collect();
        for (bname, origins) in outer {
            if origins.iter().any(|(_, oid)| self.handle_alias_closure(*oid).iter().any(|a| mutated.contains(a))) {
                self.push(span, format!("`defer` cannot mutate or drop storage borrowed by outer view `{bname}`"), None);
            }
        }
    }

    // @sace-calls check_block_local_must_leaks
    // @sace-calls collect_defer_used_ids
    pub(super) fn check_defer_stmt(&mut self, body: &[Stmt], span: Span) {
        if self.in_defer { return; }
        check_defer_stmts(self, body);
        let before = self.scope_state();
        let mut used_ids = BTreeSet::new();
        collect_defer_used_ids(body, &before.locals, &mut used_ids);
        self.defer_pending_mutated.clear();
        let prev_in_defer = self.in_defer;
        self.in_defer = true;
        self.push_defer_frame();
        let diverged = self.check_stmts(body);
        if !diverged { check_block_local_must_leaks(self, &before, span); }
        self.pop_defer_frame(false, span);
        self.in_defer = prev_in_defer;
        let mutated_raw = std::mem::take(&mut self.defer_pending_mutated);
        let watermark = self.loop_stack.last().map(|f| f.watermark);
        let consumed: Vec<(u64, String, bool)> = before.locals.iter()
            .filter(|(_, b)| !before.moved_ids.contains(&b.id) && self.moved_ids.contains(&b.id))
            .map(|(n, b)| (b.id, n.clone(), b.is_must)).collect();
        self.restore_scope_state(before);
        let mut mutated: Vec<u64> = mutated_raw.into_iter().collect();
        for (id, name, is_must) in consumed {
            mutated.push(id);
            if watermark.is_some_and(|w| id < w) {
                let kind = if is_must { "consume outer linear `must` value" } else { "move outer value" };
                self.push(span, format!("cannot use `defer` inside a loop to {kind} `{name}`"), Some(format!("place `defer` where `{name}` is declared outside the loop")));
                continue;
            }
            if self.deferred_must_ids.insert(id) && let Some(frame) = self.defer_frames.last_mut() { frame.consumed.push(id); }
        }
        if let Some(frame) = self.defer_frames.last_mut() {
            frame.used.extend(used_ids);
            frame.mutated.extend(mutated);
        }
    }
}

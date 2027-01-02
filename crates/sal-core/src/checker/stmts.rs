use super::branch_expr::{BranchValues, check_branch_body};
use super::loops::{check_for_each_stmt, check_for_stmt, check_loop_body, check_loop_exit, finish_loop, push_loop_frame};
use super::match_stmt::{check_block_local_must_leaks, check_match_stmt};
use super::{FnChecker, LocalBinding, MAX_CHECK_DEPTH};
use crate::ast::{Expr, MatchArm, Pattern, Span, Stmt, TypeExpr};

impl<'a> FnChecker<'a> {
    // @sace-calls is_must_covered
pub fn check_no_unconsumed_must(&mut self, span: Span) {
        let leaked: Vec<(String, TypeExpr, Span)> = self
            .locals
            .iter()
            .filter(|(_, b)| b.is_must && !self.is_must_covered(b.id))
            .map(|(n, b)| (n.clone(), b.ty.clone(), b.span))
            .collect();
        for (name, ty, bspan) in leaked {
            self.push(
                span,
                format!(
                    "linear `must` value `{name}: {ty}` (bound at line {}) was not consumed before scope exit",
                    bspan.line
                ),
                // @sace-calls consume_hint
                Some(super::hints::consume_hint(&name, &ty)),
            );
        }
    }

    fn check_let_stmt(
        &mut self,
        mutable: bool,
        name: &str,
        ty: Option<&TypeExpr>,
        value: &Expr,
        span: Span,
    ) {
        let final_ty = match ty {
            Some(declared) => {
                // @sace-calls check_expr_for_sink
                if !self.table.is_valid_type(declared) {
                    let _ = self.check_expr_for_sink(value, None);
                    self.diags.push(super::table::unknown_type_diag(
                        self.symbol,
                        span,
                        format!("unknown type `{declared}`"),
                        declared,
                    ));
                } else if let Some(why) = self.table.type_wf_violation(declared) {
                    let _ = self.check_expr_for_sink(value, None);
                    self.push(span, format!("invalid type in `let {name}`: {why}"), None);
                // @sace-calls type_assignable
                } else if let Some(actual) = self.check_expr_for_sink(value, Some(declared)) {
                    if !self.table.type_assignable(&actual, declared) {
                        self.push(
                            span,
                            format!(
                                "type mismatch in `let {name}`: declared `{declared}`, got `{actual}`"
                            ),
                            // @sace-calls secret_downgrade_hint
                            super::hints::secret_downgrade_hint(self.table, &actual, declared),
                        );
                    } else {
                        // @sace-calls check_refined_const_expr
                        super::refined::check_refined_const_expr(self, value, declared, span);
                    }
                }
                declared.clone()
            }
            None => match self.check_expr_for_sink(value, None) {
                Some(actual) => {
                    // An inferred type obeys the same rules as a written one (`Some(asSlice(a))`).
                    if let Some(why) = self.table.type_wf_violation(&actual) {
                        self.push(span, format!("invalid inferred type `{actual}` in `let {name}`: {why}"), None);
                    }
                    actual
                }
                None => return,
            },
        };
        // @sace-calls check_own_copy
        self.check_own_copy(value, &final_ty, span, false);
        if let Some(prev) = self.locals.get(name).cloned()
            && prev.is_must
            && !self.moved_ids.contains(&prev.id)
        {
            self.push(
                span,
                format!(
                    "cannot shadow unconsumed linear `must` value `{name}: {}` (bound at line {})",
                    prev.ty, prev.span.line
                ),
                // @sace-calls shadow_hint
                Some(super::hints::shadow_hint(name, &prev.ty)),
            );
        }
        let is_must = self.table.is_must_type(&final_ty);
        let id = self.next_binding_id;
        self.next_binding_id += 1;
        let is_view = !self.table.type_may_escape(&final_ty);
        // @sace-calls note_handle_copy
        self.note_handle_copy(id, &final_ty, value);
        self.locals.insert(
            name.to_string(),
            LocalBinding {
                id,
                ty: final_ty,
                mutable,
                is_must,
                span,
                scope: self.depth,
            },
        );
        // @sace-calls note_slice_binding
        if is_view {
            self.note_slice_binding(name, value);
        }
    }

    // @sace-calls check_not_borrowed
    // @sace-calls note_slice_assign
    fn check_assign_stmt(&mut self, target: &Expr, value: &Expr, span: Span) {
        if let Some(root) = target.root_var() {
            self.check_not_borrowed(root, span, "assign to");
        }
        self.note_slice_assign(target, value, span);
        if let Some((id, ty)) = target.root_var().and_then(|root| self.locals.get(root)).map(|b| (b.id, b.ty.clone())) {
            self.note_handle_copy(id, &ty, value);
        }
        if let Some(root) = target.root_var() {
            match self.locals.get(root) {
                Some(b) if self.moved_ids.contains(&b.id) => {
                    self.push(span, format!("cannot assign to moved value `{root}`"), None);
                }
                Some(b) if !b.mutable => {
                    self.push(
                        span,
                        format!(
                            "cannot mutate immutable binding `{root}` (declare `var` or `edit` parameter)"
                        ),
                        Some(format!("mark `{root}` as `var` or `edit`")),
                    );
                }
                None => {
                    self.push(span, format!("unknown assignment target `{root}`"), None);
                }
                _ => {}
            }
        } else {
            self.push(span, "invalid assignment target", None);
        }
        let lhs_ty = self.check_expr(target);
        let rhs_ty = self.check_expr_expected(value, lhs_ty.as_ref());
        if let Some(r) = &rhs_ty {
            self.check_own_copy(value, r, span, matches!(value, Expr::Var(v, _) if target.root_var() == Some(v.as_str())));
        }
        // @sace-calls type_assignable
        if let (Some(l), Some(r)) = (lhs_ty, rhs_ty) {
            if !self.table.type_assignable(&r, &l) {
                self.push(span, format!("cannot assign `{r}` to target of type `{l}`"), None);
            } else {
                // @sace-calls check_refined_const_expr
                super::refined::check_refined_const_expr(self, value, &l, span);
            }
        }
        // `x = f(take x)` moves the old value out, then re-initializes `x` with the new one (a
        // linear `must` value keeps the stricter consume-once tracking).
        if let Expr::Var(root, _) = target
            && let Some(id) = self.locals.get(root).filter(|b| !b.is_must).map(|b| b.id)
        {
            self.moved_ids.remove(&id);
        }
    }

    // @sace-calls check_branch_body
    pub(super) fn check_if_stmt(
        &mut self,
        cond: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        span: Span,
        mut values: Option<&mut BranchValues>,
    ) -> bool {
        if let Some(cty) = self.check_expr(cond)
            && cty != TypeExpr::named("Bool")
        {
            // @sace-calls secret_cond_hint
            self.push(span, format!("`if` condition must be `Bool`, got `{cty}`"), super::hints::secret_cond_hint(&cty));
        }
        // Only the (unconditional) condition may mark the whole `if` as diverging.
        let cond_diverged = std::mem::take(&mut self.diverged_expr);
        let before = self.scope_state();
        let then_ret = check_branch_body(self, then_body, span, values.as_deref_mut());
        if !then_ret { check_block_local_must_leaks(self, &before, span); }
        let after_then_moved = self.moved_ids.clone();

        self.restore_scope_state(before.clone());
        let else_ret = check_branch_body(self, else_body, span, values);
        if !else_ret { check_block_local_must_leaks(self, &before, span); }
        let after_else_moved = self.moved_ids.clone();
        self.diverged_expr = cond_diverged;

        match (then_ret, else_ret) {
            (true, true) => { self.deferred_must_ids = before.deferred_ids; return true; }
            (true, false) => { self.locals = before.locals; self.moved_ids = after_else_moved; self.deferred_must_ids = before.deferred_ids; }
            (false, true) => { self.locals = before.locals; self.moved_ids = after_then_moved; self.deferred_must_ids = before.deferred_ids; }
            (false, false) => {
                self.restore_scope_state(before.clone());
                for (name, orig) in &before.locals {
                    let m_then = after_then_moved.contains(&orig.id);
                    let m_else = after_else_moved.contains(&orig.id);
                    if orig.is_must && m_then != m_else {
                        self.push(
                            span,
                            format!(
                                "linear `must` value `{name}` is consumed on only one branch of `if`"
                            ),
                            // @sace-calls one_branch_hint
                            Some(super::hints::one_branch_hint(name, "if")),
                        );
                    }
                    if m_then || m_else {
                        self.moved_ids.insert(orig.id);
                    }
                }
            }
        }
        false
    }

    // @sace-calls push_loop_frame
    // @sace-calls check_loop_body
    // @sace-calls finish_loop
    fn check_while_stmt(&mut self, cond: &Expr, body: &[Stmt], span: Span) {
        let before = self.scope_state();
        if let Some(cty) = self.check_expr(cond)
            && cty != TypeExpr::named("Bool")
        {
            self.push(span, format!("`while` condition must be `Bool`, got `{cty}`"), super::hints::secret_cond_hint(&cty));
        }
        let cond_diverged = std::mem::take(&mut self.diverged_expr);
        push_loop_frame(self);
        let diverged = check_loop_body(self, &before, Some(cond), body, span);
        finish_loop(self, before, diverged, "while", span);
        self.diverged_expr = cond_diverged;
    }

    fn check_return_stmt(&mut self, value: Option<&Expr>, span: Span) {
        let expected_ret = self.sig.ret.clone();
        let actual = match value {
            Some(Expr::Var(vname, vspan)) => {
                let checked = self.check_var(vname, *vspan, true, Some(&expected_ret));
                if let Some(b) = self.locals.get(vname).filter(|b| b.is_must) {
                    self.mark_must_moved(vname, b.id, *vspan);
                }
                checked
            }
            // @sace-calls check_expr_for_sink
            Some(expr) => self.check_expr_for_sink(expr, Some(&expected_ret)),
            None => Some(TypeExpr::unit()),
        };
        // A returned field path deep-clones its `Own` boxes, and so does a returned `read`
        // parameter; a bare owned local moves out instead (`moves`).
        if let (Some(expr @ (Expr::FieldAccess { .. } | Expr::Var(..))), Some(ty)) = (value, &actual) {
            self.check_own_copy(expr, ty, span, matches!(expr, Expr::Var(..)));
        }
        // @sace-calls check_defer_view_invalidation
        if let Some(expr) = value && !self.table.type_may_escape(&expected_ret) {
            self.check_defer_view_invalidation(expr, &expected_ret, false, span, "returned");
        }
        // @sace-calls type_assignable
        if let Some(actual) = actual {
            if !self.table.type_assignable(&actual, &expected_ret) {
                self.push(
                    span,
                    format!(
                        "return type mismatch in `{}`: expected `{expected_ret}`, got `{actual}`",
                        self.sig.name
                    ),
                    super::hints::secret_downgrade_hint(self.table, &actual, &expected_ret),
                );
            } else if let Some(expr) = value {
                // @sace-calls check_refined_const_expr
                super::refined::check_refined_const_expr(self, expr, &expected_ret, span);
            }
        }
        self.check_no_unconsumed_must(span);
    }

    // @sace-calls mark_must_moved
    // @sace-calls bind_take_temp
fn check_record_take(&mut self, temp: &str, record: &TypeExpr, value: &Expr, rest: &[Stmt], span: Span) {
        let ty = match value {
            Expr::Var(source, at) => {
                let Some(ty) = self.check_take_var(source, *at, span, None) else { return self.bind_take_temp(temp, record, value, span) };
                self.check_not_borrowed(source, span, "take");
                if let Some(local) = self.locals.get(source).map(|l| l.id) {
                    self.mark_must_moved(source, local, span);
                }
                ty
            }
            // A nested pattern (P2-17c) moves its field out of the enclosing move binding.
            Expr::FieldAccess { base, .. } if matches!(base.as_ref(), Expr::Var(n, _) if n.starts_with("$take")) => {
                let Some(ty) = self.check_expr(value) else { return self.bind_take_temp(temp, record, value, span) };
                ty
            }
            _ => return self.bind_take_temp(temp, record, value, span),
        };
        let Some((owner, fields)) = self.table.record_instance(&ty) else {
            self.push(span, format!("cannot destructure non-record `{ty}`"), None);
            return self.bind_take_temp(temp, record, value, span);
        };
        if record != &TypeExpr::named(&owner) {
            self.push(span, format!("record pattern `{record}` does not match `{ty}`"), None);
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut names = std::collections::BTreeSet::new();
        for stmt in rest {
            let Stmt::Let { name, value: Expr::FieldAccess { base, field, .. }, .. } = stmt else { break };
            let Expr::Var(owner, _) = base.as_ref() else { break };
            // Projections of a nested pattern's own move binding are interleaved with ours.
            if owner != temp {
                if owner.starts_with("$take") { continue; }
                break;
            }
            if !seen.insert(field) || !names.insert(name) {
                self.push(span, "duplicate field or binding in record pattern", None);
            }
            if name.starts_with("$ignore") && fields.iter().any(|f| f.name == *field && self.table.is_must_type(&f.ty)) {
                // @sace-calls ignore_field_hint
                self.push(span, format!("cannot ignore linear field `{field}`"), Some(super::hints::ignore_field_hint(field)));
            }
        }
        for field in fields {
            if !seen.contains(&field.name) {
                self.push(span, format!("missing field `{}` in record pattern", field.name), None);
            }
        }
        self.bind_take_temp(temp, &ty, value, span);
    }

    /// Binds the private move binding `temp` of a record pattern at `ty`; only the projected user
    /// bindings carry obligations after the move. After a failed move (already reported) it is
    /// bound at the pattern's record type, so the field bindings type-check without cascading
    /// diagnostics about the private name (P2-18c).
    // @sace-calls note_handle_copy
    fn bind_take_temp(&mut self, temp: &str, ty: &TypeExpr, value: &Expr, span: Span) {
        if self.table.record_instance(ty).is_none() {
            return;
        }
        let id = self.next_binding_id;
        self.next_binding_id += 1;
        self.note_handle_copy(id, ty, value);
        self.locals.insert(temp.to_owned(), LocalBinding { id, ty: ty.clone(), mutable: false, is_must: false, span, scope: self.depth });
    }

    /// Returns true if all paths in `stmts` unconditionally returned.
    // @sace-calls note_legacy_handle
    pub fn check_stmts(&mut self, stmts: &[Stmt]) -> bool {
        if self.depth >= MAX_CHECK_DEPTH {
            if let Some(first) = stmts.first() {
                self.push(first.span(), format!("maximum nesting depth ({MAX_CHECK_DEPTH}) exceeded"), None);
            }
            return false;
        }
        self.depth += 1;
        let mut returned = false;
        for (index, stmt) in stmts.iter().enumerate() {
            self.diverged_expr = false;
            // @sace-calls check_closure_stmt
            self.check_closure_stmt(stmt);
            match stmt {
                // @sace-calls check_record_take
                Stmt::Let { name, ty: Some(record), value, span, .. } if name.starts_with("$take") => {
                    self.check_record_take(name, record, value, &stmts[index + 1..], *span);
                }
                // @sace-calls note_closure_binding
                Stmt::Let { mutable, name, ty, value, span, .. } => {
                    self.check_let_stmt(*mutable, name, ty.as_ref(), value, *span);
                    self.note_closure_binding(name, value);
                    self.note_legacy_handle(name, *mutable, value);
                }
                Stmt::Assign { target, value, span } => {
                    self.check_assign_stmt(target, value, *span);
                    if let Expr::Var(root, _) = target {
                        self.note_closure_binding(root, value);
                    }
                }
                Stmt::If { cond, then_body, else_body, span } => {
                    if self.check_if_stmt(cond, then_body, else_body, *span, None) { returned = true; break; }
                }
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                    let arms = [MatchArm { pattern: pattern.clone(), guard: None, body: then_body.clone(), span: *span }, MatchArm { pattern: Pattern::Wildcard, guard: None, body: else_body.clone(), span: *span }];
                    if check_match_stmt(self, scrutinee, &arms, *span, None) { returned = true; break; }
                }
                // @sace-calls note_loop_rebindings
                Stmt::While { cond, body, span } => {
                    self.note_loop_rebindings(body);
                    self.check_while_stmt(cond, body, *span);
                }
                // @sace-calls check_for_stmt
                // @sace-calls check_loop_exit
                Stmt::ForRange { var, start, end, body, span, .. } => {
                    self.note_loop_rebindings(body);
                    check_for_stmt(self, var, start, end, body, *span);
                }
                // @sace-calls check_for_each_stmt
                Stmt::ForEach { var, iter, body, span } => {
                    self.note_loop_rebindings(body);
                    check_for_each_stmt(self, var, iter, body, *span);
                }
                // @sace-calls check_defer_stmt
                Stmt::Defer { body, span, .. } => self.check_defer_stmt(body, *span),
                Stmt::Unsafe { body, .. } => if self.check_stmts(body) { returned = true; break; },
                Stmt::Fiber(fiber) => {
                    // @sace-calls check_fiber_stmt
                    if self.check_fiber_stmt(fiber) { returned = true; break; }
                }
                Stmt::Break(span) | Stmt::Continue(span) => {
                    let keyword = if matches!(stmt, Stmt::Break(_)) { "break" } else { "continue" };
                    check_loop_exit(self, keyword, *span);
                    returned = true;
                    break;
                }
                Stmt::Match { scrutinee, arms, span } => {
                    if check_match_stmt(self, scrutinee, arms, *span, None) { returned = true; break; }
                }
                Stmt::Return { value, span } => { self.check_return_stmt(value.as_ref(), *span); returned = true; break; }
                Stmt::Expr { expr, .. } => { let _ = self.check_expr(expr); }
            }
            // A `Never`-typed `if`/`match` expression ends this path.
            if std::mem::take(&mut self.diverged_expr) {
                returned = true;
                break;
            }
        }
        // Divergence is reported through `returned`; never leak it to the enclosing scope.
        self.diverged_expr = false;
        self.depth = self.depth.saturating_sub(1);
        returned
    }
}

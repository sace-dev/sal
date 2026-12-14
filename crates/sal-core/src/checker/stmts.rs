use super::branch_expr::{BranchValues, check_branch_body};
use super::loops::{check_for_stmt, check_loop_body, check_loop_exit, push_loop_frame, reject_outer_must_moves};
use super::match_stmt::{check_block_local_must_leaks, check_match_stmt};
use super::{FnChecker, LocalBinding, MAX_CHECK_DEPTH};
use crate::ast::{Expr, Span, Stmt, TypeExpr};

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
                Some(format!("consume `{name}` with `take {name}` or return it")),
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
                } else if let Some(actual) = self.check_expr_for_sink(value, Some(declared))
                    && !self.table.type_assignable(&actual, declared)
                {
                    self.push(
                        span,
                        format!(
                            "type mismatch in `let {name}`: declared `{declared}`, got `{actual}`"
                        ),
                        None,
                    );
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
                Some(format!("consume `{name}` with `take {name}` before rebinding")),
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
                            "cannot mutate immutable binding `{root}` (declare `let mut` or `edit` parameter)"
                        ),
                        Some(format!("mark `{root}` as `let mut` or `edit`")),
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
        // @sace-calls type_assignable
        if let (Some(l), Some(r)) = (lhs_ty, rhs_ty)
            && !self.table.type_assignable(&r, &l)
        {
            self.push(span, format!("cannot assign `{r}` to target of type `{l}`"), None);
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
            self.push(span, format!("`if` condition must be `Bool`, got `{cty}`"), None);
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
                            Some(format!(
                                "consume `{name}` in both branches or after the `if`"
                            )),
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

    fn check_while_stmt(&mut self, cond: &Expr, body: &[Stmt], span: Span) {
        let before = self.scope_state();
        if let Some(cty) = self.check_expr(cond)
            && cty != TypeExpr::named("Bool")
        {
            self.push(span, format!("`while` condition must be `Bool`, got `{cty}`"), None);
        }
        let cond_diverged = std::mem::take(&mut self.diverged_expr);
        // @sace-calls reject_outer_must_moves, push_loop_frame, check_loop_body
        push_loop_frame(self);
        check_loop_body(self, &before, Some(cond), body, span);
        self.loop_stack.pop();
        reject_outer_must_moves(self, &before, "while", span);
        self.restore_scope_state(before);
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
        // @sace-calls check_defer_view_invalidation
        if let Some(expr) = value && !self.table.type_may_escape(&expected_ret) {
            self.check_defer_view_invalidation(expr, &expected_ret, false, span, "returned");
        }
        // @sace-calls type_assignable
        if let Some(actual) = actual
            && !self.table.type_assignable(&actual, &expected_ret)
        {
            self.push(
                span,
                format!(
                    "return type mismatch in `{}`: expected `{expected_ret}`, got `{actual}`",
                    self.sig.name
                ),
                None,
            );
        }
        self.check_no_unconsumed_must(span);
    }

    // @sace-calls mark_must_moved
fn check_record_take(&mut self, temp: &str, record: &TypeExpr, value: &Expr, rest: &[Stmt], span: Span) {
        let Expr::Var(source, at) = value else { return };
        let Some(ty) = self.check_take_var(source, *at, span, None) else { return };
        self.check_not_borrowed(source, span, "take");
        if let Some(local) = self.locals.get(source).map(|l| l.id) {
            self.mark_must_moved(source, local, span);
        }
        let Some((owner, fields)) = self.table.record_instance(&ty) else {
            self.push(span, format!("cannot destructure non-record `{ty}`"), None);
            return;
        };
        if record != &TypeExpr::named(&owner) {
            self.push(span, format!("record pattern `{record}` does not match `{ty}`"), None);
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut names = std::collections::BTreeSet::new();
        for stmt in rest {
            let Stmt::Let { name, value: Expr::FieldAccess { base, field, .. }, .. } = stmt else { break };
            if !matches!(base.as_ref(), Expr::Var(n, _) if n == temp) { break; }
            if !seen.insert(field) || !names.insert(name) {
                self.push(span, "duplicate field or binding in record pattern", None);
            }
            if name.starts_with("$ignore") && fields.iter().any(|f| f.name == *field && self.table.is_must_type(&f.ty)) {
                self.push(span, format!("cannot ignore linear field `{field}`"), None);
            }
        }
        for field in fields {
            if !seen.contains(&field.name) {
                self.push(span, format!("missing field `{}` in record pattern", field.name), None);
            }
        }
        // Only the projected user bindings carry obligations after the move.
        let id = self.next_binding_id;
        self.next_binding_id += 1;
        self.note_handle_copy(id, &ty, value);
        self.locals.insert(temp.to_owned(), LocalBinding {
            id, ty, mutable: false, is_must: false, span, scope: self.depth,
        });
    }

    /// Returns true if all paths in `stmts` unconditionally returned.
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
                Stmt::Let { mutable, name, ty, value, span } => {
                    self.check_let_stmt(*mutable, name, ty.as_ref(), value, *span);
                    self.note_closure_binding(name, value);
                }
                Stmt::Assign { target, value, span } => {
                    self.check_assign_stmt(target, value, *span);
                    if let Expr::Var(root, _) = target {
                        self.note_closure_binding(root, value);
                    }
                }
                Stmt::If { cond, then_body, else_body, span } => {
                    if self.check_if_stmt(cond, then_body, else_body, *span, None) {
                        returned = true;
                        break;
                    }
                }
                // @sace-calls note_loop_rebindings
                Stmt::While { cond, body, span } => {
                    self.note_loop_rebindings(body);
                    self.check_while_stmt(cond, body, *span);
                }
                // @sace-calls check_for_stmt
                // @sace-calls check_loop_exit
                Stmt::ForRange { var, start, end, body, span } => {
                    self.note_loop_rebindings(body);
                    check_for_stmt(self, var, start, end, body, *span);
                }
                // @sace-calls check_defer_stmt
                Stmt::Defer { body, span } => self.check_defer_stmt(body, *span),
                Stmt::Break(span) | Stmt::Continue(span) => {
                    let keyword = if matches!(stmt, Stmt::Break(_)) { "break" } else { "continue" };
                    check_loop_exit(self, keyword, *span);
                    returned = true;
                    break;
                }
                Stmt::Match { scrutinee, arms, span } => {
                    if check_match_stmt(self, scrutinee, arms, *span, None) {
                        returned = true;
                        break;
                    }
                }
                Stmt::Return { value, span } => {
                    self.check_return_stmt(value.as_ref(), *span);
                    returned = true;
                    break;
                }
                Stmt::Expr { expr, .. } => {
                    let _ = self.check_expr(expr);
                }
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
